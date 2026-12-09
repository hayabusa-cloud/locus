// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
)

func config(dim int) locus.Config {
	return locus.Config{Dimensions: dim, Entities: 32, Subscriptions: 4, Snapshots: 4, Writers: 8}
}

func newSpace(t testing.TB, c locus.Config) *locus.Space {
	t.Helper()
	s, err := locus.New(c)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func point(t testing.TB, x int32, dim int) locus.Shape {
	t.Helper()
	var p locus.Shape
	var err error
	if dim == 2 {
		p, err = locus.Point(x, 0)
	} else {
		p, err = locus.Point3(x, 0, 0)
	}
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func region(t testing.TB, radius int32, dim int) locus.Shape {
	t.Helper()
	var p locus.Shape
	var err error
	if dim == 2 {
		p, err = locus.Circle(0, 0, radius)
	} else {
		p, err = locus.Sphere(0, 0, 0, radius)
	}
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func insert(t testing.TB, s *locus.Space, p locus.Shape) (locus.ID, locus.Version) {
	t.Helper()
	id, v, err := s.Insert(p)
	if err != nil {
		t.Fatal(err)
	}
	return id, v
}

func initial(t testing.TB, w locus.Subscription) map[locus.ID]locus.Shape {
	t.Helper()
	set := make(map[locus.ID]locus.Shape)
	var out [1]locus.Entity
	for {
		n, err := w.Initial(out[:], 1)
		for _, e := range out[:n] {
			if _, duplicate := set[e.ID]; duplicate {
				t.Fatal("duplicate initial entity")
			}
			set[e.ID] = e.Shape
		}
		if err == nil {
			return set
		}
		if err != iox.ErrMore {
			t.Fatal(err)
		}
	}
}

func changes(t testing.TB, w locus.Subscription) ([]locus.Change, locus.Batch, error) {
	t.Helper()
	var all []locus.Change
	var out [1]locus.Change
	for {
		batch, err := w.Read(out[:], 1)
		all = append(all, out[:batch.Count]...)
		if err != iox.ErrMore {
			return all, batch, err
		}
	}
}

func TestSnapshotLifetime(t *testing.T) {
	for _, tc := range []struct{ dim, subscriptions int }{
		{2, 0}, {2, 4},
		{3, 0}, {3, 4},
	} {
		dim := tc.dim
		c := config(dim)
		c.Subscriptions = tc.subscriptions
		s := newSpace(t, c)
		p := point(t, 0, dim)
		id, v := insert(t, s, p)
		snap, err := s.Snapshot()
		if err != nil || snap.Version() != v {
			t.Fatalf("snapshot %v %v", snap.Version(), err)
		}
		cursor, err := snap.Query(region(t, 10, dim))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := s.Remove(id); err != nil {
			t.Fatal(err)
		}
		vacant, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		next, _ := insert(t, s, point(t, 20, dim))
		if id == next {
			t.Fatal("entity generation reused")
		}
		if _, ok := vacant.Lookup(id); ok {
			t.Fatal("removed entity present in snapshot taken before slot reuse")
		}
		vacant.Release()
		for i := range 100 {
			if _, err := s.Replace(next, point(t, int32(20+i%2), dim)); err != nil {
				t.Fatal(err)
			}
		}
		if e, ok := snap.Lookup(id); !ok || e.Shape != p {
			t.Fatal("retained lookup changed")
		}
		var out [1]locus.Entity
		seen := 0
		for {
			n, err := cursor.Next(out[:], 1)
			if n == 1 && out[0].ID != id {
				t.Fatal("mixed query history")
			}
			seen += n
			if err == nil {
				break
			}
			if err != iox.ErrMore {
				t.Fatal(err)
			}
		}
		if seen != 1 {
			t.Fatalf("got %d matches", seen)
		}
		snap.Release()
		fresh, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		snap.Release()
		if _, ok := fresh.Lookup(next); !ok {
			t.Fatal("stale release revoked new lease")
		}
		fresh.Release()
		if _, err := cursor.Next(out[:], 1); err != locus.ErrStale {
			t.Fatal(err)
		}
		if _, err := s.Replace(id, p); err != locus.ErrStale {
			t.Fatal(err)
		}
		if _, err := s.Remove(locus.ID{}); err != locus.ErrStale {
			t.Fatal(err)
		}
	}
}

func TestWatchExactCuts(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		inside := point(t, 0, dim)
		outside := point(t, 20, dim)
		id, _ := insert(t, s, inside)
		w, err := s.Watch(region(t, 10, dim))
		if err != nil {
			t.Fatal(err)
		}
		var out [1]locus.Change
		if _, err := w.Read(out[:], 1); err != locus.ErrInitial {
			t.Fatal(err)
		}
		exitVersion, err := s.Replace(id, outside)
		if err != nil {
			t.Fatal(err)
		}
		enterVersion, err := s.Replace(id, inside)
		if err != nil {
			t.Fatal(err)
		}
		if noOp, err := s.Replace(id, inside); err != nil || noOp != enterVersion {
			t.Fatalf("no-op %v %v", noOp, err)
		}
		closeVersion, err := w.Close()
		if err != nil {
			t.Fatal(err)
		}
		if again, err := w.Close(); err != nil || again != closeVersion {
			t.Fatal(again, err)
		}
		if _, err := s.Remove(id); err != nil {
			t.Fatal(err)
		}
		members := initial(t, w)
		if len(members) != 1 || members[id] != inside {
			t.Fatal("activation cut changed")
		}
		got, batch, err := changes(t, w)
		if err != nil || batch.Closed != closeVersion || batch.Through != closeVersion-1 {
			t.Fatal(batch, err)
		}
		if len(got) != 2 || got[0] != (locus.Change{ID: id, Version: exitVersion, Kind: locus.Exit}) || got[1] != (locus.Change{ID: id, Version: enterVersion, Kind: locus.Enter}) {
			t.Fatal(got)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestRegionPartialFrontier(t *testing.T) {
	s := newSpace(t, config(3))
	for i := range 12 {
		insert(t, s, point(t, int32(i), 3))
	}
	w, err := s.Watch(region(t, 0, 3))
	if err != nil {
		t.Fatal(err)
	}
	v, err := w.Region(region(t, 20, 3))
	if err != nil {
		t.Fatal(err)
	}
	if got := initial(t, w); len(got) != 1 {
		t.Fatal(got)
	}
	var out [1]locus.Change
	count := 0
	for {
		batch, err := w.Read(out[:], 1)
		count += batch.Count
		if count < 11 && batch.Through >= v {
			t.Fatal("frontier crossed unfinished region group")
		}
		if batch.Count == 1 && (out[0].Kind != locus.Enter || out[0].Version != v) {
			t.Fatal(out[0])
		}
		if err == iox.ErrWouldBlock {
			if count != 11 || batch.Through != v {
				t.Fatal(count, batch)
			}
			break
		}
		if err != iox.ErrMore {
			t.Fatal(err)
		}
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestExhaustionRecoveryAndSeal(t *testing.T) {
	c := config(2)
	c.Subscriptions, c.Snapshots = 1, 1
	s := newSpace(t, c)
	id, _ := insert(t, s, point(t, 0, 2))
	w, err := s.Watch(region(t, 2, 2))
	if err != nil {
		t.Fatal(err)
	}
	initial(t, w)
	snap, err := s.Snapshot()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.Snapshot(); err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	full := false
	for i := range 20 {
		// Each move crosses the boundary and must survive until the watch reads it.
		_, err := s.Replace(id, point(t, int32(3*(1-i%2)), 2))
		if err == iox.ErrWouldBlock {
			full = true
			break
		}
		if err != nil {
			t.Fatal(err)
		}
	}
	if !full {
		t.Fatal("history did not exhaust bounded frames")
	}
	if _, err := w.Close(); err != nil {
		t.Fatalf("close with four occupied frames: %v", err)
	}
	if _, _, err := changes(t, w); err != nil {
		t.Fatal(err)
	}
	for i := range 30 {
		if _, err := s.Replace(id, point(t, int32(i%2), 2)); err != nil {
			t.Fatalf("capacity not recovered: %v", err)
		}
	}
	w, err = s.Watch(region(t, 2, 2))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.Close(); err != nil {
		t.Fatal(err)
	}
	if s.Settled() {
		t.Fatal("settled with live leases")
	}
	if _, _, err := s.Insert(point(t, 0, 2)); err != locus.ErrClosed {
		t.Fatal(err)
	}
	if _, err := s.Snapshot(); err != locus.ErrClosed {
		t.Fatal(err)
	}
	if _, err := w.Region(region(t, 3, 2)); err != locus.ErrClosed {
		t.Fatal(err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
	snap.Release()
	if !s.Settled() {
		t.Fatal("returned leases did not settle")
	}
	if _, err := s.Close(); err != nil {
		t.Fatal(err)
	}
	if s.Bytes() == 0 || s.Config() != c {
		t.Fatal("configuration accounting")
	}
}
