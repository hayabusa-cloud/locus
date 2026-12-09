// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"runtime"
	"slices"
	"testing"
	"weak"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

func TestContractFailuresPreserveState(t *testing.T) {
	c := config(2)
	c.Entities, c.Subscriptions = 1, 1
	s := newSpace(t, c)
	p, q := point(t, 0, 2), region(t, 2, 2)
	id, v := insert(t, s, p)
	if _, _, err := s.Insert(p); err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	if _, err := s.Replace(id, point(t, 0, 3)); err != locus.ErrShape {
		t.Fatal(err)
	}
	view, err := s.Snapshot()
	if err != nil {
		t.Fatal(err)
	}
	if view.Version() != v {
		t.Fatal("refusal mutated history")
	}
	if _, err := view.Query(point(t, 0, 3)); err != locus.ErrShape {
		t.Fatal(err)
	}
	cur, err := view.Query(q)
	if err != nil {
		t.Fatal(err)
	}
	var rows [1]locus.Entity
	if _, err := cur.Next(nil, 1); err != locus.ErrBudget {
		t.Fatal(err)
	}
	if _, err := cur.Next(rows[:], 0); err != locus.ErrBudget {
		t.Fatal(err)
	}
	if n, err := cur.Next(rows[:], 1); n != 1 || err != nil {
		t.Fatal(n, err)
	}
	if n, err := cur.Next(nil, 0); n != 0 || err != nil {
		t.Fatal(n, err)
	}
	w, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.Watch(q); err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	if _, err := w.Initial(nil, 1); err != locus.ErrBudget {
		t.Fatal(err)
	}
	initial(t, w)
	if _, err := w.Initial(nil, 0); err != nil {
		t.Fatal(err)
	}
	if _, err := w.Read(nil, 1); err != locus.ErrBudget {
		t.Fatal(err)
	}
	if _, err := w.Region(point(t, 0, 3)); err != locus.ErrShape {
		t.Fatal(err)
	}
	if noop, err := w.Region(q); err != nil || noop != w.Version() {
		t.Fatal(noop, err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
	next, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Initial(rows[:], 1); err != locus.ErrStale {
		t.Fatal(err)
	}
	if _, err := w.Close(); err != locus.ErrStale {
		t.Fatal(err)
	}
	if _, err := w.Region(q); err != locus.ErrStale {
		t.Fatal(err)
	}
	if _, err := w.Read(nil, 1); err != locus.ErrStale {
		t.Fatal(err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
	if len(initial(t, next)) != 1 {
		t.Fatal("stale cancel damaged new watch")
	}
	if _, err := s.Close(); err != nil {
		t.Fatal(err)
	}
	if _, ok := view.Lookup(id); !ok {
		t.Fatal("sealing revoked a snapshot")
	}
	if err := next.Cancel(); err != nil {
		t.Fatal(err)
	}
	view.Release()
	if _, err := view.Query(q); err != locus.ErrStale {
		t.Fatal(err)
	}
	if _, ok := view.Lookup(id); ok {
		t.Fatal("released view readable")
	}
	(locus.Snapshot{}).Release()
	if !s.Settled() {
		t.Fatal("unsettled leases")
	}
}

func TestPointUpdatesWithPinnedFrames(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		p := point(t, -7, dim)
		corner := [3]int32{-7, 0, 0}
		box := makeShape(t, spec.Shape{Dim: dim, Box: true, A: corner, B: corner})
		id, _ := insert(t, s, p)
		other, _ := insert(t, s, point(t, 0, dim))
		w, err := s.Watch(p)
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		var views [4]locus.Snapshot
		for i := range views {
			if _, err := s.Replace(other, point(t, int32(i), dim)); err != nil {
				t.Fatal(err)
			}
			views[i], err = s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
		}
		head := views[3].Version()
		if got, batch, err := changes(t, w); len(got) != 0 || batch.Through != head || err != iox.ErrWouldBlock {
			t.Fatal(got, batch, err)
		}
		if _, err := s.Replace(id, point(t, -8, dim)); err != iox.ErrWouldBlock {
			t.Fatal("a material update needs a free frame", err)
		}
		for _, held := range []bool{true, false} {
			if !held {
				for _, view := range views {
					view.Release()
				}
			}
			if v, err := s.Replace(id, box); v != head || err != nil {
				t.Errorf("%dD Replace, frames held %t: got (%v, %v), want (%v, nil)", dim, held, v, err, head)
			}
			if v, err := w.Region(box); v != head || err != nil {
				t.Errorf("%dD Region, frames held %t: got (%v, %v), want (%v, nil)", dim, held, v, err, head)
			}
		}
		v, err := s.Replace(id, point(t, -8, dim))
		if err != nil {
			t.Fatal(err)
		}
		rows, batch, err := changes(t, w)
		if v != head+1 || len(rows) != 1 || rows[0] != (locus.Change{ID: id, Version: v, Kind: locus.Exit}) || batch.Through != v || err != iox.ErrWouldBlock {
			t.Errorf("%dD move from version %v returned %v, %v, %v, %v", dim, head, v, rows, batch, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchAdmissionRollback(t *testing.T) {
	c := config(2)
	c.Subscriptions = 1
	s := newSpace(t, c)
	var views [3]locus.Snapshot
	for i := range views {
		var err error
		if views[i], err = s.Snapshot(); err != nil {
			t.Fatal(err)
		}
		insert(t, s, point(t, int32(i), 2))
	}
	q := region(t, 2, 2)
	if _, err := s.Watch(q); err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	for _, view := range views {
		view.Release()
	}
	w, err := s.Watch(q)
	if err != nil {
		t.Fatal("failed activation leaked its slot", err)
	}
	if _, err = s.Close(); err != nil {
		t.Fatal(err)
	}
	if err = w.Cancel(); err != nil || !s.Settled() {
		t.Fatal(err, s.Settled())
	}
}

func TestCancelOneWatchPreservesAnother(t *testing.T) {
	s := newSpace(t, config(3))
	id, _ := insert(t, s, point(t, 0, 3))
	q := region(t, 10, 3)
	a, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	b, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, b)
	v, err := s.Replace(id, point(t, 20, 3))
	if err != nil {
		t.Fatal(err)
	}
	if err := a.Cancel(); err != nil {
		t.Fatal(err)
	}
	var got []locus.Change
	for i := range 8 {
		rows, _, err := changes(t, b)
		if err != iox.ErrWouldBlock {
			t.Fatal(err)
		}
		got = append(got, rows...)
		if _, err := s.Replace(id, point(t, 21+int32(i), 3)); err != nil {
			t.Fatal(err)
		}
	}
	rows, _, err := changes(t, b)
	got = append(got, rows...)
	if err != iox.ErrWouldBlock || len(got) != 1 || got[0] != (locus.Change{ID: id, Version: v, Kind: locus.Exit}) {
		t.Fatal(got, err)
	}
	if err := b.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestCancelDuringRegionMove(t *testing.T) {
	c := config(2)
	c.Entities, c.Subscriptions = 2, 2
	s := newSpace(t, c)
	left, right := point(t, 0, 2), point(t, 5, 2)
	id, _ := insert(t, s, left)
	other, _ := insert(t, s, left)
	watch := func(q locus.Shape) locus.Subscription {
		t.Helper()
		w, err := s.Watch(q)
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		return w
	}
	moving, fixed := watch(right), watch(left)
	replace := func(q locus.Shape) locus.Version {
		t.Helper()
		v, err := s.Replace(id, q)
		if err != nil {
			t.Fatal(err)
		}
		return v
	}
	shared := replace(right)
	move, err := moving.Region(left)
	if err != nil {
		t.Fatal(err)
	}
	var prefix [2]locus.Change
	batch, err := moving.Read(prefix[:], 8)
	if err != iox.ErrMore || batch.Count != 2 || batch.Through != shared ||
		prefix[0] != (locus.Change{ID: id, Version: shared, Kind: locus.Enter}) {
		t.Fatal(prefix, batch, err)
	}
	if prefix[1] != (locus.Change{ID: id, Version: move, Kind: locus.Exit}) &&
		prefix[1] != (locus.Change{ID: other, Version: move, Kind: locus.Enter}) {
		t.Fatal("unexpected first row of region move", prefix[1])
	}

	enter, exit := replace(left), replace(right)
	if _, err := s.Replace(id, left); err != iox.ErrWouldBlock {
		t.Fatal("four retained versions", err)
	}
	if err := moving.Cancel(); err != nil {
		t.Fatal(err)
	}
	// Only the unfinished region move was private to the cancelled watch.
	last := replace(left)
	if _, err := s.Replace(id, right); err != iox.ErrWouldBlock {
		t.Fatal("the fixed watch still needs all four crossings", err)
	}
	rows, batch, err := changes(t, fixed)
	want := []locus.Change{
		{ID: id, Version: shared, Kind: locus.Exit},
		{ID: id, Version: enter, Kind: locus.Enter},
		{ID: id, Version: exit, Kind: locus.Exit},
		{ID: id, Version: last, Kind: locus.Enter},
	}
	if err != iox.ErrWouldBlock || batch.Through != last || !slices.Equal(rows, want) {
		t.Fatalf("got %v through %d with %v, want %v through %d", rows, batch.Through, err, want, last)
	}
	if err := fixed.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestSnapshotsAcrossWatchCloseShareAFrame(t *testing.T) {
	s := newSpace(t, config(2))
	id, _ := insert(t, s, point(t, 0, 2))
	var watches [2]locus.Subscription
	for i := range watches {
		w, err := s.Watch(point(t, 0, 2))
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		watches[i] = w
	}
	take := func() locus.Snapshot {
		t.Helper()
		view, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		return view
	}
	replace := func(x int32, want error) {
		t.Helper()
		if _, err := s.Replace(id, point(t, x, 2)); err != want {
			t.Fatalf("replace at %d returned %v, want %v", x, err, want)
		}
	}
	replace(1, nil)
	before := take()
	for _, w := range watches {
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
	after := take()
	if after.Version() != before.Version()+2 {
		t.Fatal("closing two watches", before.Version(), after.Version())
	}
	replace(2, nil)
	second := take()
	replace(3, nil)
	third := take()
	replace(4, nil)
	replace(5, iox.ErrWouldBlock)
	before.Release()
	replace(5, iox.ErrWouldBlock)
	if e, ok := after.Lookup(id); !ok || e.Shape != point(t, 1, 2) {
		t.Fatal("snapshot after both watches closed lost its entity", e, ok)
	}
	after.Release()
	replace(5, nil)
	second.Release()
	third.Release()
	if _, err := s.Close(); err != nil || !s.Settled() {
		t.Fatal(err, s.Settled())
	}
}

func TestInvalidConfiguration(t *testing.T) {
	for _, c := range []locus.Config{
		{}, {Dimensions: 4, Entities: 1, Writers: 1, Snapshots: 1},
		{Dimensions: 2, Entities: 1, Writers: 1<<16 + 1, Snapshots: 1},
		{Dimensions: 2, Entities: 1, Writers: 1, Snapshots: 1, Subscriptions: -1},
	} {
		if _, err := locus.New(c); err != locus.ErrConfig {
			t.Fatal(c, err)
		}
	}
}

func TestCopiedExitLifetime(t *testing.T) {
	q := point(t, 0, 2)
	origin, exit := func() (weak.Pointer[locus.Space], locus.Change) {
		s := newSpace(t, config(2))
		id, _ := insert(t, s, q)
		sub, err := s.Watch(q)
		if err != nil {
			t.Fatal(err)
		}
		initial(t, sub)
		v, err := s.Remove(id)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := s.Close(); err != nil {
			t.Fatal(err)
		}
		rows, _, err := changes(t, sub)
		if err != nil || len(rows) != 1 || rows[0] != (locus.Change{ID: id, Version: v, Kind: locus.Exit}) || !s.Settled() {
			t.Fatal(rows, err)
		}
		return weak.Make(s), rows[0]
	}()
	for range 8 {
		runtime.GC()
		if origin.Value() == nil {
			break
		}
	}
	if origin.Value() != nil {
		t.Fatal("copied Exit retained its originating Space")
	}
	other := newSpace(t, config(2))
	id, _ := insert(t, other, q)
	if exit.ID == id {
		t.Fatal("same slot and generation in two spaces compared equal")
	}
	if _, err := other.Remove(exit.ID); err != locus.ErrStale {
		t.Fatal(err)
	}
	runtime.KeepAlive(exit)
}
