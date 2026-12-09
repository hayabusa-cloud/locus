// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"fmt"
	"math"
	"sync"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
)

func TestFourFrames(t *testing.T) {
	for _, writers := range []int{1, 8} {
		c := config(2)
		c.Writers = writers
		s := newSpace(t, c)
		id, _ := insert(t, s, point(t, 0, 2))
		var views [4]locus.Snapshot
		for i := range views {
			if _, err := s.Replace(id, point(t, int32(i), 2)); err != nil {
				t.Fatal(err)
			}
			var err error
			if views[i], err = s.Snapshot(); err != nil {
				t.Fatal(err)
			}
		}
		next := point(t, 4, 2)
		if _, err := s.Replace(id, next); err != iox.ErrWouldBlock {
			t.Fatalf("four pinned frames with %d writers: %v", writers, err)
		}
		views[0].Release()
		if _, err := s.Replace(id, next); err != nil {
			t.Fatal(err)
		}
		for i := 1; i < len(views); i++ {
			if e, ok := views[i].Lookup(id); !ok || e.Shape != point(t, int32(i), 2) {
				t.Fatal("overwrote a retained frame", i)
			}
			views[i].Release()
		}
	}
}

func TestPausedWatchAcrossRegionMoves(t *testing.T) {
	for _, dim := range []int{2, 3} {
		t.Run(fmt.Sprintf("%dD", dim), func(t *testing.T) {
			c := config(dim)
			c.Entities, c.Subscriptions, c.Snapshots, c.Writers = 1, 2, 1, 1
			s := newSpace(t, c)
			in, out := point(t, 0, dim), point(t, 9, dim)
			id, _ := insert(t, s, in)
			paused, err := s.Watch(in)
			if err != nil {
				t.Fatal(err)
			}
			moving, err := s.Watch(in)
			if err != nil {
				t.Fatal(err)
			}
			if got := initial(t, moving); len(got) != 1 || got[id] != in {
				t.Fatal("moving watch initial members", got)
			}
			snap, err := s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
			var row [1]locus.Change
			version := moving.Version()
			for step := range 32 {
				target, kind := out, locus.Exit
				if step%2 != 0 {
					target, kind = in, locus.Enter
				}
				next, err := moving.Region(target)
				if err != nil || next != version+1 {
					t.Fatalf("%dD move %d after version %d returned (%d, %v)", dim, step+1, version, next, err)
				}
				version = next
				batch, err := moving.Read(row[:], 1)
				if err != iox.ErrWouldBlock || batch.Count != 1 || batch.Through != next ||
					row[0] != (locus.Change{ID: id, Kind: kind, Version: next}) {
					t.Fatal("moving watch", batch, err, row)
				}
			}
			moved, err := s.Replace(id, out)
			if err != nil || moved != version+1 {
				t.Fatal("entity move", moved, err)
			}
			cut, err := paused.Close()
			if err != nil || cut != moved+1 {
				t.Fatal("paused watch cut", cut, err)
			}
			if got := initial(t, paused); len(got) != 1 || got[id] != in {
				t.Fatal("paused watch lost its initial frame", got)
			}
			for v := paused.Version() + 1; v < moved; v++ {
				batch, err := paused.Read(row[:], 1)
				if err != iox.ErrMore || batch != (locus.Batch{Through: v}) {
					t.Fatalf("foreign version %d returned %+v, %v", v, batch, err)
				}
			}
			batch, err := paused.Read(row[:], 1)
			if err != nil || batch != (locus.Batch{Count: 1, Through: moved, Closed: cut}) ||
				row[0] != (locus.Change{ID: id, Version: moved, Kind: locus.Exit}) {
				t.Fatal("last event and cut", batch, err, row)
			}
			if e, ok := snap.Lookup(id); !ok || e.Shape != in {
				t.Fatal("snapshot lost its frame", e, ok)
			}
			snap.Release()
			if err := moving.Cancel(); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestOwnSilentRegionMoves(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		snap, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		w, err := s.Watch(point(t, 0, dim))
		if err != nil {
			t.Fatal(err)
		}
		const moves = 16
		for i := 1; i <= moves; i++ {
			v, err := w.Region(point(t, int32(i), dim))
			if v != w.Version()+locus.Version(i) || err != nil {
				t.Fatalf("%dD region move %d: %d, %v", dim, i, v, err)
			}
		}
		id, entered := insert(t, s, point(t, moves, dim))
		cut, err := w.Close()
		if err != nil || cut != entered+1 {
			t.Fatal(cut, err)
		}
		if _, ok := snap.Lookup(id); ok || len(initial(t, w)) != 0 {
			t.Fatal("old snapshot or initial membership changed")
		}
		snap.Release()
		var row [1]locus.Change
		for v := w.Version() + 1; v < entered; v++ {
			batch, err := w.Read(row[:], 1)
			if err != iox.ErrMore || batch != (locus.Batch{Through: v}) {
				t.Fatal(v, batch, err)
			}
		}
		batch, err := w.Read(row[:], 1)
		if err != nil || batch != (locus.Batch{Through: entered, Count: 1, Closed: cut}) ||
			row[0] != (locus.Change{Version: entered, ID: id, Kind: locus.Enter}) {
			t.Fatal(batch, err, row[0])
		}
	}
}

func TestRowlessRegionHistory(t *testing.T) {
	const moves = 12
	for _, dim := range []int{2, 3} {
		// Every box contains only the left point. Changing its right edge
		// changes the root clip and adds two empty visits to the read.
		var boxes [2][2]locus.Shape
		for lo := range boxes {
			for hi := range boxes[lo] {
				boxes[lo][hi] = watchBox(t, dim, -2-int32(lo), -1+int32(hi))
			}
		}
		for mask := range 1 << moves {
			s := newSpace(t, locus.Config{Dimensions: dim, Entities: 2, Subscriptions: 1, Snapshots: 1, Writers: 1})
			left, _ := insert(t, s, point(t, -2, dim))
			insert(t, s, point(t, 2, dim))
			w, err := s.Watch(boxes[0][0])
			if err != nil {
				t.Fatal(err)
			}
			if got := initial(t, w); len(got) != 1 || got[left] != point(t, -2, dim) {
				t.Fatal(got)
			}
			long := func(i int) bool { return mask&(1<<i) != 0 }
			var published, older, hi int
			var next locus.Shape
			for i := range moves {
				if i >= 2 && long(i-2) {
					older++ // This move's frame now predates the current head.
				}
				if long(i) {
					hi = 1 - hi
				}
				next = boxes[(i+1)%2][hi]
				v, err := w.Region(next)
				if older == 3 {
					if v != 0 || err != iox.ErrWouldBlock {
						t.Fatalf("%dD mask %b move %d with three older frames: %d, %v", dim, mask, i, v, err)
					}
					break
				}
				published++
				if v != w.Version()+locus.Version(published) || err != nil {
					t.Fatalf("%dD mask %b move %d: %d, %v", dim, mask, i, v, err)
				}
			}
			var row [1]locus.Change
			for i := range published {
				v := w.Version() + locus.Version(i+1)
				if long(i) {
					for range 2 {
						page, err := w.Read(row[:], 1)
						if err != iox.ErrMore || page != (locus.Batch{Through: v - 1}) {
							t.Fatalf("%dD mask %b partial version %d: %+v, %v", dim, mask, v, page, err)
						}
					}
				}
				want := iox.ErrMore
				if i+1 == published {
					want = iox.ErrWouldBlock
				}
				page, err := w.Read(row[:], 1)
				if err != want || page != (locus.Batch{Through: v}) {
					t.Fatalf("%dD mask %b completed version %d: %+v, %v", dim, mask, v, page, err)
				}
			}
			if published < moves {
				if v, err := w.Region(next); err != nil || v != w.Version()+locus.Version(published+1) {
					t.Fatalf("%dD mask %b retry after drain: %d, %v", dim, mask, v, err)
				}
			}
		}
	}
}

func TestReadAcrossQuietHistory(t *testing.T) {
	const gap = 32
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		insert(t, s, point(t, -2, dim))
		right, _ := insert(t, s, point(t, 2, dim))
		w, err := s.Watch(watchBox(t, dim, -2, -1))
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		quiet := func(hi int32) {
			t.Helper()
			for i := range gap {
				if _, err := w.Region(watchBox(t, dim, int32(-3+i%2), hi)); err != nil {
					t.Fatal(err)
				}
			}
		}
		quiet(-1)
		// This move emits no rows but needs a root visit and two leaf visits.
		moved, err := w.Region(watchBox(t, dim, -2, 0))
		if err != nil {
			t.Fatal(err)
		}
		quiet(0)
		entered, err := s.Replace(right, point(t, 0, dim))
		if err != nil {
			t.Fatal(err)
		}
		quiet(0)
		cut, err := w.Close()
		if err != nil {
			t.Fatal(err)
		}
		for i := range gap {
			if _, err := s.Replace(right, point(t, int32(3+i%2), dim)); err != nil {
				t.Fatal(err)
			}
		}
		var row [1]locus.Change
		check := func(budget int, want locus.Batch, control error) {
			t.Helper()
			if got, err := w.Read(row[:], budget); got != want || err != control {
				t.Fatalf("%dD, budget %d: got %+v, %v; want %+v, %v", dim, budget, got, err, want, control)
			}
		}
		check(gap+1, locus.Batch{Through: moved - 1}, iox.ErrMore)
		check(1, locus.Batch{Through: moved - 1}, iox.ErrMore)
		check(gap, locus.Batch{Through: entered - 2}, iox.ErrMore)
		check(math.MaxInt, locus.Batch{Through: entered, Count: 1}, iox.ErrMore)
		if row[0] != (locus.Change{ID: right, Kind: locus.Enter, Version: entered}) {
			t.Fatal(row[0])
		}
		check(math.MaxInt, locus.Batch{Through: cut - 1, Closed: cut}, nil)
	}
}

func TestReadFourRetainedCrossings(t *testing.T) {
	c := config(2)
	c.Subscriptions = 6
	s := newSpace(t, c)
	in, out := point(t, 0, 2), point(t, 1, 2)
	id, _ := insert(t, s, out)
	watch := func(region locus.Shape) locus.Subscription {
		t.Helper()
		w, err := s.Watch(region)
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		return w
	}
	// Each foreign close adds a quiet version without claiming another frame.
	var other [5]locus.Subscription
	for i := range other {
		other[i] = watch(point(t, 9, 2))
	}
	w := watch(in)
	var want [4]locus.Change
	for i := range other {
		if _, err := other[i].Close(); err != nil {
			t.Fatal(err)
		}
		if i < len(want) {
			target, kind := in, locus.Enter
			if i%2 == 1 {
				target, kind = out, locus.Exit
			}
			v, err := s.Replace(id, target)
			if err != nil {
				t.Fatal(err)
			}
			want[i] = locus.Change{ID: id, Version: v, Kind: kind}
		}
	}
	if _, err := s.Replace(id, in); err != iox.ErrWouldBlock {
		t.Fatal("four retained crossings", err)
	}
	cut, err := s.Close()
	if err != nil {
		t.Fatal(err)
	}
	var rows [5]locus.Change
	batch, err := w.Read(rows[:], math.MaxInt)
	if err != nil || batch != (locus.Batch{Through: cut - 1, Closed: cut, Count: 4}) ||
		[4]locus.Change(rows[:4]) != want {
		t.Fatal(batch, err, rows)
	}
}

func TestWatchReusesFramesAfterCancel(t *testing.T) {
	c := config(2)
	c.Entities, c.Subscriptions = 1, 1
	s := newSpace(t, c)
	in, out := point(t, 0, 2), point(t, 1, 2)
	id, _ := insert(t, s, out)
	w, err := s.Watch(in)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, w)
	for _, shape := range [...]locus.Shape{in, out, in, out} {
		if _, err := s.Replace(id, shape); err != nil {
			t.Fatal(err)
		}
	}
	cut, err := w.Close()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := s.Replace(id, in); err != iox.ErrWouldBlock {
		t.Fatalf("four unread crossings: %v", err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
	// The next Watch must publish using a frame from the previous generation.
	fresh, err := s.Watch(out)
	if err != nil || fresh.Version() != cut+1 {
		t.Fatalf("next watch at %d after cut %d: %v", fresh.Version(), cut, err)
	}
	if rows := initial(t, fresh); len(rows) != 1 || rows[id] != out {
		t.Fatalf("new watch initial members: %v", rows)
	}
	if err := fresh.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestOtherWatchSlotReuse(t *testing.T) {
	c := config(2)
	c.Entities, c.Subscriptions, c.Writers = 1, 2, 1
	s := newSpace(t, c)
	in := point(t, 0, 2)
	paused, err := s.Watch(in)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, paused)
	last := paused.Version()
	for range 32 {
		w, err := s.Watch(in)
		if err != nil || w.Version() != last+1 {
			t.Fatalf("watch after %d: %d, %v", last, w.Version(), err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
		last = w.Version() + 1
	}
	id, v := insert(t, s, in)
	cut, err := s.Close()
	if err != nil || v != last+1 || cut != v+1 {
		t.Fatal("last entity update and close", v, cut, err)
	}
	var row [1]locus.Change
	for next := paused.Version() + 1; next <= last; next++ {
		b, err := paused.Read(row[:], 1)
		if err != iox.ErrMore || b != (locus.Batch{Through: next}) {
			t.Fatalf("through %d: %+v, %v", next, b, err)
		}
	}
	b, err := paused.Read(row[:], 1)
	if err != nil || b != (locus.Batch{Count: 1, Through: v, Closed: cut}) ||
		row[0] != (locus.Change{ID: id, Kind: locus.Enter, Version: v}) || !s.Settled() {
		t.Fatal(b, err, row)
	}
}

func TestSilentEntityVersions(t *testing.T) {
	for _, dim := range []int{2, 3} {
		t.Run(fmt.Sprintf("%dD", dim), func(t *testing.T) {
			c := config(dim)
			c.Entities, c.Subscriptions, c.Snapshots = 1, 1, 1
			s := newSpace(t, c)
			original := point(t, 2, dim)
			id, _ := insert(t, s, original)
			w, err := s.Watch(region(t, 4, dim))
			if err != nil {
				t.Fatal(err)
			}
			snap, err := s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
			defer snap.Release()
			for i := range 32 {
				v, err := s.Replace(id, point(t, int32(3-i%2), dim))
				if err != nil || v != w.Version()+locus.Version(i)+1 {
					t.Fatalf("inside move %d: %d, %v", i+1, v, err)
				}
			}
			exit, err := s.Replace(id, point(t, 8, dim))
			if err != nil {
				t.Fatal(err)
			}
			for i := range 32 {
				v, err := s.Replace(id, point(t, int32(9-i%2), dim))
				if err != nil || v != exit+locus.Version(i)+1 {
					t.Fatalf("outside move %d: %d, %v", i+1, v, err)
				}
			}
			cut, err := s.Close()
			if err != nil {
				t.Fatal(err)
			}
			if members := initial(t, w); len(members) != 1 || members[id] != original {
				t.Fatal("initial frame", members)
			}
			if e, ok := snap.Lookup(id); !ok || e.Shape != original {
				t.Fatal("snapshot", e, ok)
			}
			var row [1]locus.Change
			for v := w.Version() + 1; v < cut; v++ {
				want, control := locus.Batch{Through: v}, iox.ErrMore
				if v == exit {
					want.Count = 1
				}
				if v+1 == cut {
					want.Closed, control = cut, nil
				}
				got, err := w.Read(row[:], 1)
				if got != want || err != control ||
					(v == exit && row[0] != (locus.Change{ID: id, Version: v, Kind: locus.Exit})) {
					t.Fatalf("version %d: %+v, %v, row %+v", v, got, err, row)
				}
			}
		})
	}
}

func TestEntityCrossingsAcrossWords(t *testing.T) {
	c := config(3)
	c.Entities, c.Subscriptions = 1, 130
	s := newSpace(t, c)
	left, right := point(t, 0, 3), point(t, 2, 3)
	id, _ := insert(t, s, left)
	regions := [...]locus.Shape{left, right, region(t, 4, 3), point(t, 9, 3)}
	var watches [130]locus.Subscription
	for i := range watches {
		w, err := s.Watch(regions[i%len(regions)])
		if err != nil {
			t.Fatal(i, err)
		}
		initial(t, w)
		watches[i] = w
	}
	var row [1]locus.Change
	for i, w := range watches {
		b, err := w.Read(row[:], len(watches))
		if err != iox.ErrWouldBlock || b != (locus.Batch{Through: watches[len(watches)-1].Version()}) {
			t.Fatal(i, b, err)
		}
	}
	move, err := s.Replace(id, right)
	if err != nil {
		t.Fatal(err)
	}
	removed, err := s.Remove(id)
	if err != nil {
		t.Fatal(err)
	}
	fresh, added := insert(t, s, left)
	cut, err := s.Close()
	if err != nil || fresh == id {
		t.Fatal(fresh, id, err)
	}
	expected := [...][3]locus.Kind{
		{locus.Exit, 0, locus.Enter}, {locus.Enter, locus.Exit, 0},
		{0, locus.Exit, locus.Enter}, {},
	}
	for i, w := range watches {
		for j, v := range [...]locus.Version{move, removed, added} {
			kind := expected[i%len(expected)][j]
			want, control, subject := locus.Batch{Through: v}, iox.ErrMore, id
			if kind != 0 {
				want.Count = 1
			}
			if v == added {
				want.Closed, control, subject = cut, nil, fresh
			}
			got, err := w.Read(row[:], 1)
			if got != want || err != control ||
				(kind != 0 && row[0] != (locus.Change{ID: subject, Version: v, Kind: kind})) {
				t.Fatalf("watch %d version %d: %+v, %v, row %+v", i, v, got, err, row)
			}
		}
	}
}

func TestSharedMoveEndpoints(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		left, right := point(t, 0, dim), point(t, 1, dim)
		a, _ := insert(t, s, left)
		b, _ := insert(t, s, left)
		w, err := s.Watch(left)
		if err != nil {
			t.Fatal(err)
		}
		if members := initial(t, w); len(members) != 2 || members[a] != left || members[b] != left {
			t.Fatal(members)
		}
		for _, move := range []struct {
			id   locus.ID
			to   locus.Shape
			kind locus.Kind
		}{{a, right, locus.Exit}, {b, right, locus.Exit}, {a, left, locus.Enter}, {b, left, locus.Enter}} {
			v, err := s.Replace(move.id, move.to)
			if err != nil {
				t.Fatal(err)
			}
			var row [1]locus.Change
			batch, err := w.Read(row[:], 1)
			if batch != (locus.Batch{Count: 1, Through: v}) || err != iox.ErrWouldBlock ||
				row[0] != (locus.Change{ID: move.id, Kind: move.kind, Version: v}) {
				t.Fatalf("%dD version %d: %+v, %v, row %+v", dim, v, batch, err, row[0])
			}
		}
	}
}

func TestSnapshotAcrossClosingVersions(t *testing.T) {
	s := newSpace(t, config(2))
	in, out := point(t, 0, 2), point(t, 1, 2)
	id, _ := insert(t, s, in)
	a, err := s.Watch(in)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, a)
	b, err := s.Watch(in)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, b)
	before, err := s.Snapshot()
	if err != nil {
		t.Fatal(err)
	}
	cut, err := b.Close()
	if err != nil {
		t.Fatal(err)
	}
	after, err := s.Snapshot()
	if err != nil || after.Version() != cut || before.Version()+1 != cut {
		t.Fatal(before.Version(), after.Version(), cut, err)
	}
	before.Release()
	if got, batch, err := changes(t, a); err != iox.ErrWouldBlock || len(got) != 0 || batch.Through != cut {
		t.Fatal(got, batch, err)
	}
	for i := range 12 {
		shape, kind := out, locus.Exit
		if i%2 != 0 {
			shape, kind = in, locus.Enter
		}
		v, err := s.Replace(id, shape)
		if err != nil {
			t.Fatal(err)
		}
		rows, batch, err := changes(t, a)
		if err != iox.ErrWouldBlock || batch.Through != v || len(rows) != 1 || rows[0] != (locus.Change{ID: id, Kind: kind, Version: v}) {
			t.Fatal(rows, batch, err)
		}
		if e, ok := after.Lookup(id); !ok || e.Shape != in {
			t.Fatal("reused a frame pinned by a snapshot of the closing version")
		}
	}
	seal, err := s.Close()
	if err != nil {
		t.Fatal(err)
	}
	for sub, want := range map[locus.Subscription]locus.Version{a: seal, b: cut} {
		rows, batch, err := changes(t, sub)
		if err != nil || len(rows) != 0 || batch.Closed != want || batch.Through+1 != want {
			t.Fatal(rows, batch, want, err)
		}
	}
	after.Release()
	if !s.Settled() {
		t.Fatal("leases still held")
	}
}

func TestIndividualCutUnderContention(t *testing.T) {
	const owners = 32
	c := config(2)
	c.Subscriptions, c.Writers = owners, 1
	s := newSpace(t, c)
	q := point(t, 0, 2)
	var leases [owners]locus.Subscription
	var cuts [owners]locus.Version
	for i := range leases {
		var err error
		if leases[i], err = s.Watch(q); err != nil {
			t.Fatal(err)
		}
		initial(t, leases[i])
		if cuts[i], err = leases[i].Close(); err != nil {
			t.Fatal(err)
		}
	}
	start := make(chan struct{})
	var group sync.WaitGroup
	for i, w := range leases {
		group.Go(func() {
			<-start
			for range 256 {
				if cut, err := w.Close(); err != nil || cut != cuts[i] {
					t.Errorf("Close = (%d, %v), want (%d, nil)", cut, err, cuts[i])
					return
				}
				if _, err := w.Region(q); err != locus.ErrClosed {
					t.Errorf("Region = %v", err)
					return
				}
			}
			if err := w.Cancel(); err != nil {
				t.Error(err)
			}
		})
	}
	close(start)
	group.Wait()
	if t.Failed() {
		return
	}
	next, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := leases[0].Close(); err != locus.ErrStale {
		t.Fatalf("released lease Close = %v", err)
	}
	if v, err := next.Close(); err != nil || v <= next.Version() {
		t.Fatalf("new lease reused an earlier cut: %d, %v", v, err)
	}
	if err := next.Cancel(); err != nil {
		t.Fatal(err)
	}
}
