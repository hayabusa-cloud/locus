// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"fmt"
	"slices"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

func TestBallQueryCorner(t *testing.T) {
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities = 2
		s := newSpace(t, c)
		p := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{6, 8}})
		id, _ := insert(t, s, p)
		insert(t, s, makeShape(t, spec.Shape{Dim: dim, A: [3]int32{7, 9}, Radius: 1}))

		// The node's nearest point to the origin is (6,8), exactly ten units away.
		// The second entity's bounding box also touches there, but its ball misses.
		for _, radius := range []int32{9, 10} {
			q := region(t, radius, dim)
			v, err := s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
			cur, err := v.Query(q)
			if err != nil {
				t.Fatal(err)
			}
			w, err := s.Watch(q)
			if err != nil {
				t.Fatal(err)
			}
			for _, read := range []struct {
				name string
				next func([]locus.Entity, int) (int, error)
			}{{"query", cur.Next}, {"initial", w.Initial}} {
				var rows [2]locus.Entity
				n, err := read.next(rows[:], 1)
				if radius == 9 {
					if n != 0 || err != nil {
						t.Errorf("%dD %s missed corner: first visit = %d, %v", dim, read.name, n, err)
					}
					continue
				}
				if n != 0 || err != iox.ErrMore {
					t.Errorf("%dD %s tangent: first visit = %d, %v", dim, read.name, n, err)
				}
				n, err = read.next(rows[:], 2)
				if n != 1 || err != nil || rows[0] != (locus.Entity{ID: id, Shape: p}) {
					t.Errorf("%dD %s tangent: got %v, %v", dim, read.name, rows[:n], err)
				}
			}
			v.Release()
			if err := w.Cancel(); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestWatchReleasesConsumedFrame(t *testing.T) {
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities, c.Subscriptions, c.Writers = 1, 1, 1
		s := newSpace(t, c)
		in, out := point(t, 0, dim), point(t, 1, dim)
		id, _ := insert(t, s, in)
		// Keep two older frames pinned so only two slots can carry watch history.
		for _, shape := range []locus.Shape{out, in} {
			old, err := s.Snapshot()
			if err != nil {
				t.Fatal(err)
			}
			defer old.Release()
			if _, err := s.Replace(id, shape); err != nil {
				t.Fatal(err)
			}
		}
		w, err := s.Watch(in)
		if err != nil {
			t.Fatal(err)
		}
		view, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		v1, err := s.Replace(id, out)
		if err != nil {
			t.Fatal(err)
		}
		if got := initial(t, w); len(got) != 1 || got[id] != in {
			t.Fatal("activation view changed", got)
		}
		if _, err := s.Replace(id, in); err != iox.ErrWouldBlock {
			t.Fatalf("snapshot still owns the activation frame: %v", err)
		}
		view.Release()
		v2, err := s.Replace(id, in)
		if err != nil {
			t.Fatalf("completed activation still holds its frame: %v", err)
		}
		if _, err := s.Replace(id, out); err != iox.ErrWouldBlock {
			t.Fatalf("both change frames are unread: %v", err)
		}
		var rows [1]locus.Change
		b, err := w.Read(rows[:], 1)
		if err != iox.ErrMore || b.Count != 1 || b.Through != v1 || rows[0] != (locus.Change{ID: id, Version: v1, Kind: locus.Exit}) {
			t.Fatal(b, err, rows)
		}
		if n, err := w.Initial(nil, 0); n != 0 || err != nil {
			t.Fatalf("completed Initial after reading version %d: %d, %v", v1, n, err)
		}
		v3, err := s.Replace(id, out)
		if err != nil {
			t.Fatalf("completed change still holds its frame: %v", err)
		}
		cut, err := w.Close()
		if err != nil {
			t.Fatal(err)
		}
		got, b, err := changes(t, w)
		want := []locus.Change{{ID: id, Version: v2, Kind: locus.Enter}, {ID: id, Version: v3, Kind: locus.Exit}}
		if err != nil || b.Through != v3 || b.Closed != cut || !slices.Equal(got, want) {
			t.Fatal(got, b, err)
		}
	}
}

func watchBox(t testing.TB, dim int, lo, hi int32) locus.Shape {
	t.Helper()
	var q locus.Shape
	var err error
	if dim == 2 {
		q, err = locus.Rect(lo, -10, hi, 10)
	} else {
		q, err = locus.Box(lo, -10, -10, hi, 10, 10)
	}
	if err != nil {
		t.Fatal(err)
	}
	return q
}

func TestMovingRank(t *testing.T) {
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities = 5 // Three padding leaves in the complete heap.
		s := newSpace(t, c)
		origin := point(t, 0, dim)
		a, _ := insert(t, s, origin)
		b, _ := insert(t, s, origin)
		for i := 1; i <= 3; i++ {
			insert(t, s, point(t, int32(i)*4096, dim))
		}
		check := func(q locus.Shape, ids ...locus.ID) {
			t.Helper()
			w, err := s.Watch(q)
			if err != nil {
				t.Fatal(err)
			}
			got := initial(t, w)
			if len(got) != len(ids) {
				t.Fatalf("%dD: got %v, want %v", dim, got, ids)
			}
			for _, id := range ids {
				if _, ok := got[id]; !ok {
					t.Fatalf("%dD: missing %v", dim, id)
				}
			}
			if err := w.Cancel(); err != nil {
				t.Fatal(err)
			}
		}
		far := point(t, 16384, dim)
		if _, err := s.Replace(a, far); err != nil {
			t.Fatal(err)
		}
		check(origin, b)
		check(far, a)
		if _, err := s.Replace(a, region(t, 4, dim)); err != nil {
			t.Fatal(err)
		}
		check(origin, a, b)
		check(point(t, -4, dim), a)
		if _, err := s.Remove(a); err != nil {
			t.Fatal(err)
		}
		check(point(t, -4, dim))
		fresh, _ := insert(t, s, origin)
		check(origin, fresh, b)
	}
}

func TestCursorContinuation(t *testing.T) {
	for _, dim := range []int{2, 3} {
		for _, tc := range []struct {
			live   int
			visits []int
		}{
			{0, []int{0}},
			{1, []int{1}},
			{2, []int{0, 1, 1}},
			{3, []int{0, 0, 1, 1, 0, 1, 0}},
			// Two silent visits follow the fifth match inside its eight-leaf subtree.
			{5, []int{0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0}},
		} {
			for _, capacity := range []int{max(1, tc.live), 1024} {
				t.Run(fmt.Sprintf("%dD/%dof%d", dim, tc.live, capacity), func(t *testing.T) {
					checkCursorVisits(t, dim, tc.live, capacity, tc.visits)
				})
			}
		}
	}
}

func checkCursorVisits(t *testing.T, dim, live, capacity int, visits []int) {
	c := config(dim)
	c.Entities = capacity
	s := newSpace(t, c)
	p := point(t, 0, dim)
	ids := make([]locus.ID, live)
	for i := range ids {
		ids[i], _ = insert(t, s, p)
	}
	view, err := s.Snapshot()
	if err != nil {
		t.Fatal(err)
	}
	q, err := view.Query(p)
	if err != nil {
		t.Fatal(err)
	}
	w, err := s.Watch(p)
	if err != nil {
		t.Fatal(err)
	}
	var queried, initial [1]locus.Entity
	var seen int
	for i, count := range visits {
		want := iox.ErrMore
		if i+1 == len(visits) {
			want = nil
		}
		n, err := q.Next(queried[:], 1)
		m, initialErr := w.Initial(initial[:], 1)
		if n != count || m != count || err != want || initialErr != want {
			t.Fatalf("%dD visit %d: query %d, %v; initial %d, %v", dim, i, n, err, m, initialErr)
		}
		if n != 0 {
			if queried[0] != initial[0] || initial[0].ID != ids[seen] {
				t.Fatalf("visit %d returned the wrong entity", i)
			}
			seen++
		}
	}
	view.Release()
	v, err := w.Region(point(t, 1, dim))
	if err != nil {
		t.Fatal(err)
	}
	var row [1]locus.Change
	seen = 0
	for i, count := range visits {
		through, want := w.Version(), iox.ErrMore
		if i+1 == len(visits) {
			through, want = v, iox.ErrWouldBlock
		}
		batch, err := w.Read(row[:], 1)
		if batch != (locus.Batch{Count: count, Through: through}) || err != want {
			t.Fatalf("%dD change visit %d: %+v, %v", dim, i, batch, err)
		}
		if batch.Count != 0 {
			if row[0] != (locus.Change{ID: ids[seen], Version: v, Kind: locus.Exit}) {
				t.Fatalf("%dD change visit %d: %+v", dim, i, row[0])
			}
			seen++
		}
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestReadAcrossClosingAndPartialVersions(t *testing.T) {
	c := config(2)
	c.Entities = 3
	s := newSpace(t, c)
	q := point(t, 0, 2)
	id, _ := insert(t, s, point(t, 1, 2))
	insert(t, s, point(t, 2, 2))
	insert(t, s, point(t, 3, 2))
	w, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	initial(t, w)
	other, err := s.Watch(q)
	if err != nil {
		t.Fatal(err)
	}
	if err := other.Cancel(); err != nil {
		t.Fatal(err)
	}
	move, err := s.Replace(id, q)
	if err != nil {
		t.Fatal(err)
	}
	expand, err := w.Region(region(t, 4, 2))
	if err != nil {
		t.Fatal(err)
	}
	var rows [2]locus.Change
	batch, err := w.Read(rows[:], 32)
	if err != iox.ErrMore || batch != (locus.Batch{Count: 2, Through: move}) ||
		rows[0] != (locus.Change{ID: id, Kind: locus.Enter, Version: move}) ||
		rows[1].Version != expand || rows[1].Kind != locus.Enter {
		t.Fatal(rows, batch, err)
	}
	last, done, err := changes(t, w)
	if err != iox.ErrWouldBlock || done.Through != expand || len(last) != 1 ||
		last[0].Kind != locus.Enter || last[0].Version != expand || last[0].ID == rows[1].ID {
		t.Fatal(last, done, err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestReadResumesAfterPublication(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		q := point(t, 0, dim)
		first, _ := insert(t, s, q)
		view, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		w, err := s.Watch(point(t, 1, dim))
		if err != nil {
			t.Fatal(err)
		}
		second, added := insert(t, s, q)
		cursor, err := view.Query(q)
		if err != nil {
			t.Fatal(err)
		}
		// Both retained frames still hold one live leaf after the insertion.
		var members [1]locus.Entity
		if n, err := cursor.Next(members[:], 1); n != 1 || err != nil || members[0] != (locus.Entity{ID: first, Shape: q}) {
			t.Fatal(n, err, members)
		}
		view.Release()
		if n, err := w.Initial(members[:], 1); n != 0 || err != nil {
			t.Fatal(n, err)
		}
		var rows [2]locus.Change
		if batch, err := w.Read(rows[:], 1); batch != (locus.Batch{Through: added}) || err != iox.ErrWouldBlock {
			t.Fatal(batch, err)
		}
		move, err := w.Region(q)
		if err != nil {
			t.Fatal(err)
		}
		b, err := w.Read(rows[:], 2) // Visit the root and the first leaf.
		if err != iox.ErrMore || b != (locus.Batch{Count: 1, Through: added}) || rows[0] != (locus.Change{ID: first, Version: move, Kind: locus.Enter}) {
			t.Fatal(b, err, rows)
		}
		removed, err := s.Remove(second)
		if err != nil {
			t.Fatal(err)
		}
		b, err = w.Read(rows[:], 2)
		want := [2]locus.Change{
			{ID: second, Version: move, Kind: locus.Enter},
			{ID: second, Version: removed, Kind: locus.Exit},
		}
		if err != iox.ErrWouldBlock || b != (locus.Batch{Count: 2, Through: removed}) || rows != want {
			t.Fatal(b, err, rows)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchBoxRestriction(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		for x := int32(-6); x < 6; x++ {
			insert(t, s, point(t, x, dim))
		}
		edge, _ := insert(t, s, point(t, 6, dim))
		// Both the ball and the box keep contact when the face moves to 5.
		insert(t, s, region(t, 6, dim))
		insert(t, s, watchBox(t, dim, 5, 6))
		w, err := s.Watch(watchBox(t, dim, 0, 8))
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		v, err := w.Region(watchBox(t, dim, 0, 9))
		if err != nil {
			t.Fatal(err)
		}
		var rows [1]locus.Change
		b, err := w.Read(rows[:], 1)
		if err != iox.ErrWouldBlock || b.Count != 0 || b.Through != v {
			t.Fatalf("identical restrictions should finish at the root: %+v %v", b, err)
		}
		v, err = w.Region(watchBox(t, dim, 0, 5))
		if err != nil {
			t.Fatal(err)
		}
		got, b, err := changes(t, w)
		if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, []locus.Change{{ID: edge, Version: v, Kind: locus.Exit}}) {
			t.Fatal(got, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchPointRestriction(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		origin := point(t, 0, dim)
		insert(t, s, origin)
		insert(t, s, makeShape(t, spec.Shape{Dim: dim, A: [3]int32{2, 2, 2}}))
		w, err := s.Watch(origin)
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		// Both the point and the box meet the root extent only at the origin.
		next := makeShape(t, spec.Shape{Dim: dim, Box: true, A: [3]int32{-1, -1, -1}})
		v, err := w.Region(next)
		if err != nil {
			t.Fatal(err)
		}
		var row [1]locus.Change
		if b, err := w.Read(row[:], 1); b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
			t.Fatalf("%dD singleton restriction: %v, %v", dim, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchBallCoverage(t *testing.T) {
	for _, dim := range []int{2, 3} {
		c := config(dim)
		c.Entities = 5
		s := newSpace(t, c)
		corner, radius := [3]int32{3, 4}, int32(5)
		if dim == 3 {
			corner, radius = [3]int32{1, 2, 2}, 3
		}
		lower := [3]int32{-corner[0], -corner[1], -corner[2]}
		left, _ := insert(t, s, makeShape(t, spec.Shape{Dim: dim, A: lower}))
		right, _ := insert(t, s, makeShape(t, spec.Shape{Dim: dim, A: corner}))
		insert(t, s, region(t, 1, dim))
		insert(t, s, makeShape(t, spec.Shape{Dim: dim, Box: true}))
		box := makeShape(t, spec.Shape{Dim: dim, Box: true, A: lower, B: corner})
		w, err := s.Watch(box)
		if err != nil {
			t.Fatal(err)
		}
		if got := initial(t, w); len(got) != 4 {
			t.Fatal("initial members", got)
		}
		var row [1]locus.Change
		for _, next := range []locus.Shape{region(t, radius, dim), region(t, radius+1, dim), box} {
			v, err := w.Region(next)
			if err != nil {
				t.Fatal(err)
			}
			b, err := w.Read(row[:], 1)
			if b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
				t.Fatal("enclosed extent", b, err)
			}
		}
		v, err := w.Region(region(t, radius-1, dim))
		if err != nil {
			t.Fatal(err)
		}
		got, b, err := changes(t, w)
		want := []locus.Change{{ID: left, Version: v, Kind: locus.Exit}, {ID: right, Version: v, Kind: locus.Exit}}
		if !slices.Equal(got, want) || b.Through != v || err != iox.ErrWouldBlock {
			t.Fatal("corners outside the smaller ball", got, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchBallTangency(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		ball := func(x, y, r int32) locus.Shape {
			return makeShape(t, spec.Shape{Dim: dim, A: [3]int32{x, y}, Radius: r})
		}
		insert(t, s, point(t, -2, dim))
		left, _ := insert(t, s, point(t, -1, dim))
		right, _ := insert(t, s, point(t, 1, dim))
		insert(t, s, point(t, 2, dim))
		w, err := s.Watch(ball(1, 1, 1))
		if err != nil {
			t.Fatal(err)
		}
		if members := initial(t, w); len(members) != 1 || members[right] != point(t, 1, dim) {
			t.Fatal(members)
		}
		// All three balls have the same nearest and farthest distances to the segment.
		for _, move := range []struct {
			region  locus.Shape
			crosses bool
		}{{ball(1, -1, 1), false}, {ball(-1, 1, 1), true}} {
			v, err := w.Region(move.region)
			if err != nil {
				t.Fatal(err)
			}
			got, b, err := changes(t, w)
			var want []locus.Change
			if move.crosses {
				want = []locus.Change{{ID: left, Kind: locus.Enter, Version: v}, {ID: right, Kind: locus.Exit, Version: v}}
			}
			if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, want) {
				t.Fatal(got, want, b, err)
			}
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchBallContact(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		corner := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{4, 4}})
		for range 2 {
			insert(t, s, corner)
		}
		w, err := s.Watch(region(t, 4, dim))
		if err != nil {
			t.Fatal(err)
		}
		if got := initial(t, w); len(got) != 0 {
			t.Fatal(got)
		}
		v, err := w.Region(region(t, 5, dim))
		if err != nil {
			t.Fatal(err)
		}
		var row [1]locus.Change
		if b, err := w.Read(row[:], 1); b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
			t.Fatal("both balls miss the corner", b, err)
		}
		if _, err := w.Region(point(t, 0, dim)); err != nil {
			t.Fatal(err)
		}
		// These balls meet the unit ball at (2/3, 2/3, 0). No integer point belongs to both.
		ball := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{2, 2}, Radius: 2})
		a, _ := insert(t, s, ball)
		b, _ := insert(t, s, ball)
		v, err = w.Region(region(t, 1, dim))
		if err != nil {
			t.Fatal(err)
		}
		got, batch, err := changes(t, w)
		want := []locus.Change{{ID: a, Version: v, Kind: locus.Enter}, {ID: b, Version: v, Kind: locus.Enter}}
		if err != iox.ErrWouldBlock || batch.Through != v || !slices.Equal(got, want) {
			t.Fatal(got, batch, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}
