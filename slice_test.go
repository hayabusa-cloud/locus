// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"slices"
	"testing"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

func bothChanges(got []locus.Change, a, b locus.Change) bool {
	return len(got) == 2 && slices.Contains(got, a) && slices.Contains(got, b)
}

func TestWatchSlab(t *testing.T) {
	for _, sign := range []int32{1, -1} {
		ball := func(x, y, z, r int32) locus.Shape {
			return makeShape(t, spec.Shape{Dim: 3, A: [3]int32{x, y, sign * z}, Radius: r})
		}
		s := newSpace(t, config(3))
		box, _ := insert(t, s, makeShape(t, spec.Shape{Dim: 3, Box: true,
			A: [3]int32{1, 2, min(0, sign)}, B: [3]int32{4, 4, max(0, sign)}}))
		edge, _ := insert(t, s, ball(2, 0, 1, 0))
		insert(t, s, ball(-3, -3, 1, 0))
		first, second := ball(0, 0, -2, 3), ball(0, 0, -3, 4)
		w, err := s.Watch(first)
		if err != nil {
			t.Fatal(err)
		}
		if members := initial(t, w); len(members) != 1 || members[box].Dimensions() != 3 {
			t.Fatal("initial slab members", members)
		}
		start := w.Version()
		regions := [2]locus.Shape{second, first}
		for i := range 8 {
			if v, err := w.Region(regions[i%2]); err != nil || v != start+locus.Version(i+1) {
				t.Fatal("paused slab move", sign, i, v, err)
			}
		}
		var dst [1]locus.Change
		for i := range 8 {
			want := iox.ErrMore
			if i == 7 {
				want = iox.ErrWouldBlock
			}
			if b, err := w.Read(dst[:], 1); b != (locus.Batch{Through: start + locus.Version(i+1)}) || err != want {
				t.Fatal("quiet slab visit", sign, i, b, err)
			}
		}
		expect := func(q locus.Shape, id locus.ID, kind locus.Kind) {
			t.Helper()
			v, err := w.Region(q)
			if err != nil {
				t.Fatal(err)
			}
			rows, b, err := changes(t, w)
			if !slices.Equal(rows, []locus.Change{{ID: id, Version: v, Kind: kind}}) || b.Through != v || err != iox.ErrWouldBlock {
				t.Fatal("slab crossing", sign, rows, b, err)
			}
		}
		expect(ball(0, 0, 2, 3), edge, locus.Enter)
		expect(first, edge, locus.Exit)
		// The unit ball widens the extent to two and touches only the larger sphere.
		tangent, _ := insert(t, s, ball(0, 3, 1, 1))
		expect(second, tangent, locus.Enter)
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchPlane(t *testing.T) {
	for normal := range 3 {
		const height = 11
		at := func(x, y, z int32) (p [3]int32) {
			p[(normal+1)%3], p[(normal+2)%3], p[normal] = x, y, height+z
			return p
		}
		ball := func(x, y, z, r int32) locus.Shape {
			return makeShape(t, spec.Shape{Dim: 3, A: at(x, y, z), Radius: r})
		}
		s := newSpace(t, config(3))
		edge, _ := insert(t, s, ball(1, 2, 0, 0))
		box, _ := insert(t, s, makeShape(t, spec.Shape{Dim: 3, A: at(1, 2, 0), B: at(4, 4, 0), Box: true}))
		insert(t, s, ball(-3, -3, 0, 0))
		five, seven := ball(0, 0, 2, 3), ball(0, 0, 3, 4)
		w, err := s.Watch(five)
		if err != nil {
			t.Fatal(err)
		}
		if members := initial(t, w); len(members) != 2 || members[edge].Dimensions() != 3 || members[box].Dimensions() != 3 {
			t.Fatal("initial plane members", members)
		}
		// The two plane sections differ between lattice points. Neither 6 nor 7
		// is a sum of two squares, so every entity on the plane sees the same disk.
		var rows [1]locus.Change
		current, next := five, seven
		published := w.Version()
		for i := range 9 {
			v, err := w.Region(next)
			if err != nil || v != published+1 {
				t.Fatalf("axis %d paused move %d: version %d after %d, %v", normal, i, v, published, err)
			}
			published = v
			current, next = next, current
			if i == 0 {
				b, err := w.Read(rows[:], 1)
				if b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
					t.Fatalf("axis %d first visit: %+v, %v", normal, b, err)
				}
			}
		}
		// Eight moves remain unread. The new point sees the last published
		// sphere, which includes it even though the first sphere misses it.
		above, v := insert(t, s, ball(3, 0, 1, 0))
		got, b, err := changes(t, w)
		if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, []locus.Change{{ID: above, Version: v, Kind: locus.Enter}}) {
			t.Fatal("new point off the plane", got, b, err)
		}
		v, err = w.Region(five)
		if err != nil {
			t.Fatal(err)
		}
		got, b, err = changes(t, w)
		if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, []locus.Change{{ID: above, Version: v, Kind: locus.Exit}}) {
			t.Fatal("point left the sphere", got, b, err)
		}
		v, err = w.Region(ball(0, 0, 0, 2))
		if err != nil {
			t.Fatal(err)
		}
		got, b, err = changes(t, w)
		if err != iox.ErrWouldBlock || b.Through != v || !bothChanges(got,
			locus.Change{ID: edge, Version: v, Kind: locus.Exit}, locus.Change{ID: box, Version: v, Kind: locus.Exit}) {
			t.Fatal("point and box crossed", got, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchPlaneDistances(t *testing.T) {
	const x = 1 << 28
	s := newSpace(t, config(3))
	insert(t, s, point(t, 0, 3))
	edge, _ := insert(t, s, point(t, x, 3))
	insert(t, s, makeShape(t, spec.Shape{Dim: 3, A: [3]int32{locus.Limit, locus.Limit, 0}}))
	sphere := func(radius, height int32) locus.Shape {
		return makeShape(t, spec.Shape{Dim: 3, A: [3]int32{0, 0, height}, Radius: radius})
	}
	// The squared reaches are 11 and 12, 23 and 24, and 3*x²-3 and 3*x².
	quiet := [][2]locus.Shape{
		{sphere(6, 5), sphere(4, 2)},
		{sphere(12, 11), sphere(7, 5)},
		{sphere(locus.Limit, x-2), sphere(7<<26, 1<<26)},
	}
	w, err := s.Watch(quiet[0][0])
	if err != nil {
		t.Fatal(err)
	}
	initial(t, w)
	var row [1]locus.Change
	for _, pair := range quiet {
		a, b := pair[0], pair[1]
		v, err := w.Region(a)
		if err != nil {
			t.Fatal(err)
		}
		if _, batch, err := changes(t, w); batch.Through != v || err != iox.ErrWouldBlock {
			t.Fatal(batch, err)
		}
		for i := 1; i <= 8; i++ {
			move, err := w.Region(b)
			if err != nil || move != v+locus.Version(i) {
				t.Fatalf("paused move %d after version %d: %d, %v", i, v, move, err)
			}
			a, b = b, a
		}
		if batch, err := w.Read(row[:], 8); batch != (locus.Batch{Through: v + 8}) || err != iox.ErrWouldBlock {
			t.Fatal(batch, err)
		}
	}
	// The reaches x²-3 and x² have the same low 57 bits as the last pair.
	// This move includes the boundary point at x.
	if _, err := w.Region(sphere(345172913, 216994806)); err != nil {
		t.Fatal(err)
	}
	if _, _, err := changes(t, w); err != iox.ErrWouldBlock {
		t.Fatal(err)
	}
	v, err := w.Region(sphere(x, 0))
	if err != nil {
		t.Fatal(err)
	}
	got, batch, err := changes(t, w)
	if !slices.Equal(got, []locus.Change{{ID: edge, Kind: locus.Enter, Version: v}}) || batch.Through != v || err != iox.ErrWouldBlock {
		t.Fatal(got, batch, err)
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestWatchPlaneAtLimit(t *testing.T) {
	s := newSpace(t, config(3))
	edge, _ := insert(t, s, point(t, locus.Limit, 3))
	insert(t, s, makeShape(t, spec.Shape{Dim: 3, A: [3]int32{-locus.Limit, -locus.Limit, 0}}))
	origin, _ := insert(t, s, point(t, 0, 3))
	offset := makeShape(t, spec.Shape{Dim: 3, A: [3]int32{0, 0, 1}, Radius: locus.Limit})
	w, err := s.Watch(offset)
	if err != nil {
		t.Fatal(err)
	}
	if members := initial(t, w); len(members) != 1 {
		t.Fatal("offset sphere", members)
	}
	v, err := w.Region(region(t, locus.Limit, 3))
	if err != nil {
		t.Fatal(err)
	}
	got, b, err := changes(t, w)
	if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, []locus.Change{{ID: edge, Version: v, Kind: locus.Enter}}) {
		t.Fatal("tangency at the coordinate limit", got, b, err)
	}
	// At height two the small sphere touches the origin. One unit higher its
	// section is empty, so rounding a negative reach to zero would lose an exit.
	for i, id := range []locus.ID{edge, origin} {
		q := makeShape(t, spec.Shape{Dim: 3, A: [3]int32{0, 0, 2 + int32(i)}, Radius: 2})
		v, err = w.Region(q)
		if err != nil {
			t.Fatal(err)
		}
		got, b, err = changes(t, w)
		if err != iox.ErrWouldBlock || b.Through != v || !slices.Equal(got, []locus.Change{{ID: id, Version: v, Kind: locus.Exit}}) {
			t.Fatal("tangent and empty sections", got, b, err)
		}
	}
	if err := w.Cancel(); err != nil {
		t.Fatal(err)
	}
}

func TestWatchSegment(t *testing.T) {
	for _, dim := range []int{2, 3} {
		for axis := range dim {
			pos := func(x int32) (p [3]int32) { p[axis] = x; return }
			ball := func(x, offset, radius int32) locus.Shape {
				center := pos(x)
				center[(axis+1)%dim] = offset
				return makeShape(t, spec.Shape{Dim: dim, A: center, Radius: radius})
			}
			box := func(lo, hi int32) locus.Shape {
				return makeShape(t, spec.Shape{Dim: dim, A: pos(lo), B: pos(hi), Box: true})
			}
			c := config(dim)
			c.Entities = 5
			s := newSpace(t, c)
			insert(t, s, box(-4, 4))
			left, _ := insert(t, s, ball(-1, 0, 0))
			right, _ := insert(t, s, ball(1, 0, 0))
			w, err := s.Watch(ball(0, 1, 2))
			if err != nil {
				t.Fatal(err)
			}
			if got := initial(t, w); len(got) != 3 {
				t.Fatal("initial segment members", got)
			}
			// The first ball covers [-sqrt(3),sqrt(3)] on the segment.
			// Every legal entity there sees exactly the same integer span [-1,1].
			var out [1]locus.Change
			regions := []locus.Shape{ball(0, 0, 1), box(-1, 1), ball(0, -1, 2)}
			if dim == 3 {
				center := [3]int32{2, 2, 2}
				center[axis] = 0
				// Both fixed coordinates contribute: 3² - 2² - 2² = 1.
				regions = append(regions, makeShape(t, spec.Shape{Dim: dim, A: center, Radius: 3}))
			}
			for _, q := range regions {
				v, err := w.Region(q)
				if err != nil {
					t.Fatal(err)
				}
				b, err := w.Read(out[:], 1)
				if b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
					t.Fatalf("%dD axis %d equal spans: %+v %v", dim, axis, b, err)
				}
			}
			v, err := w.Region(ball(1, 1, 1))
			if err != nil {
				t.Fatal(err)
			}
			got, b, err := changes(t, w)
			if !slices.Equal(got, []locus.Change{{ID: left, Version: v, Kind: locus.Exit}}) || b.Through != v || err != iox.ErrWouldBlock {
				t.Fatal("first tangency", got, b, err)
			}
			v, err = w.Region(ball(-1, 1, 1))
			if err != nil {
				t.Fatal(err)
			}
			got, b, err = changes(t, w)
			enter := locus.Change{ID: left, Version: v, Kind: locus.Enter}
			exit := locus.Change{ID: right, Version: v, Kind: locus.Exit}
			if !bothChanges(got, enter, exit) || b.Through != v || err != iox.ErrWouldBlock {
				t.Fatal("different singleton spans", got, b, err)
			}
			if err := w.Cancel(); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestWatchThinRows(t *testing.T) {
	for _, dim := range []int{2, 3} {
		for axis := range dim {
			at := func(x, y, z int32) (p [3]int32) {
				p[axis], p[(axis+1)%dim] = x, y
				if dim == 3 {
					p[(axis+2)%dim] = z
				}
				return p
			}
			ball := func(x, y, z, r int32) locus.Shape {
				return makeShape(t, spec.Shape{Dim: dim, A: at(x, y, z), Radius: r})
			}
			s := newSpace(t, config(dim))
			box, _ := insert(t, s, makeShape(t, spec.Shape{Dim: dim, A: at(-4, 0, 0), B: at(4, 1, 1), Box: true}))
			origin, _ := insert(t, s, ball(0, 0, 0, 0))
			first, _ := insert(t, s, ball(0, 1, 1, 0))
			second, _ := insert(t, s, ball(1, 1, 1, 0))

			a, b := ball(0, -1, 0, 1), ball(0, 0, 0, 0)
			w, err := s.Watch(a)
			if err != nil {
				t.Fatal(err)
			}
			if got := initial(t, w); len(got) != 2 || got[origin] != b || got[box].Dimensions() != dim {
				t.Fatal("initial thin extent", got)
			}
			start := w.Version()
			for i := range 12 {
				v, err := w.Region(b)
				if err != nil || v != start+locus.Version(i)+1 {
					t.Fatalf("%dD axis %d paused move %d: %d, %v", dim, axis, i, v, err)
				}
				a, b = b, a
			}
			var row [1]locus.Change
			for i := 1; i <= 12; i++ {
				batch, err := w.Read(row[:], 1)
				want := iox.ErrMore
				if i == 12 {
					want = iox.ErrWouldBlock
				}
				if batch != (locus.Batch{Through: start + locus.Version(i)}) || err != want {
					t.Fatalf("%dD axis %d quiet read %d: %+v, %v", dim, axis, i, batch, err)
				}
			}
			left := origin
			for x, entered := range []locus.ID{first, second} {
				v, err := w.Region(ball(int32(x), 2, 1, 1))
				if err != nil {
					t.Fatal(err)
				}
				got, batch, err := changes(t, w)
				if batch.Through != v || err != iox.ErrWouldBlock || !bothChanges(got,
					locus.Change{ID: left, Version: v, Kind: locus.Exit},
					locus.Change{ID: entered, Version: v, Kind: locus.Enter}) {
					t.Fatalf("%dD axis %d upper row: %v, %+v, %v", dim, axis, got, batch, err)
				}
				left = entered
			}
			if err := w.Cancel(); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestWatchLatticeWitness(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		id, _ := insert(t, s, region(t, 1, dim))
		insert(t, s, point(t, 0, dim)) // Keep the width-two extent at a branch.
		old := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{2, 2}, Radius: 2})
		next := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{3, 3}, Radius: 3})
		for x := int32(-1); x <= 1; x++ {
			for y := int32(-1); y <= 1; y++ {
				for z := int32(-1); z <= 1; z++ {
					p := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{x, y, z}})
					if old.Intersects(p) != next.Intersects(p) {
						t.Fatal("integer witness", x, y, z)
					}
				}
			}
		}
		w, err := s.Watch(old)
		if err != nil {
			t.Fatal(err)
		}
		if got := initial(t, w); len(got) != 1 {
			t.Fatal(got)
		}
		v, err := w.Region(next)
		if err != nil {
			t.Fatal(err)
		}
		got, b, err := changes(t, w)
		if !slices.Equal(got, []locus.Change{{ID: id, Version: v, Kind: locus.Exit}}) || b.Through != v || err != iox.ErrWouldBlock {
			t.Fatal("positive-radius witness", got, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestWatchSegmentAtLimit(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		left, _ := insert(t, s, point(t, -locus.Limit, dim))
		right, _ := insert(t, s, point(t, locus.Limit, dim))
		w, err := s.Watch(region(t, locus.Limit-1, dim))
		if err != nil {
			t.Fatal(err)
		}
		initial(t, w)
		// The squared radius remaining on the line is Limit²-1.
		offset := makeShape(t, spec.Shape{Dim: dim, A: [3]int32{0, 1}, Radius: locus.Limit})
		v, err := w.Region(offset)
		if err != nil {
			t.Fatal(err)
		}
		var out [1]locus.Change
		if b, err := w.Read(out[:], 1); b != (locus.Batch{Through: v}) || err != iox.ErrWouldBlock {
			t.Fatal("just below a perfect square", b, err)
		}
		v, err = w.Region(region(t, locus.Limit, dim))
		if err != nil {
			t.Fatal(err)
		}
		got, b, err := changes(t, w)
		first := locus.Change{ID: left, Version: v, Kind: locus.Enter}
		last := locus.Change{ID: right, Version: v, Kind: locus.Enter}
		if !bothChanges(got, first, last) || b.Through != v || err != iox.ErrWouldBlock {
			t.Fatal("closed endpoints", got, b, err)
		}
		if err := w.Cancel(); err != nil {
			t.Fatal(err)
		}
	}
}
