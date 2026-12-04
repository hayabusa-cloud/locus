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

func TestWatchLatticeWitness(t *testing.T) {
	for _, dim := range []int{2, 3} {
		s := newSpace(t, config(dim))
		id, _ := insert(t, s, region(t, 1, dim))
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
