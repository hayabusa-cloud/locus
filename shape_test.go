// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus_test

import (
	"math/rand/v2"
	"testing"

	"code.hybscloud.com/locus"
	"code.hybscloud.com/locus/internal/spec"
)

func makeShape(t testing.TB, s spec.Shape) locus.Shape {
	t.Helper()
	var shape locus.Shape
	var err error
	if s.Dim == 2 {
		if s.Box {
			shape, err = locus.Rect(s.A[0], s.A[1], s.B[0], s.B[1])
		} else {
			shape, err = locus.Circle(s.A[0], s.A[1], s.Radius)
		}
	} else if s.Box {
		shape, err = locus.Box(s.A[0], s.A[1], s.A[2], s.B[0], s.B[1], s.B[2])
	} else {
		shape, err = locus.Sphere(s.A[0], s.A[1], s.A[2], s.Radius)
	}
	if err != nil {
		t.Fatal(err)
	}
	return shape
}

func randomShape(r *rand.Rand, dim int, large bool) spec.Shape {
	s := spec.Shape{Dim: dim, Box: r.IntN(2) == 0}
	bound := int32(30)
	if large {
		bound = locus.Limit
	}
	for i := range dim {
		s.A[i] = int32(r.Int64N(int64(bound)*2+1)) - bound
		s.B[i] = int32(r.Int64N(int64(bound)*2+1)) - bound
		if s.A[i] > s.B[i] {
			s.A[i], s.B[i] = s.B[i], s.A[i]
		}
	}
	s.Radius = int32(r.Int64N(int64(bound) + 1))
	return s
}

func TestGeometryOracle(t *testing.T) {
	r := rand.New(rand.NewPCG(47, 91))
	for _, dim := range []int{2, 3} {
		for i := range 20000 {
			a, b := randomShape(r, dim, i&1 != 0), randomShape(r, dim, i&1 != 0)
			x, y := makeShape(t, a), makeShape(t, b)
			want := spec.Intersects(a, b)
			if x.Intersects(y) != want || y.Intersects(x) != want {
				t.Fatalf("dim=%d a=%+v b=%+v want=%v", dim, a, b, want)
			}
		}
	}
}

func TestShapeBounds(t *testing.T) {
	check := func(shape locus.Shape, wantLo, wantHi [3]int32) {
		t.Helper()
		if lo, hi := shape.Bounds(); lo != wantLo || hi != wantHi {
			t.Errorf("Bounds() = (%v, %v), want (%v, %v)", lo, hi, wantLo, wantHi)
		}
	}

	check(locus.Shape{}, [3]int32{}, [3]int32{})
	point, _ := locus.Point(-4, 7)
	check(point, [3]int32{-4, 7}, [3]int32{-4, 7})
	point3, _ := locus.Point3(2, -5, 8)
	check(point3, [3]int32{2, -5, 8}, [3]int32{2, -5, 8})
	rect, _ := locus.Rect(-9, 3, 4, 11)
	check(rect, [3]int32{-9, 3}, [3]int32{4, 11})
	box, _ := locus.Box(-5, 4, -2, 1, 4, 7)
	check(box, [3]int32{-5, 4, -2}, [3]int32{1, 4, 7})

	disk, _ := locus.Circle(10, 20, 3)
	check(disk, [3]int32{7, 17}, [3]int32{13, 23})
	const limit = locus.Limit
	edge, _ := locus.Circle(limit, -limit, limit)
	check(edge, [3]int32{0, -2 * limit}, [3]int32{2 * limit, 0})
	ball, _ := locus.Sphere(-limit, 7, limit, limit)
	check(ball, [3]int32{-2 * limit, 7 - limit, 0}, [3]int32{0, 7 + limit, 2 * limit})
}

func TestShapeEquality(t *testing.T) {
	for _, dim := range []int{2, 3} {
		var points [][3]int32
		for x := int32(-1); x <= 1; x++ {
			for y := int32(-1); y <= 1; y++ {
				for z := int32(-1); z <= 1; z++ {
					if dim == 3 || z == 0 {
						points = append(points, [3]int32{x, y, z})
					}
				}
			}
		}
		byHits := make(map[uint32]locus.Shape)
		check := func(input spec.Shape) {
			t.Helper()
			shape := makeShape(t, input)
			var hits uint32
			for i, p := range points {
				probe := spec.Shape{Dim: dim, A: p}
				want := spec.Intersects(input, probe)
				if shape.Intersects(makeShape(t, probe)) != want {
					t.Fatalf("wrong contact for %v at %v", input, p)
				}
				if want {
					hits |= 1 << i
				}
			}
			if old, ok := byHits[hits]; ok && old != shape {
				t.Fatalf("%v has the same point hits as %v but a different Shape", input, old)
			}
			byHits[hits] = shape
		}
		boxes := 0
		for _, a := range points {
			check(spec.Shape{Dim: dim, A: a})
			check(spec.Shape{Dim: dim, A: a, Radius: 1})
			for _, b := range points {
				if a[0] <= b[0] && a[1] <= b[1] && a[2] <= b[2] {
					check(spec.Shape{Dim: dim, Box: true, A: a, B: b})
					boxes++
				}
			}
		}
		if want := boxes + len(points); len(byHits) != want {
			t.Fatalf("%dD distinct shapes: got %d, want %d", dim, len(byHits), want)
		}
	}
}

func TestMortonBitOrder(t *testing.T) {
	for _, dim := range []int{2, 3} {
		var want [62]locus.ID // Two equal keys and one entity for each of the 60 key bits.
		c := config(dim)
		c.Entities = len(want)
		s := newSpace(t, c)
		origin := spec.Shape{Dim: dim, A: [3]int32{-locus.Limit, -locus.Limit, -locus.Limit}}
		skip := 0
		if dim == 3 {
			skip = 10
		}
		// Insert in reverse key order so slot order cannot hide a misplaced bit.
		for bit := 59; bit >= 0; bit-- {
			p := origin
			p.A[bit%dim] += 1 << (bit/dim + skip)
			want[bit+2], _ = insert(t, s, makeShape(t, p))
		}
		tie := origin
		if dim == 3 {
			// Opposite corners of the first cell still have the same key.
			for axis := range dim {
				tie.A[axis] += 1023
			}
		} else {
			tie.Radius = 1
		}
		want[0], _ = insert(t, s, makeShape(t, tie))
		want[1], _ = insert(t, s, makeShape(t, origin))

		view, err := s.Snapshot()
		if err != nil {
			t.Fatal(err)
		}
		domain := spec.Shape{Box: true, Dim: dim, A: origin.A, B: [3]int32{locus.Limit, locus.Limit, locus.Limit}}
		cur, err := view.Query(makeShape(t, domain))
		if err != nil {
			t.Fatal(err)
		}
		var rows [len(want) + 1]locus.Entity
		n, err := cur.Next(rows[:], 256)
		view.Release()
		if err != nil || n != len(want) {
			t.Fatalf("%dD query returned %d entities and %v", dim, n, err)
		}
		for i, id := range want {
			if rows[i].ID != id {
				t.Fatalf("%dD rank %d: got %v, want %v", dim, i, rows[i].ID, id)
			}
		}
	}
}

func TestGeometryBoundaries(t *testing.T) {
	for _, dim := range []int{2, 3} {
		ball := spec.Shape{Dim: dim, Radius: 5}
		point := spec.Shape{Dim: dim, A: [3]int32{3, 4}}
		box := spec.Shape{Dim: dim, Box: true, A: [3]int32{3, 4}, B: [3]int32{8, 9, 2}}
		if !makeShape(t, ball).Intersects(makeShape(t, point)) || !makeShape(t, ball).Intersects(makeShape(t, box)) {
			t.Fatal("closed tangency missed")
		}
		point.A[0]++
		if makeShape(t, ball).Intersects(makeShape(t, point)) {
			t.Fatal("point outside ball admitted")
		}
		left := spec.Shape{Dim: dim, A: [3]int32{-locus.Limit, -locus.Limit, -locus.Limit}, Radius: locus.Limit}
		right := spec.Shape{Dim: dim, A: [3]int32{locus.Limit, locus.Limit, locus.Limit}, Radius: locus.Limit}
		if makeShape(t, left).Intersects(makeShape(t, right)) {
			t.Fatal("extreme distance overflow")
		}
	}
	for _, err := range []error{
		func() error { _, err := locus.Point(locus.Limit+1, 0); return err }(),
		func() error { _, err := locus.Point3(0, 0, -locus.Limit-1); return err }(),
		func() error { _, err := locus.Circle(0, 0, -1); return err }(),
		func() error { _, err := locus.Sphere(0, 0, 0, locus.Limit+1); return err }(),
		func() error { _, err := locus.Rect(1, 0, 0, 0); return err }(),
		func() error { _, err := locus.Box(0, 0, 1, 0, 0, 0); return err }(),
	} {
		if err != locus.ErrShape {
			t.Fatalf("invalid shape: %v", err)
		}
	}
}

func TestGeometryDimensions(t *testing.T) {
	var zero locus.Shape
	p, _ := locus.Point(0, 0)
	p3, _ := locus.Point3(0, 0, 0)
	if zero.Dimensions() != 0 || p.Dimensions() != 2 || p3.Dimensions() != 3 {
		t.Fatalf("dimensions of the zero shape and origin points: %d, %d, %d", zero.Dimensions(), p.Dimensions(), p3.Dimensions())
	}
	if zero.Intersects(zero) || zero.Intersects(p) || p.Intersects(zero) || p.Intersects(p3) {
		t.Fatal("shapes with invalid or different dimensions intersect")
	}
	for _, dim := range []int{0, 1, 4} {
		s := spec.Shape{Dim: dim}
		if spec.Intersects(s, s) {
			t.Errorf("reference reports an intersection in %d dimensions", dim)
		}
	}
}

func TestGeometryAtLimit(t *testing.T) {
	for _, dim := range []int{2, 3} {
		// Clipping the bounds of these balls to the coordinate domain gives
		// the same box. A legal point on the larger ball distinguishes them.
		corner := [3]int32{locus.Limit, locus.Limit, locus.Limit}
		inset := [3]int32{locus.Limit - 1, locus.Limit - 1, locus.Limit - 1}
		tip := corner
		tip[0] = 0
		p := makeShape(t, spec.Shape{Dim: dim, A: tip})
		outer := makeShape(t, spec.Shape{Dim: dim, A: corner, Radius: locus.Limit})
		inner := makeShape(t, spec.Shape{Dim: dim, A: inset, Radius: locus.Limit - 1})
		if outer == inner || !outer.Intersects(p) || inner.Intersects(p) {
			t.Fatalf("%dD boundary point failed to distinguish the two balls", dim)
		}
		a := spec.Shape{Dim: dim, A: [3]int32{-locus.Limit}, Radius: locus.Limit}
		b := a
		b.A[0] = locus.Limit
		left := makeShape(t, a)
		for _, offset := range []int32{0, 1} {
			// The shapes touch at offset zero. A unit step adds one to the squared distance.
			b.A[dim-1] = offset
			right := makeShape(t, b)
			want := offset == 0
			forward, reverse := left.Intersects(right), right.Intersects(left)
			ref := spec.Intersects(a, b)
			if forward != want || reverse != want || ref != want {
				t.Errorf("%dD offset %d: forward %v, reverse %v, reference %v, want %v", dim, offset, forward, reverse, ref, want)
			}
		}
	}
}
