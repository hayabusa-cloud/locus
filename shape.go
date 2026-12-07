// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "errors"

// Limit is the maximum absolute coordinate or radius accepted by the shape constructors.
const Limit int32 = 1<<29 - 1

// ErrShape indicates invalid coordinates, radius, endpoints, or dimension.
var ErrShape = errors.New("locus: invalid shape")

// Shape represents a point, disk, ball, rectangle or box, including its boundary.
// Coordinates and radii are integer multiples of the space's fixed unit.
// Shapes are immutable and comparable. Equal regions in the same dimension
// have equal Shape values. The zero value is invalid.
type Shape struct {
	a, b [3]int32 // Box endpoints. For a ball, both hold its center.
	r    int32
	dim  uint8
	box  bool // Distinct endpoints select the box intersection test.
}

// Point constructs a point in two dimensions.
func Point(x, y int32) (Shape, error) { return Circle(x, y, 0) }

// Point3 constructs a point in three dimensions.
func Point3(x, y, z int32) (Shape, error) { return Sphere(x, y, z, 0) }

// Circle constructs a closed disk with a nonnegative radius.
func Circle(x, y, radius int32) (Shape, error) {
	center := [3]int32{x, y}
	return checkedShape(Shape{a: center, b: center, r: radius, dim: 2})
}

// Sphere constructs a closed ball with a nonnegative radius.
func Sphere(x, y, z, radius int32) (Shape, error) {
	center := [3]int32{x, y, z}
	return checkedShape(Shape{a: center, b: center, r: radius, dim: 3})
}

// Rect constructs a closed rectangle with ordered endpoints on each axis.
func Rect(x0, y0, x1, y1 int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x0, y0}, b: [3]int32{x1, y1}, dim: 2})
}

// Box constructs a closed box with ordered endpoints on each axis.
func Box(x0, y0, z0, x1, y1, z1 int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x0, y0, z0}, b: [3]int32{x1, y1, z1}, dim: 3})
}

func checkedShape(s Shape) (Shape, error) {
	if s.r < 0 || s.r > Limit {
		return Shape{}, ErrShape
	}
	for i := range int(s.dim) {
		if s.a[i] < -Limit || s.a[i] > s.b[i] || s.b[i] > Limit {
			return Shape{}, ErrShape
		}
	}
	s.box = s.a != s.b
	return s, nil
}

// Dimensions returns two or three. It returns zero for a zero-value Shape.
func (s Shape) Dimensions() int { return int(s.dim) }

// Bounds returns the inclusive minimum and maximum coordinates of s in x, y, z order.
// Both z coordinates are zero in 2D. A disk or ball can extend past [Limit] in
// either direction. The zero-value Shape returns two zero arrays.
func (s Shape) Bounds() (lo, hi [3]int32) {
	if s.r == 0 {
		return s.a, s.b
	}
	for axis := range int(s.dim) {
		lo[axis] = s.a[axis] - s.r
		hi[axis] = s.a[axis] + s.r
	}
	return lo, hi
}

// Intersects reports whether the shapes share any point, including on their
// boundaries. It returns false for a zero shape or shapes of different dimensions.
func (s Shape) Intersects(t Shape) bool {
	if s.dim == 0 || s.dim != t.dim {
		return false
	}
	if t.box {
		return s.intersectsBox(&t.a, &t.b)
	}
	if s.box {
		return t.intersectsBox(&s.a, &s.b)
	}
	var distance int64
	for i, center := range s.a[:s.dim] {
		delta := int64(center) - int64(t.a[i])
		distance += delta * delta
	}
	radius := int64(s.r) + int64(t.r)
	return distance <= radius*radius
}

// intersectsBox accepts ordered endpoints, including the full extent of a tree node.
func (s *Shape) intersectsBox(lo, hi *[3]int32) bool {
	if s.r == 0 {
		for i, lower := range s.a[:s.dim] {
			if lower > hi[i] || lo[i] > s.b[i] {
				return false
			}
		}
		return true
	}
	var distance int64
	for i, center := range s.a[:s.dim] {
		nearest := min(max(center, lo[i]), hi[i])
		delta := int64(center) - int64(nearest)
		distance += delta * delta
	}
	radius := int64(s.r)
	return distance <= radius*radius
}
