// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "errors"

// Limit is the maximum absolute coordinate and maximum radius, in space units.
const Limit int32 = 1<<29 - 1

// ErrShape indicates invalid coordinates, radius, endpoints, or dimension.
var ErrShape = errors.New("locus: invalid shape")

// Shape represents a point, disk, ball, rectangle or box, including its boundary.
// Coordinates and radii are integer multiples of the space's fixed unit.
// Shapes are immutable and can be shared. The zero value is invalid.
type Shape struct {
	a, b [3]int32
	r    int32
	dim  uint8
	kind uint8
}

const (
	ballKind uint8 = 1
	boxKind  uint8 = 2
)

// Point constructs a point in two dimensions.
func Point(x, y int32) (Shape, error) { return Circle(x, y, 0) }

// Point3 constructs a point in three dimensions.
func Point3(x, y, z int32) (Shape, error) { return Sphere(x, y, z, 0) }

// Circle constructs a closed disk with a nonnegative radius.
func Circle(x, y, radius int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x, y}, r: radius, dim: 2, kind: ballKind})
}

// Sphere constructs a closed ball with a nonnegative radius.
func Sphere(x, y, z, radius int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x, y, z}, r: radius, dim: 3, kind: ballKind})
}

// Rect constructs a closed rectangle with ordered endpoints on each axis.
func Rect(x0, y0, x1, y1 int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x0, y0}, b: [3]int32{x1, y1}, dim: 2, kind: boxKind})
}

// Box constructs a closed box with ordered endpoints on each axis.
func Box(x0, y0, z0, x1, y1, z1 int32) (Shape, error) {
	return checkedShape(Shape{a: [3]int32{x0, y0, z0}, b: [3]int32{x1, y1, z1}, dim: 3, kind: boxKind})
}

func checkedShape(s Shape) (Shape, error) {
	if s.r < 0 || s.r > Limit {
		return Shape{}, ErrShape
	}
	for i := range int(s.dim) {
		if s.a[i] < -Limit || s.a[i] > Limit || s.b[i] < -Limit || s.b[i] > Limit || (s.kind == boxKind && s.a[i] > s.b[i]) {
			return Shape{}, ErrShape
		}
	}
	return s, nil
}

// Dimensions returns two or three. It returns zero for a zero-value Shape.
func (s Shape) Dimensions() int { return int(s.dim) }

// Intersects reports whether the shapes share any point, including on their
// boundaries. It returns false for a zero shape or shapes of different dimensions.
func (s Shape) Intersects(t Shape) bool {
	if s.dim == 0 || s.dim != t.dim {
		return false
	}
	if s.kind == boxKind && t.kind == boxKind {
		for i := range int(s.dim) {
			if s.a[i] > t.b[i] || t.a[i] > s.b[i] {
				return false
			}
		}
		return true
	}
	if s.kind == boxKind {
		s, t = t, s
	}
	var distance int64
	for i := range int(s.dim) {
		p := int64(t.a[i])
		if t.kind == boxKind {
			p = min(max(int64(s.a[i]), p), int64(t.b[i]))
		}
		delta := int64(s.a[i]) - p
		distance += delta * delta
	}
	radius := int64(s.r)
	if t.kind == ballKind {
		radius += int64(t.r)
	}
	return distance <= radius*radius
}
