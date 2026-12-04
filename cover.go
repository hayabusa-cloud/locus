// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

type bounds struct {
	lo, hi [3]int32
	valid  bool
}

func (s Shape) bounds() bounds {
	b := bounds{lo: s.a, hi: s.b, valid: true}
	if s.r > 0 {
		for i := range int(s.dim) {
			b.lo[i] = s.a[i] - s.r
			b.hi[i] = s.a[i] + s.r
		}
	}
	return b
}

func union(a, b bounds) bounds {
	if !a.valid {
		return b
	}
	if !b.valid {
		return a
	}
	for i := range 3 {
		a.lo[i] = min(a.lo[i], b.lo[i])
		a.hi[i] = max(a.hi[i], b.hi[i])
	}
	return a
}

type coverage uint8

const (
	outside coverage = iota
	inside
	partial
)

// coverage classifies a nonempty extent against the closed region.
func (s *Shape) coverage(b *bounds) coverage {
	if s.r == 0 {
		result := inside
		for i := range int(s.dim) {
			if b.lo[i] > s.b[i] || b.hi[i] < s.a[i] {
				return outside
			}
			if b.lo[i] < s.a[i] || b.hi[i] > s.b[i] {
				result = partial
			}
		}
		return result
	}
	var nearest, farthest int64
	for i := range int(s.dim) {
		center := int64(s.a[i])
		left, right := center-int64(b.lo[i]), int64(b.hi[i])-center
		near, far := max(0, -left, -right), max(left, right)
		nearest += near * near
		farthest += far * far
	}
	radius := int64(s.r)
	if nearest > radius*radius {
		return outside
	}
	if farthest <= radius*radius {
		return inside
	}
	return partial
}

// clip intersects a valid extent with a box. Every empty result is the zero value.
func (b bounds) clip(q *Shape) bounds {
	for axis := range int(q.dim) {
		b.lo[axis] = max(b.lo[axis], q.a[axis])
		b.hi[axis] = min(b.hi[axis], q.b[axis])
		if b.lo[axis] > b.hi[axis] {
			return bounds{}
		}
	}
	return b
}
