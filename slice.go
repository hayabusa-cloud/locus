// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "math/bits"

// In 2D the third coordinate is always zero. Endpoints lie within twice Limit.
func (b *bounds) axesWiderThan(width int32) uint8 {
	var axes uint8
	if b.hi[0] > b.lo[0]+width {
		axes |= 1
	}
	if b.hi[1] > b.lo[1]+width {
		axes |= 2
	}
	if b.hi[2] > b.lo[2]+width {
		axes |= 4
	}
	return axes
}

// With at most one wide axis, every enclosed entity is a point or a box.
// Its contact with either region has an integer witness on one of these lines.
func (b *bounds) sameRows(before, after *Shape, wide uint8) bool {
	if wide&(wide-1) != 0 {
		return false
	}
	axis := bits.TrailingZeros8(max(wide, 1))
	j, k := (axis+1)%3, (axis+2)%3
	row := *b
	for y := b.lo[j]; y <= b.hi[j]; y++ {
		row.lo[j] = y
		for z := b.lo[k]; z <= b.hi[k]; z++ {
			row.lo[k] = z
			if before.slice(&row, axis) != after.slice(&row, axis) {
				return false
			}
		}
	}
	return true
}

// span represents the integral positions [lo, end) along a segment.
type span struct{ lo, end int32 }

func (s *Shape) slice(b *bounds, axis int) span {
	lo, hi := s.a[axis], s.b[axis]
	if s.r == 0 {
		for i := range int(s.dim) {
			if i != axis && (b.lo[i] < s.a[i] || s.b[i] < b.lo[i]) {
				return span{}
			}
		}
	} else {
		var off int64
		for i := range int(s.dim) {
			if i != axis {
				delta := int64(b.lo[i]) - int64(s.a[i])
				off += delta * delta
			}
		}
		h := s.r
		if off != 0 {
			remaining := int64(s.r)*int64(s.r) - off
			if remaining < 0 {
				return span{}
			}
			h = int32(floorRoot(uint64(remaining)))
		}
		lo, hi = s.a[axis]-h, s.a[axis]+h
	}
	lo, hi = max(lo, b.lo[axis]), min(hi, b.hi[axis])
	if lo > hi {
		return span{}
	}
	return span{lo, hi + 1}
}

// floorRoot starts integer Newton iteration above the root. n is at most Limit squared.
func floorRoot(n uint64) uint64 {
	if n <= 1 {
		return n
	}
	root := uint64(1) << ((bits.Len64(n)-1)/2 + 1)
	for {
		next := (root + n/root) / 2
		if next >= root {
			return root
		}
		root = next
	}
}

// The chosen axis spans at most one unit. Each enclosed point or box that
// intersects a sphere has an integer witness on one of these planes.
func (b *bounds) sameDisks(before, after *Shape, axis int) bool {
	center := before.a
	center[axis] = after.a[axis]
	lo, hi := b.lo[axis], b.hi[axis]
	return center == after.a && before.diskLevel(axis, lo) == after.diskLevel(axis, lo) &&
		(lo == hi || before.diskLevel(axis, hi) == after.diskLevel(axis, hi))
}

func (s *Shape) diskLevel(axis int, height int32) int64 {
	r := int64(s.r)
	h := int64(s.a[axis]) - int64(height)
	n := r*r - h*h
	if n < 0 {
		return -1
	}
	// A nonzero sum of two squares has odd part 1 modulo 4. If n fails
	// that test, the preceding allowed level is 1 modulo 4 or 2 modulo 8.
	odd := uint64(n) >> bits.TrailingZeros64(uint64(n))
	if odd&2 == 0 {
		return n
	}
	return max(n-((n-1)&3), n-((n-2)&7))
}
