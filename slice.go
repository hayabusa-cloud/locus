// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "math/bits"

// varyingAxes sets one bit for each coordinate that varies across the extent.
// In a 2D space the third coordinate is always zero.
func (b *bounds) varyingAxes() uint8 {
	var axes uint8
	if b.lo[0] != b.hi[0] {
		axes |= 1
	}
	if b.lo[1] != b.hi[1] {
		axes |= 2
	}
	if b.lo[2] != b.hi[2] {
		axes |= 4
	}
	return axes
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

// Equal projected centers and levels give every enclosed point or box the same membership.
func (b *bounds) sameDisk(before, after *Shape, axis int) bool {
	center := before.a
	center[axis] = after.a[axis]
	height := b.lo[axis]
	return center == after.a && before.diskLevel(axis, height) == after.diskLevel(axis, height)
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
