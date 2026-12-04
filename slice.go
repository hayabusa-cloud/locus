// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "math/bits"

// segmentAxis returns an axis along which all points of b lie, or -1 for a wider extent.
func (b *bounds) segmentAxis(dim int) int {
	axis := -1
	for i := range dim {
		if b.lo[i] != b.hi[i] {
			if axis >= 0 {
				return -1
			}
			axis = i
		}
	}
	return max(axis, 0)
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
