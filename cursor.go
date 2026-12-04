// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"math/bits"

	"code.hybscloud.com/iox"
)

// Cursor returns query results from its Snapshot. Each cursor has one consumer.
type Cursor struct {
	view      Snapshot
	traversal traversal
}

// Query finds entities intersecting region in this snapshot. Keep the snapshot
// until the last call to Next finishes.
func (v Snapshot) Query(region Shape) (Cursor, error) {
	if !v.valid() {
		return Cursor{}, ErrStale
	}
	if region.Dimensions() != v.space.config.Dimensions {
		return Cursor{}, ErrShape
	}
	s := v.space
	f := &s.frames[frameIndex(v.token)]
	return Cursor{view: v, traversal: traversal{walk: newWalk(s.leaves, f.count), region: region}}, nil
}

// Next copies matches into dst, visiting at most budget tree nodes.
// It can return iox.ErrMore with no rows. A nil error marks the end of the query.
func (c *Cursor) Next(dst []Entity, budget int) (int, error) {
	if !c.view.valid() {
		return 0, ErrStale
	}
	if c.traversal.node == 0 {
		return 0, nil
	}
	s := c.view.space
	return c.traversal.read(s, &s.frames[frameIndex(c.view.token)], dst, budget)
}

type traversal struct {
	walk
	region Shape
}

// read resumes an unfinished walk on the frame retained by the caller.
func (t *traversal) read(s *Space, f *frame, dst []Entity, budget int) (int, error) {
	if budget <= 0 || len(dst) == 0 {
		return 0, ErrBudget
	}
	n := 0
	for budget > 0 && n < len(dst) && t.node != 0 {
		budget--
		b := &f.tree[t.node]
		viable := b.valid
		if viable && int(t.node) < s.leaves {
			viable = t.region.intersectsBox(&b.lo, &b.hi)
		}
		leaf := t.visit(s.leaves, viable)
		if leaf < 0 {
			continue
		}
		slot := int(f.order[leaf])
		r := &f.entities[slot]
		if r.shape.Intersects(t.region) {
			dst[n] = s.entity(slot, *r)
			n++
		}
	}
	if t.node == 0 {
		return n, nil
	}
	return n, iox.ErrMore
}

// A walk covers the smallest complete subtree containing the live ranks.
// Both indices fit in 32 bits at the maximum capacity of 2²⁰ leaves.
type walk struct {
	node uint32
	stop uint32
}

func newWalk(leaves, count int) walk {
	height := bits.Len(uint(max(0, count-1)))
	root := uint32(leaves >> height)
	return walk{node: root, stop: root + 1}
}

// visit advances past one node and returns a viable leaf's permutation index.
func (w *walk) visit(leaves int, viable bool) int {
	at := int(w.node)
	if viable && at < leaves {
		w.node *= 2
		return -1
	}
	// Inside the subtree, every successor is a right child at or above
	// index 2*root+1. Leaving it reaches root+1, or 1 at the global root.
	next := uint(at + 1)
	next >>= bits.TrailingZeros(next)
	if next <= uint(w.stop) {
		next = 0
	}
	w.node = uint32(next)
	if viable {
		return at - leaves
	}
	return -1
}
