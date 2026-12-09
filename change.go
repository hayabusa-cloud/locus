// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"math/bits"

	"code.hybscloud.com/iox"
)

// Kind reports whether an entity entered or left a subscription's region.
type Kind uint8

const (
	Enter Kind = iota + 1
	Exit
)

// Change identifies the entity that entered or left a region and the version when it happened.
type Change struct {
	ID      ID
	Version Version
	Kind    Kind
}

// Batch describes the changes returned by [Subscription.Read]. Count is the number
// of changes copied. After [Subscription.Initial] finishes, Through is the last
// version the subscription has finished checking. On the final read, Closed is
// the closing version and Through is the preceding version.
type Batch struct {
	Count   int
	Through Version
	Closed  Version
}

// Read copies changes into dst in version order. Finish [Subscription.Initial] first
// and supply a positive visit budget and a nonempty buffer.
// Process dst[:batch.Count] before handling the error. Read returns iox.ErrWouldBlock
// when it catches up to the version it saw at the start of the call, or iox.ErrMore
// if any visits remain after the budget or buffer runs out. When Read reaches
// the closing version, it sets batch.Closed, releases the slot, and returns nil,
// even if the last visit used the budget or the last row filled dst.
func (sub Subscription) Read(dst []Change, budget int) (Batch, error) {
	if !sub.valid() {
		return Batch{}, ErrStale
	}
	s, w := sub.space, &sub.space.watches[sub.slot]
	if w.initial.node != 0 {
		return Batch{Through: sub.Version()}, ErrInitial
	}
	first := w.next.Load()
	out := Batch{Through: Version(first - 1)}
	if budget <= 0 || len(dst) == 0 {
		return out, ErrBudget
	}
	head := s.head.Load()
	limit := version(head)
	cut := sub.cut()
	if cut == 0 && head&sealed != 0 {
		cut = limit
	}
	var older history
	single := budget == 1
	if !single && first < limit && first != cut {
		older = s.history(sub.slot)
	}
	for {
		v := uint64(out.Through) + 1
		if v > limit {
			return out, iox.ErrWouldBlock
		}
		if v == cut {
			out.Closed = Version(v)
			sub.release()
			return out, nil
		}
		if budget == 0 || out.Count == len(dst) {
			return out, iox.ErrMore
		}
		var f *frame
		next := v + 1
		if single && v < limit {
			f = s.olderFrame(v, sub.slot)
		} else {
			f, next = s.lookup(&older, v, head, sub.slot)
		}
		if f == nil {
			// Each version before next costs one visit and produces no row.
			next = min(next, v+uint64(budget))
			if cut != 0 {
				next = min(next, cut)
			}
			budget -= int(next - v)
			out.Through = Version(next - 1)
			w.next.Store(next)
			continue
		}
		d := f.change
		if d.kind == regionOp && d.slot == sub.slot {
			count, visits := s.regionChanges(f, &w.changes, Version(v), dst[out.Count:], budget)
			out.Count += count
			budget -= visits
			if w.changes.node != 0 {
				return out, iox.ErrMore
			}
		} else {
			budget--
			if d.kind == entityOp {
				e := f.entities[d.slot]
				kind := Exit
				if f.crossings[sub.slot/64].inside&(uint64(1)<<(sub.slot%64)) != 0 {
					kind = Enter
				}
				dst[out.Count] = Change{ID: s.entity(d.slot, e).ID, Version: Version(v), Kind: kind}
				out.Count++
			}
		}
		out.Through = Version(v)
		w.next.Store(v + 1)
	}
}

// A missing historical frame decodes as one empty visit. The root determines
// whether this move has that exact result or needs to be read by its owner.
func (s *Space) regionRecipient(f *frame, slot int, before, after *Shape) (uint64, Kind) {
	switch f.count {
	case 0:
		return noRecipient, 0
	case 1:
		if k := f.entities[f.order[0]].shape.crossing(before, after); k != 0 {
			return watchRecipient(slot), k
		}
	default:
		root := newWalk(s.leaves, f.count).node
		if f.tree[root].regionChanged(before, after) {
			return watchRecipient(slot), 0
		}
	}
	return noRecipient, 0
}

func (b *bounds) regionChanged(before, after *Shape) bool {
	if before.r == 0 && after.r == 0 {
		return b.clip(before) != b.clip(after)
	}
	axes := b.axesWiderThan(0)
	switch axes {
	case 0, 1, 2, 4: // A point or a segment. A point uses the x axis.
		axis := bits.TrailingZeros8(max(axes, 1))
		return before.slice(b, axis) != after.slice(b, axis)
	}
	old := before.coverage(b)
	if old != partial {
		return old != after.coverage(b)
	}
	wide := b.axesWiderThan(1)
	if before.dim == 3 && wide != 7 && before.r > 0 && after.r > 0 {
		// Prefer a fixed coordinate. A unit-thick slab has two heights to check.
		if axes == 7 {
			axes = wide
		}
		if b.sameDisks(before, after, bits.TrailingZeros8(^axes)) {
			return false
		}
	}
	return !b.sameRows(before, after, wide)
}

func (shape *Shape) crossing(before, after *Shape) Kind {
	was, now := shape.Intersects(*before), shape.Intersects(*after)
	if was == now {
		return 0
	}
	if was {
		return Exit
	}
	return Enter
}

func (s *Space) regionChanges(f *frame, cursor *walk, v Version, dst []Change, budget int) (count, visits int) {
	before, after := &f.change.before, &f.watches[f.change.slot].region
	if cursor.node == 0 {
		// The writer already checked the root. Charge its visit and return
		// the saved crossing or continue with the first child.
		if f.change.first != 0 {
			slot := int(f.order[0])
			dst[0] = Change{ID: s.entity(slot, f.entities[slot]).ID, Version: v, Kind: f.change.first}
			return 1, 1
		}
		*cursor = newWalk(s.leaves, f.count)
		cursor.node *= 2
		visits = 1
	}
	for cursor.node != 0 && visits < budget && count < len(dst) {
		visits++
		b := &f.tree[cursor.node]
		viable := b.valid
		if viable && int(cursor.node) < s.leaves {
			viable = b.regionChanged(before, after)
		}
		leaf := cursor.visit(s.leaves, viable)
		if leaf < 0 {
			continue
		}
		slot := int(f.order[leaf])
		e := &f.entities[slot]
		if kind := e.shape.crossing(before, after); kind != 0 {
			dst[count] = Change{ID: s.entity(slot, *e).ID, Version: v, Kind: kind}
			count++
		}
	}
	return count, visits
}
