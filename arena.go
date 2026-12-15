// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"math/bits"
	"sync/atomic"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/spin"
)

type record struct {
	shape      Shape
	generation uint64
	key        uint64
}

// Removal clears the shape and preserves the generation for a pending Exit.
func (r *record) live() bool { return r.shape.dim != 0 }

type registration struct {
	region Shape
	lease  uint64
}

type crossingWord struct {
	changed atomic.Uint64 // Reclaimers and readers may sample this during address reuse.
	open    uint64        // Slots accepting contacts at this frame's version.
	inside  uint64        // Membership after the edit, read from a protected frame.
}

type frame struct {
	state     atomic.Uint64
	entities  []record
	order     []uint32
	count     int
	tree      []bounds
	watches   []registration
	crossings []crossingWord
	change    delta
}

type lane struct {
	busy   atomic.Bool
	hazard atomic.Uint64
}

type viewSlot struct {
	lease  atomic.Uint64
	hazard atomic.Uint64
}

type watchSlot struct {
	lease   atomic.Uint64
	next    atomic.Uint64 // First version the subscription still needs to read.
	initial traversal
	changes walk
	closed  atomic.Uint64 // Latest confirmed individual close across all leases of this slot.
}

const (
	frameCount        = 4
	sealed     uint64 = 1 << 63
	marker     uint64 = 1 << 15 // A closing version reuses the preceding spatial frame.
	versionMax uint64 = 1<<47 - 1
	leaseMax   uint64 = 1<<64 - 4

	// A free frame has tag zero. A private frame holds just its recipient.
	// Publication adds the 47-bit version above the recipient.
	recipientBits    = 17
	recipientMask    = 1<<recipientBits - 1
	entityRecipients = 1
	noRecipient      = recipientMask // Above every subscription slot code.
)

func watchRecipient(slot int) uint64 { return uint64(slot) + 2 }

func version(token uint64) uint64 { return (token &^ sealed) >> 16 }
func frameIndex(token uint64) int { return int(token & 3) }

func closeToken(base uint64) uint64 {
	return (version(base)+1)<<16 | marker | uint64(frameIndex(base))
}

func (s *Space) claimLane() (int, error) {
	for i := range s.lanes {
		if s.lanes[i].busy.CompareAndSwap(false, true) {
			return i, nil
		}
	}
	return 0, iox.ErrWouldBlock
}

func (s *Space) releaseLane(i int) {
	s.lanes[i].hazard.Store(0)
	s.lanes[i].busy.Store(false)
}

func claimLease(word *atomic.Uint64) (uint64, bool) {
	old := word.Load()
	if old&3 != 0 || old >= leaseMax {
		return 0, false
	}
	return old + 1, word.CompareAndSwap(old, old+1)
}

func releaseLease(word *atomic.Uint64, lease uint64) {
	word.Store(lease + 3)
}

func (s *Space) protect(hazard *atomic.Uint64) uint64 {
	var wait spin.Wait
	for {
		token := s.head.Load()
		hazard.Store(token)
		if s.head.Load() == token {
			if token&marker == 0 {
				state := &s.frames[frameIndex(token)].state
				if tag := state.Load(); tag>>recipientBits == 0 {
					state.CompareAndSwap(tag, version(token)<<recipientBits|tag)
				}
			} else if token&sealed == 0 {
				if ticket := s.closing.Load(); ticket>>16 == version(token) {
					s.recordClose(ticket)
				}
			}
			return token
		}
		wait.Once()
	}
}

// claim reads only atomic metadata until it owns the frame. The caller keeps
// its starting frame protected before and throughout the scan.
func (s *Space) claim(base, recipient uint64) int {
	f := &s.frames[frameIndex(base)]
	for i := range s.frames {
		state := s.frames[i].state.Load()
		v := state >> recipientBits
		if i == frameIndex(base) || (state != 0 && v == 0) || v >= version(base) {
			continue
		}
		if state != 0 && (s.retained(f, &s.frames[i], v, state&recipientMask) || s.protected(i, v)) {
			continue
		}
		if s.frames[i].state.CompareAndSwap(state, recipient) {
			return i
		}
	}
	return -1
}

func (s *Space) protected(index int, material uint64) bool {
	// Closing advances the version on the same payload. An older
	// announcement at this address belongs to a previous occupant.
	holds := func(h uint64) bool {
		return h != 0 && frameIndex(h) == index && version(h) >= material
	}
	lanes := s.lanes
	for i := range lanes {
		if holds(lanes[i].hazard.Load()) {
			return true
		}
	}
	views := s.views
	for i := range views {
		if holds(views[i].hazard.Load()) {
			return true
		}
	}
	return false
}

func (s *Space) retained(base, candidate *frame, v, recipient uint64) bool {
	if recipient != entityRecipients {
		if recipient == noRecipient {
			return false
		}
		i := int(recipient) - 2
		return s.watches[i].needs(base.watches[i].lease, v)
	}
	for group := range candidate.crossings {
		for marked := candidate.crossings[group].changed.Load(); marked != 0; marked &= marked - 1 {
			i := 64*group + bits.TrailingZeros64(marked)
			if s.watches[i].needs(base.watches[i].lease, v) {
				return true
			}
		}
	}
	return false
}

func (w *watchSlot) needs(lease, v uint64) bool {
	if lease == 0 {
		return false
	}
	next := w.next.Load()
	if v < next {
		return false
	}
	closed := w.closed.Load()
	// An earlier lease closed before next. A live owner can reach its own
	// cut but cannot pass it. A final generation match covers both loads.
	return (closed < next || v < closed) && w.lease.Load() == lease
}

type contactSource uint8

const (
	testContact contactSource = iota
	beforeContact
	afterContact
	emptyContact
)

func (f *frame) contactSource(shape Shape) contactSource {
	if shape.dim == 0 {
		return emptyContact
	}
	if f.change.kind == entityOp {
		switch shape {
		case f.entities[f.change.slot].shape:
			return afterContact
		case f.change.before:
			return beforeContact
		}
	}
	return testContact
}

func (word *crossingWord) contacts(source contactSource, open uint64, watches []registration, shape Shape) uint64 {
	switch source {
	case afterContact:
		return word.inside & open
	case beforeContact:
		return (word.inside ^ word.changed.Load()) & open
	case emptyContact:
		return 0
	}
	var mask uint64
	for ; open != 0; open &= open - 1 {
		bit := bits.TrailingZeros64(open)
		if shape.Intersects(watches[bit].region) {
			mask |= uint64(1) << bit
		}
	}
	return mask
}

func (f *frame) markCrossings(base *frame, after Shape) {
	// Contact depends on the shapes and regions, even when the entity IDs
	// differ. The protected frame supplies both ends of its entity move.
	before := f.change.before
	oldSource, newSource := base.contactSource(before), base.contactSource(after)
	for group := range f.crossings {
		start := group * 64
		watches := f.watches[start:]
		open := f.crossings[group].open
		word := &base.crossings[group]
		old := word.contacts(oldSource, open, watches, before)
		next := word.contacts(newSource, open, watches, after)
		f.crossings[group].inside = next
		f.crossings[group].changed.Store(old ^ next)
	}
}

func (f *frame) crossed(slot int) bool {
	return f.crossings[slot/64].changed.Load()&(uint64(1)<<(slot%64)) != 0
}

func (s *Space) copyFrame(dst int, base uint64) *frame {
	f, old := &s.frames[dst], &s.frames[frameIndex(base)]
	copy(f.entities, old.entities)
	copy(f.order, old.order)
	f.count = old.count
	copy(f.tree, old.tree)
	copy(f.watches, old.watches)
	for i := range f.crossings {
		f.crossings[i].open = old.crossings[i].open
	}
	if base&marker != 0 {
		// Consecutive closes share one frame. Retire those watches from
		// future contacts, keeping their leases to protect unread events.
		material := old.state.Load() >> recipientBits
		for i := range s.watches {
			if s.watches[i].closed.Load() > material {
				f.crossings[i/64].open &^= uint64(1) << (i % 64)
			}
		}
	}
	f.change = delta{}
	return f
}

func wanted(tag, mine uint64, crossed bool) bool {
	r := tag & recipientMask
	return r == mine || (r == entityRecipients && crossed)
}

type history [frameCount]uint64

// A watch keeps every older frame it still needs at its original address.
// Sample each address once, before this Read advances the watch.
func (s *Space) history(slot int) (ages history) {
	mine := watchRecipient(slot)
	for i := range s.frames {
		f := &s.frames[i]
		crossed := f.crossed(slot)
		tag := f.state.Load()
		if wanted(tag, mine, crossed) {
			ages[i] = tag >> recipientBits
		}
	}
	return ages
}

// A historical version can occupy only one address. After finding its tag,
// validate it again after the crossing bit in case a writer reused the frame.
func (s *Space) olderFrame(v uint64, slot int) *frame {
	for i := range s.frames {
		f := &s.frames[i]
		if f.state.Load()>>recipientBits != v {
			continue
		}
		crossed := f.crossed(slot)
		tag := f.state.Load()
		if tag>>recipientBits == v && wanted(tag, watchRecipient(slot), crossed) {
			return f
		}
		break
	}
	return nil
}

// Return the frame owed at v, or the next version to check.
func (s *Space) lookup(older *history, v, head uint64, slot int) (*frame, uint64) {
	next := version(head)
	if v == next {
		if head&marker != 0 {
			return nil, v + 1
		}
		f := &s.frames[frameIndex(head)]
		// Read the bit before validating the tag. A later occupant can
		// change either, but cannot restore this published version.
		crossed := f.crossed(slot)
		tag := f.state.Load()
		mine := watchRecipient(slot)
		if tag>>recipientBits == 0 && wanted(tag, mine, crossed) {
			// A writer can stop immediately after publishing. Validate the
			// reservation against the sampled head. If the head advanced,
			// its successor first finalized this version.
			if s.head.Load() == head {
				return f, v
			}
			tag = f.state.Load()
		}
		if tag>>recipientBits == v && wanted(tag, mine, crossed) {
			return f, v
		}
		return nil, v + 1
	}
	for i, at := range older {
		if at == v {
			return &s.frames[i], v
		}
		if v < at && at < next {
			next = at
		}
	}
	return nil, next
}
