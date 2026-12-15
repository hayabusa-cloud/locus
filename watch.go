// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"code.hybscloud.com/iox"
	"code.hybscloud.com/spin"
)

// Subscription tracks entities that intersect one region. Give the subscription
// and all its copies a single owner. Other Space operations can run concurrently.
// To release its slot, finish reading after Close or call Cancel.
type Subscription struct {
	space *Space
	slot  int
	lease uint64
	token uint64
}

// Watch starts a subscription at one version. Callers must create the space
// with at least one subscription slot to use Watch. Initial lists the members
// at the starting version, and Read returns later changes.
func (s *Space) Watch(region Shape) (Subscription, error) {
	if region.Dimensions() != s.config.Dimensions {
		return Subscription{}, ErrShape
	}
	if s.head.Load()&sealed != 0 {
		return Subscription{}, ErrClosed
	}
	li, err := s.claimLane()
	if err != nil {
		return Subscription{}, err
	}
	defer s.releaseLane(li)
	var sub Subscription
	exhausted := 0
	for i := range s.watches {
		if lease, ok := claimLease(&s.watches[i].lease); ok {
			sub = Subscription{space: s, slot: i, lease: lease}
			break
		} else if s.watches[i].lease.Load() >= leaseMax {
			exhausted++
		}
	}
	if sub.space == nil {
		if exhausted > 0 && exhausted == len(s.watches) {
			return Subscription{}, ErrExhausted
		}
		return Subscription{}, iox.ErrWouldBlock
	}
	w := &s.watches[sub.slot]
	w.changes = walk{}
	defer func() {
		if sub.token == 0 {
			sub.release()
		}
	}()
	var wait spin.Wait
	for {
		base := s.protect(&s.lanes[li].hazard)
		if base&sealed != 0 {
			return Subscription{}, ErrClosed
		}
		v := version(base) + 1
		if v > versionMax-uint64(len(s.watches))-1 {
			return Subscription{}, ErrExhausted
		}
		dst := s.claim(base, watchRecipient(sub.slot))
		if dst < 0 {
			return Subscription{}, iox.ErrWouldBlock
		}
		f := s.copyFrame(dst, base)
		f.watches[sub.slot] = registration{region: region, lease: sub.lease}
		f.crossings[sub.slot/64].open |= uint64(1) << (sub.slot % 64)
		f.change = delta{kind: watchOp, slot: sub.slot}
		w.initial = traversal{walk: newWalk(s.leaves, f.count), region: region}
		w.next.Store(v)
		token := v<<16 | uint64(dst)
		if s.head.CompareAndSwap(base, token) {
			sub.token = token
			return sub, nil
		}
		f.state.Store(0)
		wait.Once()
	}
}

// Version returns the version at which the subscription started, even after release.
func (s Subscription) Version() Version { return Version(version(s.token)) }

func (s Subscription) valid() bool {
	return s.space != nil && s.space.watches[s.slot].lease.Load() == s.lease
}

func (sub Subscription) cut() uint64 {
	if v := sub.space.watches[sub.slot].closed.Load(); v > version(sub.token) {
		return v
	}
	return 0
}

// Initial copies entities that intersected the region when the subscription began.
// Each call visits at most budget tree nodes. Later updates do not affect these
// results. Call Initial until it returns nil before calling Read.
func (sub Subscription) Initial(dst []Entity, budget int) (int, error) {
	if !sub.valid() {
		return 0, ErrStale
	}
	s, w := sub.space, &sub.space.watches[sub.slot]
	if w.initial.node == 0 {
		return 0, nil
	}
	n, err := w.initial.read(s, &s.frames[frameIndex(sub.token)], dst, budget)
	if err == nil {
		w.next.Store(version(sub.token) + 1)
	}
	return n, err
}

// Region atomically changes the subscription's region. Initial still uses the
// starting region. Passing the current region uses no new version.
func (sub Subscription) Region(region Shape) (Version, error) {
	if !sub.valid() {
		return 0, ErrStale
	}
	if region.Dimensions() != sub.space.config.Dimensions {
		return 0, ErrShape
	}
	return sub.mutate(regionOp, region)
}

// Close records the subscription's end version without acquiring a frame.
// Repeated calls return that version until the subscription is released.
// Finish Initial and call Read until it returns nil to keep all pending events,
// or call Cancel to discard them.
func (sub Subscription) Close() (Version, error) {
	if !sub.valid() {
		return 0, ErrStale
	}
	return sub.mutate(closeOp, Shape{})
}

func (sub Subscription) mutate(op uint8, region Shape) (Version, error) {
	s := sub.space
	if cut := sub.cut(); cut != 0 {
		return closedResult(op, cut)
	}
	li, err := s.claimLane()
	if err != nil {
		if head := s.head.Load(); head&sealed != 0 {
			return closedResult(op, version(head))
		}
		return 0, err
	}
	defer s.releaseLane(li)
	var wait spin.Wait
	for {
		base := s.protect(&s.lanes[li].hazard)
		if op == closeOp {
			// A competing closer may have published this watch's cut.
			if cut := sub.cut(); cut != 0 {
				return Version(cut), nil
			}
		}
		if base&sealed != 0 {
			return closedResult(op, version(base))
		}
		old := &s.frames[frameIndex(base)]
		r := &old.watches[sub.slot]
		if op == regionOp && r.region == region {
			return Version(version(base)), nil
		}
		v := version(base) + 1
		if v > versionMax || (op == regionOp && v > versionMax-uint64(len(s.watches))-1) {
			return 0, ErrExhausted
		}
		if op == closeOp {
			if s.publishClose(base, sub.slot) {
				return Version(v), nil
			}
			wait.Once()
			continue
		}
		recipient, first := s.regionRecipient(old, sub.slot, &r.region, &region)
		dst := s.claim(base, recipient)
		if dst < 0 {
			return 0, iox.ErrWouldBlock
		}
		f := s.copyFrame(dst, base)
		f.change = delta{kind: op, first: first, slot: sub.slot, before: r.region}
		f.watches[sub.slot].region = region
		token := v<<16 | uint64(dst)
		if s.head.CompareAndSwap(base, token) {
			return Version(v), nil
		}
		f.state.Store(0)
		wait.Once()
	}
}

// Any closer may publish the marker for the watch named at this version.
// The ticket takes effect only if the marker wins the head CAS.
func (s *Space) publishClose(base uint64, slot int) bool {
	v := version(base) + 1
	mine := v<<16 | uint64(slot)
	ticket := s.closing.Load()
	if ticket>>16 < v {
		if !s.closing.CompareAndSwap(ticket, mine) {
			return false
		}
		ticket = mine
	}
	if ticket>>16 != v || !s.head.CompareAndSwap(base, closeToken(base)) {
		return false
	}
	s.recordClose(ticket)
	return ticket == mine
}

// Called only for a published individual marker. The next publisher protects
// that marker first. A late helper can never lower a reused slot's cut.
func (s *Space) recordClose(ticket uint64) {
	v := ticket >> 16
	cut := &s.watches[uint16(ticket)].closed
	for {
		old := cut.Load()
		if old >= v || cut.CompareAndSwap(old, v) {
			return
		}
	}
}

func closedResult(op uint8, cut uint64) (Version, error) {
	if op == regionOp {
		return 0, ErrClosed
	}
	return Version(cut), nil
}

// Cancel closes the subscription and discards its unreturned records.
// An already released subscription is harmless to cancel.
func (sub Subscription) Cancel() error {
	if !sub.valid() {
		return nil
	}
	if _, err := sub.mutate(closeOp, Shape{}); err != nil {
		return err
	}
	sub.release()
	return nil
}

// The owner has finished using the slot. Another Watch can claim it immediately.
func (sub Subscription) release() {
	releaseLease(&sub.space.watches[sub.slot].lease, sub.lease)
}
