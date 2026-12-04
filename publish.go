// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"code.hybscloud.com/iox"
	"code.hybscloud.com/spin"
)

type delta struct {
	kind   uint8
	first  Kind // The root leaf's crossing on a region move.
	slot   int
	before Shape // The previous entity shape or subscription region.
}

const (
	entityOp uint8 = iota // All entity mutations leave the same kind of change to read.
	insertOp
	replaceOp
	removeOp
	watchOp
	regionOp
	closeOp
)

// Insert adds an entity and returns its ID and the new space version.
func (s *Space) Insert(shape Shape) (ID, Version, error) {
	return s.mutate(insertOp, ID{}, shape)
}

// Replace atomically changes a live entity's geometry, retaining its identity.
// An equal shape succeeds without a new version.
func (s *Space) Replace(id ID, shape Shape) (Version, error) {
	_, v, err := s.mutate(replaceOp, id, shape)
	return v, err
}

// Remove retires an entity. Existing snapshots retain its old record.
func (s *Space) Remove(id ID) (Version, error) {
	_, v, err := s.mutate(removeOp, id, Shape{})
	return v, err
}

func (s *Space) mutate(op uint8, id ID, shape Shape) (ID, Version, error) {
	if op != removeOp && shape.Dimensions() != s.config.Dimensions {
		return ID{}, 0, ErrShape
	}
	if op != insertOp && id.space != s.identity {
		return ID{}, 0, ErrStale
	}
	li, err := s.claimLane()
	if err != nil {
		if s.head.Load()&sealed != 0 {
			return ID{}, 0, ErrClosed
		}
		return ID{}, 0, err
	}
	defer s.releaseLane(li)
	var wait spin.Wait
	for {
		base := s.protect(&s.lanes[li].hazard)
		if base&sealed != 0 {
			return ID{}, 0, ErrClosed
		}
		old := &s.frames[frameIndex(base)]
		slot := int(id.slot)
		if op == insertOp {
			slot = -1
			for i, r := range old.entities {
				if !r.live {
					slot = i
					break
				}
			}
			if slot < 0 {
				return ID{}, 0, iox.ErrWouldBlock
			}
		} else if !old.entities[slot].live || old.entities[slot].generation != id.generation {
			return ID{}, 0, ErrStale
		} else if op == replaceOp && old.entities[slot].shape == shape {
			return id, Version(version(base)), nil
		}
		v := version(base) + 1
		if v > versionMax-uint64(len(s.watches))-1 {
			return ID{}, 0, ErrExhausted
		}
		dst := s.claim(base, entityRecipients)
		if dst < 0 {
			return ID{}, 0, iox.ErrWouldBlock
		}
		f := s.copyFrame(dst, base)
		r := f.entities[slot]
		f.change.kind, f.change.slot = entityOp, slot
		if len(f.crossings) != 0 {
			f.change.before = r.shape
			f.markCrossings(old, shape)
		}
		if op == insertOp {
			r.generation = v
		}
		r.live = op != removeOp
		r.shape = shape
		if r.live {
			r.key = shape.key()
		}
		f.entities[slot] = r
		s.updateTree(f, old, uint32(slot))
		token := v<<16 | uint64(dst)
		if s.head.CompareAndSwap(base, token) {
			return ID{space: s.identity, generation: r.generation, slot: uint32(slot)}, Version(v), nil
		}
		f.state.Store(0)
		wait.Once()
	}
}

// Close stops new snapshots, subscriptions, and updates. It records one end
// version for all still-open subscriptions. Existing snapshots and pending
// changes remain readable. Repeated calls return the same version.
func (s *Space) Close() (Version, error) {
	if head := s.head.Load(); head&sealed != 0 {
		return Version(version(head)), nil
	}
	li, err := s.claimLane()
	if err != nil {
		return 0, err
	}
	defer s.releaseLane(li)
	var wait spin.Wait
	for {
		base := s.protect(&s.lanes[li].hazard)
		if base&sealed != 0 {
			return Version(version(base)), nil
		}
		v := version(base) + 1
		if v > versionMax {
			return 0, ErrExhausted
		}
		if s.head.CompareAndSwap(base, sealed|closeToken(base)) {
			return Version(v), nil
		}
		wait.Once()
	}
}
