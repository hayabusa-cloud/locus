// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import "code.hybscloud.com/iox"

// Snapshot keeps one version of a Space available for reading. Copies share
// the same handle. Release it after all lookups and cursor reads have finished.
type Snapshot struct {
	space *Space
	slot  int
	lease uint64
	token uint64
}

// Snapshot retains the current version. If it cannot claim a slot, it returns
// iox.ErrWouldBlock, or ErrExhausted if every slot generation is exhausted.
func (s *Space) Snapshot() (Snapshot, error) {
	if s.head.Load()&sealed != 0 {
		return Snapshot{}, ErrClosed
	}
	exhausted := 0
	for i := range s.views {
		v := &s.views[i]
		lease, ok := claimLease(&v.lease)
		if !ok {
			if v.lease.Load() >= leaseMax {
				exhausted++
			}
			continue
		}
		token := s.protect(&v.hazard)
		if token&sealed != 0 {
			v.hazard.Store(0)
			releaseLease(&v.lease, lease)
			return Snapshot{}, ErrClosed
		}
		return Snapshot{space: s, slot: i, lease: lease, token: token}, nil
	}
	if exhausted == len(s.views) {
		return Snapshot{}, ErrExhausted
	}
	return Snapshot{}, iox.ErrWouldBlock
}

// Version returns the selected version, including after release.
func (v Snapshot) Version() Version { return Version(version(v.token)) }

func (v Snapshot) valid() bool {
	return v.space != nil && v.space.views[v.slot].lease.Load() == v.lease
}

// Release frees the snapshot slot for reuse. Releasing another copy is harmless.
func (v Snapshot) Release() {
	if v.space == nil {
		return
	}
	slot := &v.space.views[v.slot]
	if slot.lease.CompareAndSwap(v.lease, v.lease+1) {
		slot.hazard.Store(0)
		releaseLease(&slot.lease, v.lease)
	}
}

// Lookup returns the entity as it was in this snapshot. It returns false if the
// entity was absent, the ID belongs to another space, or the snapshot was released.
func (v Snapshot) Lookup(id ID) (Entity, bool) {
	if !v.valid() || id.space != v.space.identity {
		return Entity{}, false
	}
	r := v.space.frames[frameIndex(v.token)].entities[id.slot]
	if !r.live() || r.generation != id.generation {
		return Entity{}, false
	}
	return v.space.entity(int(id.slot), r), true
}
