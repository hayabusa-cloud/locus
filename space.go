// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

import (
	"errors"
	"sync/atomic"
	"unsafe"
)

var (
	// ErrConfig means the dimensions or capacities are outside the supported range.
	ErrConfig = errors.New("locus: invalid configuration")
	// ErrStale means the ID does not identify a live entity in this space or the handle was released.
	ErrStale = errors.New("locus: stale identity")
	// ErrClosed means the space or subscription has closed.
	ErrClosed = errors.New("locus: closed")
	// ErrExhausted means a version or generation counter has reached its limit.
	ErrExhausted = errors.New("locus: exhausted counter")
	// ErrInitial means the caller must finish Initial before reading changes.
	ErrInitial = errors.New("locus: initial enumeration incomplete")
	// ErrBudget means the output buffer is empty or the visit budget is not positive.
	ErrBudget = errors.New("locus: empty output or nonpositive budget")
)

// Config sets the dimensions and capacities of a Space.
type Config struct {
	Dimensions    int
	Entities      int
	Subscriptions int // Number of subscription slots. Zero disables watches.
	Snapshots     int
	Writers       int // Maximum number of concurrent mutation calls.
}

// Version identifies one published state of a Space.
type Version uint64

// ID identifies one entity from insertion through removal in a particular Space.
// It is comparable. Its zero value identifies no entity. Keeping an ID does
// not keep the space or its backing storage alive.
type ID struct {
	space      *identity
	generation uint64
	slot       uint32
}

// Nonzero size gives each live space token a distinct address.
type identity byte

// Entity contains an entity's ID and shape at the version being read.
type Entity struct {
	ID    ID
	Shape Shape
}

// Space is a concurrent spatial index with fixed capacities. Create it with New
// and use it by pointer. Multiple goroutines can update its entities.
type Space struct {
	identity *identity
	config   Config
	head     atomic.Uint64
	closing  atomic.Uint64 // Proposed closing version and its 16-bit watch slot.
	frames   [frameCount]frame
	lanes    []lane
	views    []viewSlot
	watches  []watchSlot
	leaves   int
	bytes    uint64
}

// New validates c and allocates four spatial frames and the configured handle storage.
func New(c Config) (*Space, error) {
	if (c.Dimensions != 2 && c.Dimensions != 3) || c.Entities < 1 || c.Entities > 1<<20 || c.Subscriptions < 0 || c.Subscriptions > 1<<16 || c.Snapshots < 1 || c.Snapshots > 1<<20 || c.Writers < 1 || c.Writers > 1<<16 {
		return nil, ErrConfig
	}
	leaves := 1
	for leaves < c.Entities {
		leaves *= 2
	}
	s := &Space{identity: new(identity), config: c, leaves: leaves}
	s.lanes = make([]lane, c.Writers)
	s.views = make([]viewSlot, c.Snapshots)
	s.watches = make([]watchSlot, c.Subscriptions)
	for i := range s.frames {
		f := &s.frames[i]
		f.entities = make([]record, c.Entities)
		f.order = make([]uint32, c.Entities)
		f.tree = make([]bounds, 2*leaves)
		f.watches = make([]registration, c.Subscriptions)
		f.crossings = make([]crossingWord, (c.Subscriptions+63)/64)
	}
	s.frames[0].state.Store(1<<recipientBits | entityRecipients)
	s.head.Store(1 << 16)
	frameBytes := uint64(c.Entities)*uint64(unsafe.Sizeof(record{})+unsafe.Sizeof(uint32(0))) +
		uint64(2*leaves)*uint64(unsafe.Sizeof(bounds{})) +
		uint64(c.Subscriptions)*uint64(unsafe.Sizeof(registration{})) +
		uint64(len(s.frames[0].crossings))*uint64(unsafe.Sizeof(crossingWord{}))
	s.bytes = uint64(unsafe.Sizeof(*s)+unsafe.Sizeof(*s.identity)) + uint64(len(s.frames))*frameBytes +
		uint64(c.Writers)*uint64(unsafe.Sizeof(lane{})) +
		uint64(c.Snapshots)*uint64(unsafe.Sizeof(viewSlot{})) +
		uint64(c.Subscriptions)*uint64(unsafe.Sizeof(watchSlot{}))
	return s, nil
}

// Config returns the immutable configuration.
func (s *Space) Config() Config { return s.config }

// Bytes reports the bytes reserved for the space's objects and backing arrays.
// It excludes allocator headers, alignment overhead and caller buffers.
func (s *Space) Bytes() uint64 { return s.bytes }

// Settled reports whether the space is closed and each writer and handle slot
// was free when checked. Wait for concurrent calls before discarding the space.
func (s *Space) Settled() bool {
	if s.head.Load()&sealed == 0 {
		return false
	}
	for i := range s.lanes {
		if s.lanes[i].busy.Load() {
			return false
		}
	}
	for i := range s.views {
		if s.views[i].lease.Load()&3 != 0 {
			return false
		}
	}
	for i := range s.watches {
		if s.watches[i].lease.Load()&3 != 0 {
			return false
		}
	}
	return true
}

func (s *Space) entity(slot int, r record) Entity {
	return Entity{ID: ID{space: s.identity, generation: r.generation, slot: uint32(slot)}, Shape: r.shape}
}
