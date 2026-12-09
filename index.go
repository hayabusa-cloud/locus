// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package locus

// key orders shapes by center. Searches use each shape's full extent, so
// discarding the low bits of 3D coordinates changes only their ordering.
func (s Shape) key() uint64 {
	var coordinates [3]uint64
	for axis := range int(s.dim) {
		center := (int64(s.a[axis]) + int64(s.b[axis])) / 2
		coordinates[axis] = uint64(center + int64(Limit))
	}
	if s.dim == 3 {
		return spread3(coordinates[0]) | spread3(coordinates[1])<<1 | spread3(coordinates[2])<<2
	}
	return spread2(coordinates[0]) | spread2(coordinates[1])<<1
}

// spread2 places the 30 coordinate bits in the even positions.
func spread2(x uint64) uint64 {
	x = (x | x<<16) & 0x0000_ffff_0000_ffff
	x = (x | x<<8) & 0x00ff_00ff_00ff_00ff
	x = (x | x<<4) & 0x0f0f_0f0f_0f0f_0f0f
	x = (x | x<<2) & 0x3333_3333_3333_3333
	return (x | x<<1) & 0x5555_5555_5555_5555
}

// spread3 places the upper 20 coordinate bits in every third position.
func spread3(x uint64) uint64 {
	x >>= 10
	x = (x | x<<32) & 0x001f_0000_0000_ffff
	x = (x | x<<16) & 0x001f_0000_ff00_00ff
	x = (x | x<<8) & 0x100f_00f0_0f00_f00f
	x = (x | x<<4) & 0x10c3_0c30_c30c_30c3
	return (x | x<<2) & 0x1249_2492_4924_9249
}

// firstVacant selects the lowest free slot in a frame with room for an insert.
// If the live entities occupy consecutive slots from zero, the next slot is free.
func (f *frame) firstVacant() int {
	records := f.entities[:f.count]
	for i := range records {
		if !records[i].live() {
			return i
		}
	}
	return len(records)
}

// rank finds where to insert an entry, ordered by Morton key and then slot.
func (f *frame) rank(key uint64, slot uint32) int {
	lo, hi := 0, f.count
	for lo < hi {
		mid := lo + (hi-lo)/2
		other := f.order[mid]
		k := f.entities[other].key
		if k < key || (k == key && other < slot) {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

func moveRank[T any](rows []T, from, to int, value T) {
	if from < to {
		copy(rows[from:to], rows[from+1:to+1])
	} else if to < from {
		copy(rows[to+1:from+1], rows[to:from])
	}
	rows[to] = value
}

func (s *Space) updateTree(f, old *frame, slot uint32) {
	before, after := &old.entities[slot], &f.entities[slot]
	wasLive, live := before.live(), after.live()
	from := old.count
	if wasLive {
		from = old.rank(before.key, slot)
	}
	to := from
	switch {
	case !live:
		f.count--
		to = f.count
	case !wasLive:
		f.count++
		to = old.rank(after.key, slot)
	case before.key != after.key:
		to = old.rank(after.key, slot)
		if to > from {
			to-- // Removing the old entry shifts the destination one place left.
		}
	}
	cover := bounds{valid: live}
	if live {
		cover.lo, cover.hi = after.shape.Bounds()
	}
	moveRank(f.order, from, to, slot)
	moveRank(f.tree[s.leaves:], from, to, cover)

	// Only ancestors of the edited leaves can differ from the copied frame.
	lo, hi := s.leaves+min(from, to), s.leaves+max(from, to)
	for lo > 1 {
		lo, hi = lo/2, hi/2
		for i := lo; i <= hi; i++ {
			f.tree[i] = union(f.tree[2*i], f.tree[2*i+1])
		}
	}
}
