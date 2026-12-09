import Std

namespace Locus

-- Arithmetic interpretation of the Go head's non-overlapping bit fields.
def rootWord (version slot : Nat) : Nat := version * 65536 + slot
def rootVersion (word : Nat) : Nat := (word % 2^63) / 65536
def rootSlot (word : Nat) : Nat := word % 65536

theorem word_version_exact {version slot : Nat}
    (hv : version < 2^47) (hs : slot < 65536) :
    rootVersion (rootWord version slot) = version := by
  simp only [rootVersion, rootWord]
  omega

theorem word_slot_exact {version slot : Nat} (hs : slot < 65536) :
    rootSlot (rootWord version slot) = slot := by
  simp only [rootSlot, rootWord]
  omega

theorem word_fits {version slot : Nat}
    (hv : version < 2^47) (hs : slot < 65536) : rootWord version slot < 2^63 := by
  simp only [rootWord]
  omega

theorem word_uint64_exact {version slot : Nat}
    (hv : version < 2^47) (hs : slot < 65536) :
    (UInt64.ofNat (rootWord version slot)).toNat = rootWord version slot := by
  have bound := word_fits hv hs
  simp only [UInt64.toNat_ofNat']
  omega

theorem sealed_word_version (word : Nat) :
    rootVersion (word + 2^63) = rootVersion word := by
  simp only [rootVersion]
  omega

theorem sealed_word_slot (word : Nat) :
    rootSlot (word + 2^63) = rootSlot word := by
  simp only [rootSlot]
  omega

theorem root_word_injective {va vb ia ib : Nat}
    (ha : va < 2^47) (hb : vb < 2^47)
    (hia : ia < 65536) (hib : ib < 65536)
    (same : rootWord va ia = rootWord vb ib) : va = vb ∧ ia = ib := by
  constructor
  · have h := congrArg rootVersion same
    simpa [word_version_exact ha hia, word_version_exact hb hib] using h
  · have h := congrArg rootSlot same
    simpa [word_slot_exact hia, word_slot_exact hib] using h

theorem lease_generation_increases {generation : Nat}
    (room : generation < 2^64 - 4) :
    generation < generation + 4 ∧ generation + 4 < 2^64 := by omega

theorem closure_version_reserve {v subscriptions : Nat}
    (ordinary : v ≤ (2^47 - 1) - subscriptions - 1)
    (capacity : subscriptions + 1 ≤ 2^47 - 1) :
    v + subscriptions + 1 ≤ 2^47 - 1 := by omega

end Locus
