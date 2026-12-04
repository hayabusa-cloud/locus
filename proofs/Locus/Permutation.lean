import Locus.Protection

namespace Locus

-- order[:count] is the mathematical list below. The insertion cut may depend
-- on any key: spatial correctness is independent of Morton quantization.
def editOrder [BEq Slot] (order : List Slot) (slot : Slot) (live : Bool) (cut : Nat) : List Slot :=
  let rest := order.erase slot
  if live then rest.insertIdx cut slot else rest

theorem live_permutation_unique [BEq Slot] [LawfulBEq Slot]
    (order : List Slot) (slot : Slot) (live : Bool) (cut : Nat)
    (unique : order.Nodup) (within : cut ≤ (order.erase slot).length) :
    (editOrder order slot live cut).Nodup := by
  cases live with
  | false => exact unique.erase slot
  | true =>
      have clean : (slot :: order.erase slot).Nodup :=
        List.nodup_cons.mpr ⟨unique.not_mem_erase,unique.erase slot⟩
      exact (List.perm_insertIdx slot (order.erase slot) within).symm.nodup clean

theorem live_permutation_exact [BEq Slot] [LawfulBEq Slot]
    (order : List Slot) (slot : Slot) (live : Bool) (cut : Nat)
    (unique : order.Nodup) (within : cut ≤ (order.erase slot).length) :
    e ∈ editOrder order slot live cut ↔ (e = slot ∧ live = true) ∨ (e ≠ slot ∧ e ∈ order) := by
  cases live with
  | false => simpa [editOrder] using unique.mem_erase_iff (a := e) (b := slot)
  | true =>
      have perm := List.perm_insertIdx slot (order.erase slot) within
      simpa [editOrder,List.mem_cons,unique.mem_erase_iff] using perm.mem_iff (a := e)

theorem live_permutation_update [BEq Slot] [LawfulBEq Slot] [DecidableEq Slot]
    (order : List Slot) (present : Slot → Bool) (slot : Slot) (live : Bool) (cut : Nat)
    (unique : order.Nodup) (exactly : ∀ e, e ∈ order ↔ present e = true)
    (within : cut ≤ (order.erase slot).length) :
    (editOrder order slot live cut).Nodup ∧
      ∀ e, e ∈ editOrder order slot live cut ↔ set present slot live e = true := by
  refine ⟨live_permutation_unique order slot live cut unique within,?_⟩
  intro e
  rw [live_permutation_exact order slot live cut unique within]
  by_cases same : e = slot <;> simp [set,same,exactly]

-- Binary search preserves an interval of admissible cuts and strictly reduces
-- its length; neither key collisions nor a changed location affect membership.
theorem insertion_search_bounds {lo hi : Nat} (pending : lo < hi) :
    lo ≤ (lo+hi)/2 ∧ (lo+hi)/2 < hi ∧
    hi-((lo+hi)/2+1) < hi-lo ∧ (lo+hi)/2-lo < hi-lo := by omega

end Locus
