import Std

namespace Locus

inductive Allocation where
  | free
  | reserved
  | published
  | retired
  deriving DecidableEq

def countState (s : Allocation) (pool : List Allocation) : Nat :=
  (pool.filter (· == s)).length

theorem storage_bounded (pool : List Allocation) :
    countState .free pool + countState .reserved pool +
    countState .published pool + countState .retired pool = pool.length := by
  induction pool with
  | nil => rfl
  | cons head tail ih =>
      cases head <;> simp_all [countState] <;> omega

theorem free_slot_exists {pool : List Allocation}
    (available : 0 < countState .free pool) : Allocation.free ∈ pool := by
  simp only [countState] at available
  have nonempty : pool.filter (· == Allocation.free) ≠ [] := by
    intro h; simp [h] at available
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  have h := List.mem_filter.mp hx
  have eq : x = Allocation.free := by simpa using h.2
  simpa [eq] using h.1

theorem lease_generation_increases {generation : Nat}
    (room : generation < 2^64 - 4) :
    generation < generation + 4 ∧ generation + 4 < 2^64 := by omega

theorem version_no_aba {old next : Nat} (h : old < next) : old ≠ next := by omega

theorem closure_version_reserve {v subscriptions : Nat}
    (ordinary : v ≤ (2^47 - 1) - subscriptions - 1)
    (capacity : subscriptions + 1 ≤ 2^47 - 1) :
    v + subscriptions + 1 ≤ 2^47 - 1 := by omega

-- Each other mutation can hold two ordinary private frames and one base.
-- Count snapshots, open watches and retained history separately.
theorem admission_slack {capacity held history snapshots watches writers : Nat}
    (provisioned : history + snapshots + watches + 3*writers + 1 ≤ capacity)
    (charged : held ≤ history + snapshots + watches + 3*writers) :
    0 < capacity - held := by omega

end Locus
