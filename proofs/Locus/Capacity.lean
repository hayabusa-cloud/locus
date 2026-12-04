import Locus.Machine
import Locus.Progress
import Locus.Resources

namespace Locus

theorem no_orphan_reservation {s : Store Slot Owner Value} (safe : s.Safe)
    (reserved : (s.cells i).mark = .reserved) (unowned : (s.cells i).owner = none) :
    s.location s.root = i := by
  rcases safe.reservation i reserved with ⟨owner,held⟩ | current
  · rw [unowned] at held; contradiction
  · exact current

theorem finalization_helpable [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) : (s.finalize s.root).Safe ∧
    ((s.finalize s.root).cells (s.location s.root)).mark = .committed s.root :=
  ⟨finalize_safe safe safe.current,by simp [Store.finalize,set]⟩

-- Counting actual owned addresses, including stopped owners. The finite owner
-- type is instantiated by candidate lanes, watch-close slots and seal lanes.
theorem private_count_bounded {s : Store Slot (Fin owners) Value} (safe : s.Safe)
    (held : List (Slot × Fin owners)) (unique : (held.map Prod.fst).Nodup)
    (owned : ∀ pair ∈ held, (s.cells pair.1).owner = some pair.2) : held.length ≤ owners := by
  have distinct : (held.map Prod.snd).Nodup := by
    apply List.pairwise_map.mpr
    have pairs : held.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp unique
    apply List.Pairwise.imp_of_mem ?_ pairs
    intro a b ha hb different same
    exact different (safe.exclusive a.1 b.1 a.2 (owned a ha) (by simpa [same] using owned b hb))
  have count := distinct.length_le_of_subset
    (l₂ := List.finRange owners) (by intro i hi; exact List.mem_finRange i)
  simpa using count

def claimFirst (available : Slot → Bool) : List Slot → Option Slot
  | [] => none
  | slot::rest => if available slot then some slot else claimFirst available rest

theorem admission_progress (available : Slot → Bool) (slots : List Slot)
    (capacity : ∃ slot ∈ slots, available slot = true) :
    ∃ slot, claimFirst available slots = some slot ∧ available slot = true := by
  induction slots with
  | nil => simp at capacity
  | cons i rest ih =>
      by_cases free : available i = true
      · exact ⟨i,by simp [claimFirst,free],free⟩
      · have later : ∃ slot ∈ rest, available slot = true := by
          obtain ⟨j,member,found⟩ := capacity
          rcases List.mem_cons.mp member with equal | after
          · subst j; contradiction
          · exact ⟨j,after,found⟩
        obtain ⟨j,found,freej⟩ := ih later
        exact ⟨j,by simpa [claimFirst,free] using found,freej⟩

-- Successful claims consume private capacity. Their ownership cannot be
-- mistaken for an abandoned, ownerless reservation by another scanner.
theorem reserved_frame_accounted {s : Store Slot Owner Value} (safe : s.Safe)
    (reserved : (s.cells i).mark = .reserved) (notRoot : i ≠ s.location s.root) :
    ∃ owner, (s.cells i).owner = some owner := by
  rcases safe.reservation i reserved with own | current
  · exact own
  · exact False.elim (notRoot current.symm)

-- A finite close drain charges one history lookup per commit and each pending
-- tree visit. Empty groups also cost one step; idle open watches are excluded.
def drainRank (groups : List Nat) : Nat := (groups.map (·+1)).sum

inductive DrainStep : List Nat → List Nat → Prop
  | visit (n rest) : DrainStep ((n+1)::rest) (n::rest)
  | finish (rest) : DrainStep (0::rest) rest

theorem drain_decreases (step : DrainStep before after) : drainRank after < drainRank before := by
  cases step <;> simp [drainRank] <;> omega

theorem close_settles (run : Nat → List Nat)
    (continues : ∀ n, DrainStep (run n) (run (n+1))) : False := by
  have bounded : ∀ n, n + drainRank (run n) ≤ drainRank (run 0) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := drain_decreases (continues n); omega
  have := bounded (drainRank (run 0)+1)
  omega

-- The progress argument counts steps taken by pending writers. Pauses,
-- observations and calls refused for lack of capacity do not publish a version.
theorem source_mutation_progress (run : Nat → State) (attempts : State → List Attempt)
    (quiet : ∀ n, QuietPoolStep root bound (attempts (run n)) (attempts (run (n+1)))) : False :=
  mutation_lock_free (fun n => attempts (run n)) quiet

end Locus
