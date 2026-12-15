import Locus.Audience
import Locus.Lease

namespace Locus.Crossing

def contact (hit : S → S → Bool) (region : S) (shape : Option S) : Bool :=
  shape.elim false (fun s => hit s region)

-- One visit is charged even if both shapes are inside, or both are outside.
theorem entity_visit [DecidableEq E] [DecidableEq W] (g : Geometry S) (h : Nat)
    (hit : S → S → Bool) (w : W) (f : Indexed E W S) (e : E) (after : Option S) :
    let before := contact hit (f.state.regions w) (f.state.entities e)
    let now := contact hit (f.state.regions w) after
    spatialVisits g h hit w f (.entity e after) =
      [if before != now then some ⟨e,now⟩ else none] := by
  cases old : f.state.entities e <;> cases after <;>
    simp [spatialVisits,transition,contact,Spatial.member,spatialApply,set,old] <;> grind

theorem can_erase [DecidableEq E] [DecidableEq W] (g : Geometry S) (h : Nat)
    (hit : S → S → Bool) (w : W) (f : Indexed E W S) (e : E) (after : Option S) :
    spatialVisits g h hit w f (.entity e after) = [none] ↔
      contact hit (f.state.regions w) (f.state.entities e) = contact hit (f.state.regions w) after := by
  rw [entity_visit]
  split <;> simp_all

theorem absent_iff_silent [DecidableEq E] [DecidableEq W] (g : Geometry S) (h : Nat)
    (hit : S → S → Bool) (w : W) (f : Indexed E W S) (e : E) (after : Option S)
    (r : Nat → W → Bool) (needs : W → Nat → Prop)
    {cells : Frames.Cells A} {history : Frames.History A}
    (rep : Frames.Represents cells history (fun k => ∃ u, needs u k ∧ r k u = true))
    (requested : needs w v) (material : history v = some payload)
    (recipient : r v w = (contact hit (f.state.regions w) (f.state.entities e) !=
      contact hit (f.state.regions w) after)) :
    (∀ i x, Audience.project r w (cells i) ≠ some (v,x)) ↔
      spatialVisits g h hit w f (.entity e after) = [none] := by
  rw [← Frames.silent_iff_absent (Audience.projected_history r needs rep w) requested, can_erase]
  simp [material,recipient]

-- The membership after a crossing determines its direction. The bit comes
-- from this version, even if the owner has since moved the region.
def change (was now : Bool) : Option Bool := if was != now then some now else none

-- These two bits recover the current row and determine the next row for
-- either possible new contact. They also recover the old membership.
theorem continuation_exact (old now future : Bool) :
    let crossed := old != now
    ((if crossed then some now else none), change now future, crossed != now) =
      (change old now, change now future, old) := by
  cases old <;> cases now <;> rfl

-- This is the word built by OR-ing the marked slots. Padding stays zero.
def word : List (Fin 64) → BitVec 64
  | [] => 0
  | bit :: rest => (1#64 <<< bit.val) ||| word rest

theorem word_bit (slots : List (Fin 64)) (i : Fin 64) :
    (word slots).getLsbD i.val = decide (i ∈ slots) := by
  induction slots with
  | nil => simp [word]
  | cons x xs ih =>
    change ((BitVec.twoPow 64 x.val ||| word xs).getLsbD i.val) = _
    rw [BitVec.getLsbD_or,BitVec.getLsbD_twoPow,ih]
    simp [x.isLt, List.mem_cons, Fin.ext_iff, eq_comm]

theorem masks_exact (old next : BitVec 64) (i : Fin 64) :
    let changed := old ^^^ next
    (if changed.getLsbD i then some (next.getLsbD i) else none) =
      change (old.getLsbD i) (next.getLsbD i) := by
  simp only [BitVec.getLsbD_xor]
  cases old.getLsbD i <;> cases next.getLsbD i <;> decide

-- The surviving slots can reuse both contact vectors from the previous move.
theorem open_masks (old next active : BitVec 64) (i : Fin 64) :
    let before := old &&& active
    let after := next &&& active
    change (before.getLsbD i) (after.getLsbD i) =
      if active.getLsbD i then change (old.getLsbD i) (next.getLsbD i) else none := by
  simp only [BitVec.getLsbD_and]
  cases active.getLsbD i <;> simp [change]

theorem same_entity [DecidableEq E] [DecidableEq W] (hit : S → S → Bool) (state : Spatial E W S)
    (w : W) (e : E) (middle after : Option S) :
    let next := spatialApply state (.entity e middle)
    (next.member hit w e, (spatialApply next (.entity e after)).member hit w e) =
      (contact hit (state.regions w) middle, contact hit (state.regions w) after) := by
  cases middle <;> cases after <;> simp [Spatial.member,spatialApply,set,contact]

private theorem clear_bit (n i : Nat) :
    (n &&& (n-1)).testBit i = (n.testBit i && decide (n % 2^i ≠ 0)) := by
  induction i generalizing n with
  | zero =>
    rw [Nat.testBit_and]
    simp only [Nat.testBit_zero,Nat.pow_zero,Nat.mod_one,ne_self_iff_false,
      decide_false,Bool.and_false]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  | succ i ih =>
    rw [Nat.testBit_and,Nat.pow_succ]
    simp only [Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have part : (n-1)/2 = n/2-1 := by omega
      have rest : n % (2^i*2) = (n/2 % 2^i)*2 := calc
        n % (2^i*2) = ((n/2)*2) % (2^i*2) := congrArg (· % (2^i*2)) (by omega)
        _ = _ := Nat.mul_mod_mul_right ..
      rw [part,← Nat.testBit_and,ih,rest]
      by_cases zero : n/2 % 2^i = 0
      · simp [zero]
      · simp [zero,show n/2 % 2^i * 2 ≠ 0 by omega]
    · have part : (n-1)/2 = n/2 := by omega
      have rest : n % (2^i*2) ≠ 0 := by
        intro zero
        have eq := Nat.mod_mod_of_dvd n (show 2 ∣ 2^i*2 from Nat.dvd_mul_left _ _)
        rw [zero,odd] at eq
        contradiction
      simp [part,rest]

-- Each scan iteration visits the least marked slot and preserves every
-- remaining slot above it. All bits below it were already clear.
theorem scan_word (x : BitVec 64) (nonzero : x ≠ 0) (i : Nat) :
    x.getLsbD x.ctz.toNat = true ∧
      (x &&& (x-1)).getLsbD i = (x.getLsbD i && decide (x.ctz.toNat < i)) := by
  have first := BitVec.getLsbD_true_ctz_of_ne_zero nonzero
  refine ⟨first,?_⟩
  have positive : (1 : BitVec 64) ≤ x := by
    rw [BitVec.le_def]
    have ne : x.toNat ≠ 0 := by intro h; exact nonzero (BitVec.eq_of_toNat_eq h)
    change 1 ≤ x.toNat
    omega
  have lower : x.toNat % 2^i ≠ 0 ↔ x.ctz.toNat < i := by
    constructor
    · intro h
      obtain ⟨j,marked⟩ := Nat.exists_testBit_of_ne_zero h
      rw [Nat.testBit_mod_two_pow] at marked
      obtain ⟨below,present⟩ := Bool.and_eq_true_iff.mp marked
      have le : x.ctz.toNat ≤ j := by
        apply Nat.le_of_not_gt
        intro smaller
        exact Bool.noConfusion (present.symm.trans (BitVec.getLsbD_false_of_lt_ctz (x := x) smaller))
      exact Nat.lt_of_le_of_lt le (of_decide_eq_true below)
    · intro lt zero
      have mark : (x.toNat % 2^i).testBit x.ctz.toNat = true := by
        rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]
        exact first
      simp [zero] at mark
  change (x &&& (x-1)).toNat.testBit i = _
  rw [BitVec.toNat_and,BitVec.toNat_sub_of_le positive]
  change (x.toNat &&& (x.toNat-1)).testBit i = _
  rw [clear_bit,decide_eq_decide.mpr lower]
  rfl

-- Watch initializes its raw counter before publishing the registration.
theorem lower_bound (run : Lease.Run first current) :
    max first.lower current.lower = current.lower :=
  Nat.max_eq_right (lease_run_monotone run).2

end Locus.Crossing
