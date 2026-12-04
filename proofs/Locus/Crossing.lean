import Locus.Audience
import Locus.Profile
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
private def spot (d : Nat) (k : Int) : ClosedShape d := .ball (fun _ => k) 0

private theorem spot_legal {k : Int} (h : 0 ≤ k ∧ k ≤ 3) : (spot d k).Admissible := by
  constructor
  · intro i
    change -(limit : Int) ≤ k ∧ k ≤ limit
    unfold limit
    omega
  · decide

private def region (d : Nat) : Option Bool → ClosedShape d
  | none => spot d 2
  | some false => spot d 0
  | some true => spot d 1

theorem native_vectors [DecidableEq W] (directions : W → Option Bool) (dim : d = 2 ∨ d = 3) :
    ∃ f : Indexed Unit W (ClosedShape d),
      f.state.entities () = some (spot d 0) ∧ (spot d 0).Admissible ∧ (spot d 1).Admissible ∧
      ∀ w, (f.state.regions w).Admissible ∧
        spatialVisits ⟨d,ClosedShape.bounds,ClosedShape.isBox⟩ 0 ClosedShape.intersects
          w f (.entity () (some (spot d 1))) = [(directions w).map (fun present => ⟨(),present⟩)] := by
  let f : Indexed Unit W (ClosedShape d) :=
    ⟨⟨fun _ => some (spot d 0),fun w => region d (directions w)⟩,[()]⟩
  refine ⟨f,rfl,spot_legal (by decide),spot_legal (by decide),?_⟩
  intro w
  constructor
  · change (region d (directions w)).Admissible
    cases directions w with
    | none => exact spot_legal (by decide)
    | some b => cases b <;> apply spot_legal <;> decide
  · rw [entity_visit]
    change [if contact _ (region d (directions w)) (some (spot d 0)) !=
        contact _ (region d (directions w)) (some (spot d 1)) then
        some (⟨(),contact ClosedShape.intersects (region d (directions w)) (some (spot d 1))⟩ :
          Event Unit) else none] = _
    cases directions w with
    | none => rcases dim with rfl | rfl <;> decide
    | some b => cases b <;> rcases dim with rfl | rfl <;> decide

-- Write a label in base b and select one digit per watch.
private def digits (b n : Nat) (pos : 0 < b) (x : Fin (b^n)) (i : Fin n) : Fin b :=
  ⟨x.val / b^i.val % b,Nat.mod_lt _ pos⟩

private theorem digits_determine (pos : 0 < b) (n x y : Nat) (hx : x < b^n) (hy : y < b^n)
    (same : ∀ i < n, x / b^i % b = y / b^i % b) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have first := same 0 (by omega)
    simp only [Nat.pow_zero,Nat.div_one] at first
    have small (k : Nat) (bound : k < b^(n+1)) : k / b < b^n :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_succ] using bound)
    have rest := ih (x/b) (y/b) (small x hx) (small y hy) (by
      intro i hi
      simpa [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm] using same (i+1) (by omega))
    have rebuilt := Nat.mod_add_div x b
    rw [first,rest,Nat.mod_add_div] at rebuilt
    exact rebuilt.symm

private theorem label_bound (b n m : Nat) (pos : 0 < b) (symbol : Fin b → α)
    (distinct : ∀ x y, symbol x = symbol y → x = y)
    (encode : (Fin n → α) → Fin m) (decode : Fin m → Fin n → α)
    (correct : ∀ a w, decode (encode a) w = a w) : b^n ≤ m := by
  let state := fun (x : Fin (b^n)) => encode (fun i => symbol (digits b n pos x i))
  have unique {x y} (eq : state x = state y) : x = y := by
    apply Fin.ext
    apply digits_determine pos n _ _ x.isLt y.isLt
    intro i hi
    let w : Fin n := ⟨i,hi⟩
    have value := congrArg (fun k => decode k w) eq
    simp only [state,correct] at value
    exact congrArg Fin.val (distinct _ _ value)
  have codes : ((List.finRange (b^n)).map state).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun different eq => different (unique eq))
  simpa using codes.length_le_of_subset (l₂ := List.finRange m) (fun x _ => List.mem_finRange x)

theorem support_labels (encode : (Fin n → Bool) → Fin m) (decode : Fin m → Fin n → Bool)
    (correct : ∀ a w, decode (encode a) w = a w) : 2^n ≤ m :=
  label_bound 2 n m (by decide) (fun x => x == 1) (by decide) encode decode correct

theorem direction_labels (encode : (Fin n → Option Bool) → Fin m) (decode : Fin m → Fin n → Option Bool)
    (correct : ∀ a w, decode (encode a) w = a w) : 3^n ≤ m :=
  label_bound 3 n m (by decide) (fun x => if x = 0 then none else some (x == 2))
    (by decide) encode decode correct

def change (was now : Bool) : Option Bool := if was != now then some now else none

-- The next point misses every watch. Its exit or silence distinguishes the
-- two possible meanings of silence at the preceding version.
def transcript (p : Bool × Bool) := (change p.1 p.2, change p.2 false)

private def recover (rows : Option Bool × Option Bool) : Bool × Bool :=
  let middle := rows.2.isSome
  (middle != rows.1.isSome, middle)

theorem transcript_recovers (p : Bool × Bool) : recover (transcript p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private def scope (d : Nat) : Bool × Bool → ClosedShape d
  | (false,false) => spot d 3
  | (true,false) => spot d 0
  | (false,true) => spot d 1
  | (true,true) => .box (fun _ => ⟨0,1⟩) (fun _ => show (0 : Int) ≤ 1 by decide)

theorem native_continuation [DecidableEq W] (contactPair : W → Bool × Bool) (dim : d = 2 ∨ d = 3) :
    ∃ f : Indexed Unit W (ClosedShape d), f.state.entities () = some (spot d 0) ∧
      (spot d 0).Admissible ∧ (spot d 1).Admissible ∧ (spot d 2).Admissible ∧
      ∀ w, (f.state.regions w).Admissible ∧
        let g : Geometry (ClosedShape d) := ⟨d,ClosedShape.bounds,ClosedShape.isBox⟩
        let first := SpatialOp.entity () (some (spot d 1))
        let middle := {f with state := spatialApply f.state first}
        let row := fun (p : Option Bool) => [p.map (fun inside => (⟨(),inside⟩ : Event Unit))]
        (spatialVisits g 0 ClosedShape.intersects w f first,
          spatialVisits g 0 ClosedShape.intersects w middle (.entity () (some (spot d 2)))) =
          (row (transcript (contactPair w)).1, row (transcript (contactPair w)).2) := by
  let f : Indexed Unit W (ClosedShape d) :=
    ⟨⟨fun _ => some (spot d 0),fun w => scope d (contactPair w)⟩,[()]⟩
  refine ⟨f,rfl,spot_legal (by decide),spot_legal (by decide),spot_legal (by decide),?_⟩
  intro w
  have hits (p : Bool × Bool) : (scope d p).Admissible ∧
      (spot d 0).intersects (scope d p) = p.1 ∧ (spot d 1).intersects (scope d p) = p.2 ∧
      (spot d 2).intersects (scope d p) = false := by
    rcases p with ⟨a,b⟩
    constructor
    · cases a <;> cases b
      · exact spot_legal (by decide)
      · exact spot_legal (by decide)
      · exact spot_legal (by decide)
      · intro i
        exact show -(limit : Int) ≤ 0 ∧ (1 : Int) ≤ limit by decide
    · rcases dim with rfl | rfl <;> cases a <;> cases b <;> decide
  obtain ⟨legal,old,mid,last⟩ := hits (contactPair w)
  refine ⟨legal,?_⟩
  dsimp only
  rw [entity_visit,entity_visit]
  simp only [f,contact,spatialApply,set,ite_true,Option.elim_some,transcript,change,old,mid,last]
  cases (contactPair w).1 <;> cases (contactPair w).2 <;> rfl

-- Lower bound for a decoder that receives the summary and the new contact
-- bits. The common continuation already supplies all-false new contacts.
theorem continuation_labels (encode : (Fin n → Bool × Bool) → Fin m)
    (observe : Fin m → Fin n → Option Bool × Option Bool)
    (correct : ∀ a w, observe (encode a) w = transcript (a w)) : 4^n ≤ m :=
  label_bound 4 n m (by decide) (fun i => (decide (2 ≤ i.val), i.val % 2 == 1))
    (by decide) encode (fun code w => recover (observe code w))
    (fun a w => by rw [correct,transcript_recovers])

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
