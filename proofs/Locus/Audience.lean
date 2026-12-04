import Locus.Frames
import Locus.Visits
import Locus.Scan
import Locus.Shape

namespace Locus

inductive Audience (Watch : Type) where
  | all
  | one (owner : Watch)
  deriving DecidableEq

namespace Audience

def accepts [DecidableEq W] : Audience W → W → Bool
  | .all, _ => true
  | .one a, w => decide (a = w)

-- The tag names the potential readers. For an entity update the crossing
-- bits select the actual recipients from this set.
def material : SpatialOp E W S → Option (Audience W)
  | .entity .. => some .all
  | .activate w _ | .region w _ => some (.one w)
  | .close _ | .seal => none

-- The whole visit list matters: even a call with one unit of budget can observe it.
theorem foreign_visit [DecidableEq E] [DecidableEq W] (g : Geometry S) (height : Nat)
    (hit : S → S → Bool) (w : W) (f : Indexed E W S) (op : SpatialOp E W S)
    (spatial : material op = some a) (foreign : accepts a w = false) :
    spatialVisits g height hit w f op = [none] := by
  cases op <;> cases spatial <;> simp_all [accepts,spatialVisits]

-- With one entity at p and each watching region at q, moving the entity to q
-- enters every region. Moving one region to p enters only that region.
private def scene (p q : S) : Indexed Unit W S :=
  ⟨⟨fun _ => some p, fun _ => q⟩,[()]⟩

private def move (p q : S) : Audience W → SpatialOp Unit W S
  | .all => .entity () (some q)
  | .one w => .region w p

theorem move_witness [DecidableEq W] (g : Geometry S) (hit : S → S → Bool) (p q : S)
    (initially : hit p q = false) (here : hit p p = true) (there : hit q q = true)
    (a : Audience W) (w : W) :
    spatialVisits g 0 hit w (scene p q) (move p q a) =
      [if a.accepts w then some ⟨(),true⟩ else none] := by
  have leaf : ((scene p q : Indexed Unit W S).tree 0) = .leaf ((),p) := rfl
  cases a with
  | all =>
    simp [move,accepts,spatialVisits,transition,scene,Spatial.member,spatialApply,set,initially,there]
  | one who =>
    by_cases same : who = w
    · subst who
      simp only [move,spatialVisits,accepts,decide_true,ite_true,leaf,Tree.visits]
      simp [transition,scene,initially,here]
    · simp [move,accepts,spatialVisits,same]

/-- Two legal points realize every recipient pattern in each native dimension. -/
theorem native_moves [DecidableEq W] (dim : d = 2 ∨ d = 3) (a : Audience W) :
    ∃ (f : Indexed Unit W (ClosedShape d)) (op : SpatialOp Unit W (ClosedShape d)),
      material op = some a ∧ ∀ w,
        spatialVisits ⟨d,ClosedShape.bounds,ClosedShape.isBox⟩ 0 ClosedShape.intersects w f op =
          [if a.accepts w then some ⟨(),true⟩ else none] := by
  let p : ClosedShape d := .ball (fun _ => 1) 0
  let q : ClosedShape d := .ball (fun _ => 0) 0
  refine ⟨scene p q,move p q a,by cases a <;> rfl,?_⟩
  intro w
  apply move_witness
  all_goals rcases dim with rfl | rfl <;> decide

-- Apply the existing four-cell representation theorem to each watch's history.
def project (recipients : Nat → W → Bool) (w : W)
    (entry : Option (Nat × α)) : Option (Nat × α) :=
  entry.bind fun p => if recipients p.1 w then some p else none

private theorem projected_entry (r : Nat → W → Bool) (w : W)
    (entry : Option (Nat × α)) :
    project r w entry = some (v, x) ↔ entry = some (v, x) ∧ r v w = true := by
  cases entry with
  | none => simp [project]
  | some p =>
    obtain ⟨k,y⟩ := p
    cases h : r k w <;> simp [project,h] <;> grind

theorem projected_history (r : Nat → W → Bool) (needs : W → Nat → Prop)
    (rep : Frames.Represents cells history (fun v => ∃ w, needs w v ∧ r v w = true))
    (w : W) :
    Frames.Represents (fun i => project r w (cells i))
      (fun v => if r v w then history v else none) (needs w) := by
  constructor
  · intro i v x found
    obtain ⟨stored,yes⟩ := (projected_entry r w _).mp found
    simpa [yes] using rep.sound i v x stored
  · intro v x needed found
    cases yes : r v w with
    | false => simp [yes] at found
    | true =>
      obtain ⟨i,stored⟩ := rep.complete v x ⟨w,needed,yes⟩ (by simpa [yes] using found)
      exact ⟨i,(projected_entry r w _).mpr ⟨stored,yes⟩⟩

-- A scan of a personal version has exactly one temporal obligation.
theorem personal_scan [DecidableEq W] (owner : W) (needs : W → Prop) :
    (∃ w, needs w ∧ (one owner).accepts w = true) ↔ needs owner := by
  simp [accepts]

theorem scan_stays_clear [DecidableEq R] [DecidableEq W] (recipient : W → Bool)
    {s t : Shared R W} (step : Shared.Step s t) (old : v < s.root)
    (clear : ¬∃ w, s.Owes w v ∧ recipient w = true) :
    ¬∃ w, t.Owes w v ∧ recipient w = true := by
  rintro ⟨w,owed,included⟩
  exact old_history_not_created step old (fun h => clear ⟨w,h,included⟩) owed

-- The low 17 bits name an entity update or one of the 65,536 slots. A positive
-- word with version zero is a reservation. The all-zero word is free.
def code : Audience (Fin 65536) → Nat
  | .all => 1
  | .one i => i.val + 2

def word (v : Nat) (a : Audience (Fin 65536)) := v * 131072 + code a

theorem word_exact (a : Audience (Fin 65536)) (v : Nat) (bound : v < 2^47) :
    0 < word v a ∧ word v a < 2^64 ∧ word v a / 131072 = v ∧
      word v a % 131072 = code a := by
  cases a with
  | all => simp [word,code] <;> omega
  | one i => have := i.isLt; simp [word,code] <;> omega

theorem word_recipient (a : Audience (Fin 65536)) (w : Fin 65536) (v : Nat) (bound : v < 2^47) :
    (word v a % 131072 = 1 ∨ word v a % 131072 = w.val + 2) ↔ a.accepts w = true := by
  rw [(word_exact a v bound).2.2.2]
  cases a with
  | all => exact ⟨fun _ => rfl,fun _ => Or.inl rfl⟩
  | one i =>
    change (i.val + 2 = 1 ∨ i.val + 2 = w.val + 2) ↔ decide (i = w) = true
    rw [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext (by omega),fun h => Or.inr (by rw [h])⟩

theorem word_bits (v : BitVec 47) (r : BitVec 17) :
    let packed := (v.zeroExtend 64 <<< 17) ||| r.zeroExtend 64
    packed >>> 17 = v.zeroExtend 64 ∧ packed &&& 0x1ffff = r.zeroExtend 64 := by
  let packed := (v.zeroExtend 64 <<< 17) ||| r.zeroExtend 64
  have vfit : (v.zeroExtend 64).toNat = v.toNat := BitVec.toNat_setWidth_of_le (by decide)
  have rfit : (r.zeroExtend 64).toNat = r.toNat := BitVec.toNat_setWidth_of_le (by decide)
  have shift : v.toNat <<< 17 < 2^64 := by
    rw [Nat.shiftLeft_eq]
    have := v.isLt
    omega
  have raw : packed.toNat = v.toNat * 131072 + r.toNat := by
    unfold packed
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,vfit,rfit,Nat.mod_eq_of_lt shift,
      ← Nat.shiftLeft_add_eq_or_of_lt r.isLt,Nat.shiftLeft_eq]
  have mask : (0x1ffff : BitVec 64).toNat = 2^17-1 := by decide
  change packed >>> 17 = _ ∧ packed &&& 0x1ffff = _
  have := r.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_ushiftRight,raw,Nat.shiftRight_eq_div_pow,vfit]
    omega
  · rw [BitVec.toNat_and,raw,mask,Nat.and_two_pow_sub_one_eq_mod,rfit]
    omega

private theorem another (two : 2 ≤ n) (w : Fin n) : ∃ x : Fin n, x ≠ w := by
  by_cases zero : w.val = 0
  · exact ⟨⟨1,by omega⟩,fun eq => by have h := congrArg Fin.val eq; simp [zero] at h⟩
  · exact ⟨⟨0,by omega⟩,fun eq => zero (congrArg Fin.val eq).symm⟩

theorem distinguished (two : 2 ≤ n) {a b : Audience (Fin n)}
    (same : ∀ w, a.accepts w = b.accepts w) : a = b := by
  cases a with
  | all =>
    cases b with
    | all => rfl
    | one w =>
      obtain ⟨x,diff⟩ := another two w
      simpa [accepts,Ne.symm diff] using same x
  | one w =>
    cases b with
    | all =>
      obtain ⟨x,diff⟩ := another two w
      simpa [accepts,Ne.symm diff] using same x
    | one x => have eq : x = w := by simpa [accepts] using (same w).symm
               rw [eq]

theorem label_bound (two : 2 ≤ n) (encode : Audience (Fin n) → Fin m)
    (decode : Fin m → Fin n → Bool) (correct : ∀ a w, decode (encode a) w = a.accepts w) :
    n + 1 ≤ m := by
  let choices : List (Audience (Fin n)) := .all :: (List.finRange n).map .one
  have nodup : choices.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp, List.pairwise_map.mpr ((List.nodup_finRange n).imp ?_)⟩
    intro x y ne eq
    exact ne (Audience.one.inj eq)
  have codes : (choices.map encode).Nodup := List.pairwise_map.mpr (nodup.imp (fun ne eq =>
    ne (distinguished two (fun w => (correct _ w).symm.trans ((congrArg (fun k => decode k w) eq).trans (correct _ w))))))
  have size := codes.length_le_of_subset (l₂ := List.finRange m) (fun x _ => List.mem_finRange x)
  simpa [choices] using size

-- Follow one address after a material head is sampled. Its old version never
-- returns after reuse. A later writer may nevertheless install a reservation
-- for a recipient that would pass the reader's first audience test.
inductive Phase where
  | pending | current | past | reused (matchingReservation : Bool)
  deriving DecidableEq

inductive Step (owed : Bool) : Phase → Phase → Prop where
  | mark : Step owed .pending .current
  | advance : Step owed .current .past
  | reuse (absent : owed = false) (other : Bool) : Step owed .past (.reused other)
  | later (a b : Bool) : Step owed (.reused a) (.reused b)

inductive Run (owed : Bool) (a : Phase) : Phase → Prop where
  | refl : Run owed a a
  | next : Run owed a b → Step owed b c → Run owed a c

private theorem extend (x : Run owed i j) (y : Run owed j k) : Run owed i k := by
  induction y with
  | refl => exact x
  | next _ step ih => exact .next ih step

private def rank : Phase → Nat
  | .pending => 0 | .current => 1 | .past => 2 | .reused _ => 3

private theorem ordered (run : Run owed a b) : rank a ≤ rank b := by
  induction run with
  | refl => exact Nat.le_refl _
  | next _ step ih => exact Nat.le_trans ih (by cases step <;> simp [rank])

private theorem held (run : Run true .pending a) : rank a < 3 := by
  induction run with
  | refl => decide
  | next _ step ih => cases step <;> simp_all [rank]

inductive Sample where
  | miss | reservation | tagged
  deriving DecidableEq

def sample (owed : Bool) : Phase → Sample
  | .pending => if owed then .reservation else .miss
  | .current | .past => if owed then .tagged else .miss
  | .reused yes => if yes then .reservation else .miss

def sameHead : Phase → Bool
  | .pending | .current => true
  | .past | .reused _ => false

def lookup (first : Sample) (head : Bool) (last : Sample) : Bool :=
  match first with
  | .miss => false
  | .tagged => true
  | .reservation => head || last == .tagged

-- The three atomic observations may be separated by arbitrary legal steps.
theorem head_lookup (start : Run owed .pending a) (check : Run owed a b) (finish : Run owed b c) :
    lookup (sample owed a) (sameHead b) (sample owed c) = owed := by
  have ab := ordered check
  have bc := ordered finish
  cases owed
  · cases a with
    | pending | current | past => rfl
    | reused yes =>
      have moved : sameHead b = false := by cases b <;> simp_all [rank,sameHead]
      have miss : (sample false c == .tagged) = false := by
        cases c with
        | pending | current | past => rfl
        | reused flag => cases flag <;> rfl
      cases yes with
      | false => rfl
      | true =>
        change (sameHead b || (sample false c == .tagged)) = false
        simp only [moved,miss,Bool.false_or]
  · have ha := held start
    have hb := held (extend start check)
    have hc := held (extend (extend start check) finish)
    cases a <;> cases b <;> cases c <;> simp_all [rank,sample,sameHead,lookup]

-- A writer completes the entity bitmap before publishing. A later occupant
-- may set an unrelated bit between the horizon sample and the tag load.
private def bitAt (owed other : Bool) : Phase → Bool
  | .reused _ => other
  | _ => owed

private theorem sample_after_bit (before : Run owed a b) :
    sample (bitAt owed other a) b = sample owed b := by
  have order := ordered before
  cases a with
  | pending | current | past => rfl
  | reused x => cases b <;> simp_all [rank,sample]

theorem head_after_bit (start : Run owed .pending a) (tag : Run owed a b)
    (check : Run owed b c) (finish : Run owed c d) (other : Bool) :
    lookup (sample (bitAt owed other a) b) (sameHead c) (sample (bitAt owed other a) d) = owed := by
  rw [sample_after_bit tag, sample_after_bit (extend (extend tag check) finish)]
  exact head_lookup (extend start tag) check finish

theorem historical_bit (start : Run owed .past a) (tag : Run owed a b) (other : Bool) :
    (sample (bitAt owed other a) b == .tagged) = owed := by
  rw [sample_after_bit tag]
  have run := extend start tag
  have order := ordered run
  cases owed
  · cases b with
    | pending | current | past => rfl
    | reused flag => cases flag <;> rfl
  · have fixed := held (extend (.next (.next .refl .mark) .advance) run)
    cases b <;> simp_all [rank,sample]

end Audience
end Locus
