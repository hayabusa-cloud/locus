import Locus.Crossing
import Locus.Equality

namespace Locus.Endpoints

inductive Origin where
  | test | before | after | empty
  deriving DecidableEq

def origin [DecidableEq S] (blank : S) (last : Option (S × S)) (x : S) : Origin :=
  if x = blank then .empty else
    match last with
    | none => .test
    | some (a,b) => if x = b then .after else if x = a then .before else .test

-- The cost counts calls to the missing contact predicate for one word.
def read (source : Origin) (changed inside : BitVec 64) (probe : Unit → BitVec 64) : Nat × BitVec 64 :=
  match source with
  | .test => (1,probe ())
  | .before => (0,inside ^^^ changed)
  | .after => (0,inside)
  | .empty => (0,0)

theorem read_exact [DecidableEq S] (blank : S) (last : Option (S × S)) (x : S)
    (m : S → BitVec 64) (absent : m blank = 0) (changed inside : BitVec 64)
    (valid : ∀ a b, last = some (a,b) → changed = m a ^^^ m b ∧ inside = m b) :
    read (origin blank last x) changed inside (fun _ => m x) =
      (if x == blank || last.any (fun p => x == p.1 || x == p.2) then 0 else 1, m x) := by
  by_cases empty : x = blank
  · subst x
    simp [origin,read,absent]
  cases last with
  | none => simp [origin,read,empty]
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨rfl,rfl⟩ := valid a b rfl
    by_cases hb : x = b
    · subst x
      simp [origin,read,empty]
    by_cases ha : x = a
    · have back : m b ^^^ (m a ^^^ m b) = m a := by
        rw [BitVec.xor_comm (m b) (m a ^^^ m b),BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
      subst x
      simp [origin,read,empty,hb,back]
    · simp [origin,read,empty,hb,ha]

-- Canonical field equality decides whether either shape can supply the
-- other's contact with every legal region. A legal point detects a mismatch.
theorem uniform_reuse (dims : 2 ≤ d) (s t : ClosedShape d) (hs : s.Admissible) (ht : t.Admissible) :
    s.fields = t.fields ↔ ∀ q : ClosedShape d, q.Admissible → s.intersects q = t.intersects q := by
  have positive : 0 < d := by omega
  have symmetric (a b : ClosedShape d) : a.intersects b = b.intersects a := by
    apply Bool.eq_iff_iff.mpr
    simp only [ClosedShape.intersects_exact positive, and_comm]
  constructor
  · intro eq q _
    obtain same := (ClosedShape.fields_iff_canonical s t).mp eq
    rw [← ClosedShape.canonical_intersects positive s q, ← ClosedShape.canonical_intersects positive t q, same]
  · intro same
    apply (ClosedShape.fields_iff_legal_points dims s t hs ht).mpr
    intro p legal
    rw [symmetric _ s, symmetric _ t]
    exact same (.ball p 0) ⟨legal, by decide⟩

-- Each question may inspect the entire hidden population and returns one
-- Boolean. Both the next question and the stopping time may depend on it.
inductive Plan (H A : Type) where
  | done (answer : A)
  | ask (question : H → Bool) (no yes : Plan H A)

namespace Plan

def run : Plan H A → H → A
  | .done a, _ => a
  | .ask q l r, h => if q h then r.run h else l.run h

def cost : Plan H A → H → Nat
  | .done _, _ => 0
  | .ask q l r, h => (if q h then r.cost h else l.cost h) + 1

private def tape : Plan H A → H → Nat
  | .done _, _ => 0
  | .ask q l r, h => if q h then 2 * r.tape h + 1 else 2 * l.tape h

private def replay : Plan H A → Nat → A
  | .done a, _ => a
  | .ask _ l r, k => if k % 2 = 1 then r.replay (k / 2) else l.replay (k / 2)

private theorem tape_lt (p : Plan H A) (h : H) : p.tape h < 2^(p.cost h) := by
  induction p with
  | done => exact Nat.zero_lt_one
  | ask q l r il ir =>
    cases e : q h <;> simp [tape,cost,e,Nat.pow_succ] <;> omega

private theorem replay_tape (p : Plan H A) (h : H) : p.replay (p.tape h) = p.run h := by
  induction p with
  | done => rfl
  | ask q l r il ir =>
    have half (k : Nat) : (2*k+1)/2 = k := by omega
    cases e : q h <;> simp [replay,tape,run,e,half,il,ir]

-- This bound uses only the runs on the stated family. An unreachable long
-- branch in the tree cannot increase the information available to those runs.
theorem labels (p : Plan H A) (family : T → H) (budget : Nat) (bound : ∀ t, p.cost (family t) ≤ budget) :
    ∃ encode : T → Fin (2^budget), ∃ decode : Fin (2^budget) → A,
      ∀ t, decode (encode t) = p.run (family t) := by
  refine ⟨fun t => ⟨p.tape (family t), Nat.lt_of_lt_of_le (p.tape_lt _) (Nat.pow_le_pow_right (by decide) (bound t))⟩,
    fun code => p.replay code.val,fun t => p.replay_tape (family t)⟩

private def bind (p : Plan H A) (next : A → Plan H B) : Plan H B :=
  match p with
  | .done a => next a
  | .ask q l r => .ask q (l.bind next) (r.bind next)

private theorem run_bind (p : Plan H A) (next : A → Plan H B) (h : H) :
    (p.bind next).run h = (next (p.run h)).run h := by
  induction p with
  | done => rfl
  | ask q l r il ir => cases e : q h <;> simp [bind,run,e,il,ir]

private theorem cost_bind (p : Plan H A) (next : A → Plan H B) (h : H) :
    (p.bind next).cost h = p.cost h + (next (p.run h)).cost h := by
  induction p with
  | done => simp [bind,run,cost]
  | ask q l r il ir => cases e : q h <;> simp [bind,run,cost,e,il,ir] <;> omega

private def each : (n : Nat) → (Fin n → Plan H A) → Plan H (Fin n → A)
  | 0, _ => .done Fin.elim0
  | n+1, p => (p 0).bind fun x =>
      (each n (fun i => p i.succ)).bind fun xs => .done (Fin.cases x xs)

private theorem each_exact (n : Nat) (p : Fin n → Plan H A) (h : H) (k : Nat)
    (uniform : ∀ w, (p w).cost h = k) :
    (each n p).run h = (fun w => (p w).run h) ∧ (each n p).cost h = n*k := by
  induction n with
  | zero => exact ⟨funext (fun w => w.elim0), by simp [each,cost]⟩
  | succ n ih =>
    obtain ⟨eval,count⟩ := ih (fun i => p i.succ) (fun i => uniform i.succ)
    constructor
    · simp only [each,run_bind,run,eval]
      funext w
      exact Fin.cases rfl (fun _ => rfl) w
    · simp only [each,cost_bind,cost,Nat.add_zero,count,uniform,Nat.succ_mul]
      omega

private def getBit (saved : Option Bool) (question : H → Bool) : Plan H Bool :=
  match saved with
  | some b => .done b
  | none => .ask question (.done false) (.done true)

private theorem getBit_run (saved : Option Bool) (q : H → Bool) (h : H) :
    (getBit saved q).run h = saved.getD (q h) := by
  cases saved <;> cases e : q h <;> simp [getBit,run,e]

private theorem getBit_cost (saved : Option Bool) (q : H → Bool) (h : H) :
    (getBit saved q).cost h = (if saved.isNone then 1 else 0) := by
  cases saved <;> cases e : q h <;> simp [getBit,cost,e]

-- An available vector supplies all its bits at once. Each missing vector
-- needs one question per watch. Known vectors can have arbitrary contents.
def refresh (a b : Option (Fin n → Bool)) (old now : Fin n → H → Bool) : Plan H (Fin n → Bool × Bool) :=
  each n fun w => (getBit (a.map (· w)) (old w)).bind fun x =>
    (getBit (b.map (· w)) (now w)).bind fun y => .done (x != y,y)

theorem refresh_exact (a b : Option (Fin n → Bool)) (old now : Fin n → H → Bool) (h : H) :
    let x := a.getD (fun w => old w h)
    let y := b.getD (fun w => now w h)
    (refresh a b old now).run h = (fun w => (x w != y w,y w)) ∧
      (refresh a b old now).cost h = n*((if a.isNone then 1 else 0) + (if b.isNone then 1 else 0)) := by
  unfold refresh
  dsimp only
  apply And.imp _ id (each_exact n _ h _ ?_)
  · intro eval
    rw [eval]
    funext w
    cases a <;> cases b <;> simp [run_bind,run,getBit_run]
  · intro w
    cases a <;> cases b <;> simp [cost_bind,cost,getBit_cost]

end Plan

private def point (d : Nat) (k : Fin 5) : ClosedShape d := .ball (fun _ => (k.val : Int)) 0

private def window (d : Nat) : Bool × Bool → ClosedShape d
  | (false,false) => point d 4
  | (true,false) => point d 2
  | (false,true) => point d 3
  | (true,true) => .box (fun _ => ⟨2,3⟩) (fun _ => show (2 : Int) ≤ 3 by decide)

private theorem point_legal (k : Fin 5) : (point d k).Admissible := by
  refine ⟨?_,by decide⟩
  intro i
  change -(limit : Int) ≤ (k.val : Int) ∧ (k.val : Int) ≤ limit
  unfold limit
  omega

theorem native_windows (dims : d = 2 ∨ d = 3) (p : Bool × Bool) :
    (window d p).Admissible ∧
      (point d 0).intersects (window d p) = false ∧ (point d 1).intersects (window d p) = false ∧
      (point d 2).intersects (window d p) = p.1 ∧ (point d 3).intersects (window d p) = p.2 := by
  obtain ⟨a,b⟩ := p
  constructor
  · cases a <;> cases b
    · exact point_legal _
    · exact point_legal _
    · exact point_legal _
    · intro i
      exact show -(limit : Int) ≤ 2 ∧ (3 : Int) ≤ limit by decide
  · rcases dims with rfl | rfl <;> cases a <;> cases b <;> decide

abbrev Roster (d n : Nat) := Fin n → ClosedShape d

-- Every roster in the lower bound gives the same two preceding contact words.
def Quiet (r : Roster d n) : Prop :=
  ∀ w, (r w).Admissible ∧ (point d 0).intersects (r w) = false ∧ (point d 1).intersects (r w) = false

def reply (a b : Fin 5) (r : Roster d n) (w : Fin n) : Bool × Bool :=
  let x := (point d a).intersects (r w)
  let y := (point d b).intersects (r w)
  (x != y, y)

-- On the same native inputs as the lower bounds, test only the endpoints
-- not covered by the previous move. This gives actual trees for all three costs.
theorem native_plan (a b : Fin 5) (d n : Nat) :
    ∃ p : Plan (Roster d n) (Fin n → Bool × Bool), ∀ r, Quiet r →
      p.run r = reply a b r ∧ p.cost r = n*((if a.val < 2 then 0 else 1) + (if b.val < 2 then 0 else 1)) := by
  let saved (k : Fin 5) : Option (Fin n → Bool) := if k.val < 2 then some (fun _ => false) else none
  let test := fun (k : Fin 5) (w : Fin n) (r : Roster d n) => (point d k).intersects (r w)
  refine ⟨Plan.refresh (saved a) (saved b) (test a) (test b),?_⟩
  intro r quiet
  have value (k : Fin 5) (w : Fin n) : (saved k).getD (fun i => test k i r) w = test k w r := by
    by_cases small : k.val < 2
    · have choice : k = 0 ∨ k = 1 := by omega
      rcases choice with rfl | rfl
      · exact (quiet w).2.1.symm
      · exact (quiet w).2.2.symm
    · simp [saved,small]
  obtain ⟨run,cost⟩ := Plan.refresh_exact (saved a) (saved b) (test a) (test b) r
  constructor
  · rw [run]
    funext w
    simp only [value,reply,test]
  · rw [cost]
    by_cases x : a.val < 2 <;> by_cases y : b.val < 2 <;> simp [saved,x,y]

private def family (d : Nat) (bits : Fin n → Bool × Bool) : Roster d n :=
  fun w => window d (bits w)

private theorem quiet_family (dims : d = 2 ∨ d = 3) (bits : Fin n → Bool × Bool) : Quiet (family d bits) := by
  intro w
  obtain ⟨legal,a,b,_,_⟩ := native_windows dims (bits w)
  exact ⟨legal,a,b⟩

private theorem unpack (x y : Bool) : ((x != y) != y, y) = (x,y) := by
  cases x <;> cases y <;> rfl

-- One old endpoint and one fresh endpoint need n binary observations in the
-- worst case. The known locations, the old bits and the entity IDs are fixed.
theorem one_fresh (dims : d = 2 ∨ d = 3) (p : Plan (Roster d n) (Fin n → Bool × Bool))
    (correct : ∀ r, Quiet r → p.run r = reply 1 2 r)
    (bound : ∀ r, Quiet r → p.cost r ≤ budget) : n ≤ budget := by
  let make (t : Fin n → Bool) := family d (fun w => (t w,false))
  have quiet (t) : Quiet (make t) := quiet_family dims _
  obtain ⟨encode,decode,ok⟩ := p.labels make budget (fun t => bound _ (quiet t))
  have count := Crossing.support_labels encode (fun k w => (decode k w).2) (by
    intro t w
    rw [ok,correct _ (quiet _)]
    exact (native_windows dims (t w,false)).2.2.2.1)
  exact Nat.le_of_not_gt fun bigger => (Nat.not_lt_of_ge count) (Nat.pow_lt_pow_right (by decide : 1 < 2) bigger)

-- With two fresh endpoints the bound doubles on the same native geometry
-- family, even when a question can combine information about several watches.
theorem two_fresh (dims : d = 2 ∨ d = 3) (p : Plan (Roster d n) (Fin n → Bool × Bool))
    (correct : ∀ r, Quiet r → p.run r = reply 2 3 r)
    (bound : ∀ r, Quiet r → p.cost r ≤ budget) : 2*n ≤ budget := by
  obtain ⟨encode,decode,ok⟩ := p.labels (family (n := n) d) budget (fun t => bound _ (quiet_family dims t))
  have count := Crossing.continuation_labels encode (fun k w =>
    let row := decode k w
    Crossing.transcript (row.1 != row.2, row.2)) (by
      intro t w
      rw [ok,correct _ (quiet_family dims t)]
      obtain ⟨_,_,_,a,b⟩ := native_windows dims (t w)
      simp only [family,reply,a,b,unpack])
  have pow : 4^n = 2^(2*n) := by rw [Nat.pow_mul]
  rw [pow] at count
  exact Nat.le_of_not_gt fun bigger => (Nat.not_lt_of_ge count) (Nat.pow_lt_pow_right (by decide : 1 < 2) bigger)

-- A move followed by removal also exposes both memberships through the
-- public rows. The same lower bound holds for a reader of those two visits.
theorem move_remove (dims : d = 2 ∨ d = 3)
    (p : Plan (Roster d n) (Fin n → Option Bool × Option Bool))
    (correct : ∀ r, Quiet r → ∀ w, p.run r w = Crossing.transcript
      ((point d 2).intersects (r w), (point d 3).intersects (r w)))
    (bound : ∀ r, Quiet r → p.cost r ≤ budget) : 2*n ≤ budget := by
  obtain ⟨encode,decode,ok⟩ := p.labels (family (n := n) d) budget (fun t => bound _ (quiet_family dims t))
  have count := Crossing.continuation_labels encode decode (by
    intro t w
    rw [ok,correct _ (quiet_family dims t)]
    obtain ⟨_,_,_,a,b⟩ := native_windows dims (t w)
    simp only [family,a,b])
  rw [show 4^n = 2^(2*n) by rw [Nat.pow_mul]] at count
  exact Nat.le_of_not_gt fun bigger => (Nat.not_lt_of_ge count) (Nat.pow_lt_pow_right (by decide : 1 < 2) bigger)

end Locus.Endpoints
