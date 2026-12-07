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

end Locus.Endpoints
