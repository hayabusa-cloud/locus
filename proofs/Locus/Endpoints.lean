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

-- A writer can reuse the contacts of a shape with the same stored fields.
theorem reuse_contacts (positive : 0 < d) {s t : ClosedShape d} (same : s.fields = t.fields) (q : ClosedShape d) :
    s.intersects q = t.intersects q := by
  have eq := (ClosedShape.fields_iff_canonical s t).mp same
  rw [← ClosedShape.canonical_intersects positive s q, ← ClosedShape.canonical_intersects positive t q, eq]

end Locus.Endpoints
