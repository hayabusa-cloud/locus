import Locus.Audience

namespace Locus.Region

-- The writer inspects the root once. An open branch leaves its children
-- to the reader. A leaf can finish with one row.
inductive Root (E R : Type) where
  | quiet
  | emit (value : R)
  | descend (left right : Tree E)

def inspect (bounds : E → BoxCover d) (viable : BoxCover d → Bool) (row : E → Option R) :
    Tree E → Root E R
  | .empty => .quiet
  | .leaf e => (row e).elim .quiet .emit
  | .branch l r => if ((Tree.branch l r).cover bounds).any viable then .descend l r else .quiet

def Root.visits (bounds : E → BoxCover d) (viable : BoxCover d → Bool) (row : E → Option R) :
    Root E R → List (Option R)
  | .quiet => [none]
  | .emit x => [some x]
  | .descend l r => none :: (l.visits bounds viable row ++ r.visits bounds viable row)

def Root.needed : Root E R → Bool
  | .quiet => false
  | .emit _ | .descend .. => true

theorem root_trace (tree : Tree E) (bounds : E → BoxCover d) (viable : BoxCover d → Bool)
    (row : E → Option R) :
    (inspect bounds viable row tree).visits bounds viable row = tree.visits bounds viable row := by
  cases tree with
  | empty => rfl
  | leaf e => cases h : row e <;> simp [inspect,Root.visits,Tree.visits,h]
  | branch l r => cases h : ((Tree.branch l r).cover bounds).any viable <;>
      simp [inspect,Root.visits,Tree.visits,h]

-- For one due version the smallest valid read returns the first optional row
-- and whether Through advances. The outside option denotes no charged work.
def unitRead : List (Option R) → Option (Option R × Bool)
  | [] => none
  | x :: xs => some (x,xs.isEmpty)

theorem unit_erasure (work : List (Option R)) :
    unitRead work = some (none,true) ↔ work = [none] := by
  cases work with
  | nil => simp [unitRead]
  | cons x xs => cases xs <;> cases x <;> simp [unitRead]

theorem root_needed (tree : Tree E) (bounds : E → BoxCover d) (viable : BoxCover d → Bool)
    (row : E → Option R) :
    (inspect bounds viable row tree).needed = false ↔ tree.visits bounds viable row = [none] := by
  cases tree with
  | empty => simp [inspect,Root.needed,Tree.visits]
  | leaf e => cases h : row e <;> simp [inspect,Root.needed,Tree.visits,h]
  | branch l r =>
    have nonempty := List.ne_nil_of_length_pos (tree_visits_bounded l bounds viable row).1
    cases h : ((Tree.branch l r).cover bounds).any viable <;>
      simp [inspect,Root.needed,Tree.visits,h,nonempty]

theorem own_move [DecidableEq E] [DecidableEq W] (g : Geometry S) (height : Nat)
    (hit : S → S → Bool) (owner : W) (f : Indexed E W S) (next : S) :
    let old := f.state.regions owner
    let root := inspect (fun es : E × S => g.bounds es.2) (g.regionViable old next)
      (fun (e,s) => transition e (fun _ => hit s old) (fun _ => hit s next)) (f.tree height)
    root.needed = false ↔ unitRead (spatialVisits g height hit owner f (.region owner next)) = some (none,true) := by
  simp only [unit_erasure,spatialVisits,ite_true]
  exact root_needed _ _ _ _

-- Restore every charged visit from the owner's retained observation or the
-- ordinary one-visit decoder. A foreign watch always takes the latter path.
theorem projected_move [DecidableEq E] [DecidableEq W] (g : Geometry S) (height : Nat)
    (hit : S → S → Bool) (owner reader : W) (f : Indexed E W S) (next : S) :
    let bounds := fun es : E × S => g.bounds es.2
    let old := f.state.regions owner
    let viable := g.regionViable old next
    let row := fun (e,s) => transition e (fun _ => hit s old) (fun _ => hit s next)
    let root := inspect bounds viable row (f.tree height)
    (if owner = reader ∧ root.needed = true then root.visits bounds viable row else [none]) =
      spatialVisits g height hit reader f (.region owner next) := by
  dsimp only
  by_cases same : owner = reader
  · subst reader
    simp only [spatialVisits,ite_true,true_and]
    split
    · exact root_trace _ _ _ _
    · apply Eq.symm
      apply (root_needed _ _ _ _).mp
      simpa using ‹¬ _ = true›
  · simp [spatialVisits,same]

-- The reserved all-ones recipient cannot alias a real subscriber, the entity
-- discriminator or the free word, including when the version is zero.
theorem quiet_tag (v : Nat) (bound : v < 2^47) (w : Fin 65536) :
    let word := v * 131072 + 131071
    0 < word ∧ word < 2^64 ∧ word / 131072 = v ∧ word % 131072 = 131071 ∧
      word % 131072 ≠ w.val + 2 ∧ word % 131072 ≠ 1 := by
  have := w.isLt
  dsimp
  omega

theorem recipient (needed bit : Bool) (owner reader : Fin 65536) (v : Nat) (bound : v < 2^47) :
    let word := if needed then Audience.word v (.one owner) else v * 131072 + 131071
    (word % 131072 = reader.val + 2 ∨ word % 131072 = 1 ∧ bit = true) ↔
      needed = true ∧ owner = reader := by
  cases needed
  · obtain ⟨_,_,_,_,slot,entity⟩ := quiet_tag v bound reader
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact (slot h).elim
      · exact (entity h).elim
    · rintro ⟨h,_⟩
      cases h
  · simp only [ite_true,true_and,(Audience.word_exact (.one owner) v bound).2.2.2,Audience.code]
    constructor
    · rintro (eq | ⟨impossible,_⟩)
      · exact Fin.ext (by omega)
      · omega
    · intro eq
      exact Or.inl (by rw [eq])

end Locus.Region
