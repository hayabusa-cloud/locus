import Std

namespace Locus

def enter (old next : Bool) : Bool := !old && next
def exit (old next : Bool) : Bool := old && !next
def applyChange (old added removed : Bool) : Bool := (old || added) && !removed

theorem membership_reconstructs (old next : Bool) :
    applyChange old (enter old next) (exit old next) = next := by
  cases old <;> cases next <;> decide

theorem changes_disjoint (old next : Bool) :
    (enter old next && exit old next) = false := by
  cases old <;> cases next <;> decide

theorem unchanged_quiet (b : Bool) : enter b b = false ∧ exit b b = false := by
  cases b <;> decide

theorem join_incremental (e q de dq : Int) :
    (e + de) * (q + dq) - e * q = de * q + e * dq + de * dq := by
  simp only [Int.add_mul, Int.mul_add]
  omega

def replay (initial : Bool) : List Bool → Bool
  | [] => initial
  | next :: tail => replay (applyChange initial (enter initial next) (exit initial next)) tail

theorem replay_cons (initial next : Bool) (tail : List Bool) :
    replay initial (next :: tail) = replay next tail := by
  simp [replay, membership_reconstructs]

theorem replay_append (initial : Bool) (xs ys : List Bool) :
    replay initial (xs ++ ys) = replay (replay initial xs) ys := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, replay_cons]; exact ih x

end Locus
