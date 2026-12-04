import Std

namespace Locus

-- In a publication-free suffix, a writer can refresh a stale expected root
-- once. Preparation then counts down to a successful publication attempt.
structure Attempt where
  expected : Nat
  remaining : Nat

def Attempt.rank (root bound : Nat) (a : Attempt) : Nat :=
  if a.expected = root then a.remaining + 1 else bound + a.remaining + 2

inductive QuietStep (root bound : Nat) : Attempt → Attempt → Prop
  | prepare (expected remaining : Nat) :
      QuietStep root bound ⟨expected, remaining + 1⟩ ⟨expected, remaining⟩
  | retry (expected : Nat) (stale : expected ≠ root) :
      QuietStep root bound ⟨expected, 0⟩ ⟨root, bound⟩

theorem quiet_rank_decreases (h : QuietStep root bound a b) :
    b.rank root bound < a.rank root bound := by
  cases h with
  | prepare expected remaining =>
      simp only [Attempt.rank]
      split <;> omega
  | retry expected stale => simp [Attempt.rank, stale]

inductive QuietRun (root bound : Nat) : Nat → Attempt → Attempt → Prop
  | nil (a : Attempt) : QuietRun root bound 0 a a
  | cons (step : QuietStep root bound a b) (tail : QuietRun root bound n b c) :
      QuietRun root bound (n + 1) a c

theorem quiet_run_bounded (h : QuietRun root bound n a b) :
    n + b.rank root bound ≤ a.rank root bound := by
  induction h with
  | nil => omega
  | cons step tail ih =>
      have decrease := quiet_rank_decreases step
      omega

theorem single_writer_quiet_finite (run : Nat → Attempt)
    (steps : ∀ n, QuietStep root bound (run n) (run (n+1))) : False := by
  have rankBound : ∀ n, n + (run n).rank root bound ≤ (run 0).rank root bound := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have h := quiet_rank_decreases (steps n)
        omega
  have impossible := rankBound ((run 0).rank root bound + 1)
  omega

def poolRank (root bound : Nat) (pool : List Attempt) : Nat :=
  (pool.map (Attempt.rank root bound)).sum

inductive QuietPoolStep (root bound : Nat) : List Attempt → List Attempt → Prop
  | head (h : QuietStep root bound a b) (tail : List Attempt) :
      QuietPoolStep root bound (a::tail) (b::tail)
  | tail (head : Attempt) (h : QuietPoolStep root bound a b) :
      QuietPoolStep root bound (head::a) (head::b)

theorem pool_rank_decreases (h : QuietPoolStep root bound a b) :
    poolRank root bound b < poolRank root bound a := by
  induction h with
  | head step tail =>
      have decrease := quiet_rank_decreases step
      simp only [poolRank, List.map_cons, List.sum_cons]
      omega
  | tail head step ih =>
      simp only [poolRank, List.map_cons, List.sum_cons] at *
      omega

theorem mutation_lock_free (run : Nat → List Attempt)
    (steps : ∀ n, QuietPoolStep root bound (run n) (run (n+1))) : False := by
  have rankBound : ∀ n, n + poolRank root bound (run n) ≤ poolRank root bound (run 0) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have decrease := pool_rank_decreases (steps n)
        omega
  have impossible := rankBound (poolRank root bound (run 0) + 1)
  omega

-- Caller-driven finite enumeration: each visit consumes one remaining node.
theorem cursor_progress (remaining budget : Nat) :
    remaining - min remaining budget + min remaining budget = remaining := by omega

theorem positive_budget_progress {remaining budget : Nat}
    (hr : 0 < remaining) (hb : 0 < budget) :
    remaining - min remaining budget < remaining := by omega

end Locus
