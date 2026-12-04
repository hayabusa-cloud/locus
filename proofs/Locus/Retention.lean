import Locus.Protection

namespace Locus

structure Window where
  first : Nat
  lower : Nat
  closed : Option Nat

def Window.Needs (w : Window) (root v : Nat) : Prop :=
  max w.first w.lower ≤ v ∧ v ≤ root ∧
  (match w.closed with | none => True | some c => v ≤ c)

structure Shared (Reader Watch : Type) extends Memory Reader where
  watches : Watch → Option Window

def Shared.HistorySafe (s : Shared Reader Watch) : Prop :=
  ∀ w window, s.watches w = some window →
    ∀ v, window.Needs s.root v → s.live v = true

def Shared.Safe (s : Shared Reader Watch) : Prop :=
  s.toMemory.Safe ∧ s.HistorySafe

theorem frontier_monotone {w : Window} (advance : w.lower ≤ next)
    (needed : ({w with lower := next}).Needs root v) : w.Needs root v := by
  dsimp [Window.Needs] at needed ⊢
  exact ⟨by omega, needed.2⟩

theorem later_activation_irrelevant {w : Window}
    (later : base < w.first) (older : v < base) : ¬ w.Needs root v := by
  intro h
  have h := h.1
  omega

theorem history_publish [DecidableEq Watch] (s : Shared Reader Watch)
    (safe : s.HistorySafe) :
    ({s with root := s.root + 1, live := set s.live (s.root + 1) true}).HistorySafe := by
  intro w window registered v needed
  change window.Needs (s.root + 1) v at needed
  by_cases current : v = s.root + 1
  · simp [set, current]
  · have before : v ≤ s.root := by have h := needed.2.1; omega
    have h := safe w window registered v ⟨needed.1, before, needed.2.2⟩
    simpa [set, current] using h

theorem watch_cut [DecidableEq Watch] (s : Shared Reader Watch)
    (safe : s.Safe) (watch : Watch) :
    ({s with watches := set s.watches watch (some ⟨s.root, s.root, none⟩)}).Safe := by
  refine ⟨safe.1, ?_⟩
  intro w window registered v needed
  by_cases same : w = watch
  · subst w
    have eq : window = ⟨s.root, s.root, none⟩ := by simpa [set] using registered.symm
    subst window
    have eq : v = s.root := by
      have lo : max s.root s.root ≤ v := needed.1
      have hi : v ≤ s.root := needed.2.1
      omega
    subst v
    exact safe.1.1
  · exact safe.2 w window (by simpa [set, same] using registered) v needed

theorem history_advance [DecidableEq Watch] (s : Shared Reader Watch)
    (safe : s.Safe) (registered : s.watches watch = some window)
    (advance : window.lower ≤ next) :
    ({s with watches := set s.watches watch (some {window with lower := next})}).Safe := by
  refine ⟨safe.1, ?_⟩
  intro w found hf v needed
  by_cases same : w = watch
  · subst w
    have eq : found = {window with lower := next} := by simpa [set] using hf.symm
    subst found
    exact safe.2 watch window registered v (frontier_monotone advance needed)
  · exact safe.2 w found (by simpa [set, same] using hf) v needed

theorem history_cancel [DecidableEq Watch] (s : Shared Reader Watch)
    (safe : s.Safe) (watch : Watch) :
    ({s with watches := set s.watches watch none}).Safe := by
  refine ⟨safe.1, ?_⟩
  intro w window registered v needed
  by_cases same : w = watch
  · subst w; simp [set] at registered
  · exact safe.2 w window (by simpa [set, same] using registered) v needed

theorem history_close [DecidableEq Watch] (s : Shared Reader Watch)
    (safe : s.Safe) (registered : s.watches watch = some window)
    (openWindow : window.closed = none) :
    ({s with watches := set s.watches watch (some {window with closed := some s.root})}).Safe := by
  refine ⟨safe.1, ?_⟩
  intro w found hf v needed
  by_cases same : w = watch
  · subst w
    have eq : found = {window with closed := some s.root} := by simpa [set] using hf.symm
    subst found
    apply safe.2 watch window registered v
    exact ⟨needed.1, needed.2.1, by simp [openWindow]⟩
  · exact safe.2 w found (by simpa [set, same] using hf) v needed

theorem joint_reclaim [DecidableEq Reader] (s : Shared Reader Watch)
    (safe : s.Safe) (older : v < s.root)
    (readers : ∀ r, s.view r ≠ some v)
    (history : ∀ w window, s.watches w = some window → ¬window.Needs s.root v) :
    ({s with live := set s.live v false}).Safe := by
  refine ⟨machine_invariant safe.1 (.reclaim s.toMemory v older readers), ?_⟩
  intro w window registered t needed
  have different : t ≠ v := by
    intro eq; subst t; exact history w window registered needed
  simpa [set, different] using safe.2 w window registered t needed

theorem joint_publish [DecidableEq Reader] [DecidableEq Watch]
    (s : Shared Reader Watch) (safe : s.Safe) :
    ({s with root := s.root + 1, live := set s.live (s.root + 1) true}).Safe :=
  ⟨machine_invariant safe.1 (.publish s.toMemory (s.root+1) (by omega)),
   history_publish s safe.2⟩

end Locus
