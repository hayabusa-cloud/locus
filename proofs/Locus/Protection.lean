import Std

namespace Locus

-- Tokens identify versions, never bare reusable addresses.
structure Memory (Reader : Type) where
  root : Nat
  live : Nat → Bool
  hazard : Reader → Option Nat
  view : Reader → Option Nat

def Memory.Safe (m : Memory Reader) : Prop :=
  m.live m.root = true ∧ ∀ r v, m.view r = some v →
    m.hazard r = some v ∧ m.live v = true

def set [DecidableEq α] (f : α → β) (key : α) (value : β) : α → β :=
  fun x => if x = key then value else f x

@[simp] theorem set_same [DecidableEq α] (f : α → β) (k : α) (v : β) :
    set f k v k = v := by simp [set]

@[simp] theorem set_other [DecidableEq α] (f : α → β) (k x : α) (v : β)
    (h : x ≠ k) : set f k v x = f x := by simp [set, h]

inductive Memory.Step [DecidableEq Reader] : Memory Reader → Memory Reader → Prop
  | forget (m : Memory Reader) (r : Reader) :
      Step m {m with view := set m.view r none}
  | announce (m : Memory Reader) (r : Reader) (v : Nat) (h : m.view r = none) :
      Step m {m with hazard := set m.hazard r (some v)}
  | validate (m : Memory Reader) (r : Reader) (h : m.hazard r = some m.root) :
      Step m {m with view := set m.view r (some m.root)}
  | release (m : Memory Reader) (r : Reader) :
      Step m {m with hazard := set m.hazard r none, view := set m.view r none}
  | publish (m : Memory Reader) (v : Nat) (h : m.root < v) :
      Step m {m with root := v, live := set m.live v true}
  | reclaim (m : Memory Reader) (v : Nat) (older : v < m.root)
      (clear : ∀ r, m.view r ≠ some v) :
      Step m {m with live := set m.live v false}

theorem machine_invariant [DecidableEq Reader]
    {m n : Memory Reader} (safe : m.Safe) (step : m.Step n) : n.Safe := by
  rcases safe with ⟨rootLive, pins⟩
  cases step with
  | forget r =>
      refine ⟨rootLive, ?_⟩
      intro q t h
      by_cases same : q = r
      · subst q; simp [set] at h
      · exact pins q t (by simpa [set, same] using h)
  | announce r v empty =>
      refine ⟨rootLive, ?_⟩
      intro q t h
      by_cases same : q = r
      · subst q; simp [empty] at h
      · exact ⟨by simpa [set, same] using (pins q t h).1, (pins q t h).2⟩
  | validate r hazard =>
      refine ⟨rootLive, ?_⟩
      intro q t h
      by_cases same : q = r
      · subst q
        have eq : m.root = t := by simpa [set] using h
        subst t; exact ⟨hazard, rootLive⟩
      · exact pins q t (by simpa [set, same] using h)
  | release r =>
      refine ⟨rootLive, ?_⟩
      intro q t h
      by_cases same : q = r
      · subst q; simp [set] at h
      · simpa [set, same] using pins q t (by simpa [set, same] using h)
  | publish v newer =>
      refine ⟨by simp [set], ?_⟩
      intro q t h
      refine ⟨(pins q t h).1, ?_⟩
      by_cases same : t = v
      · simp [set, same]
      · simpa [set, same] using (pins q t h).2
  | reclaim v older clear =>
      refine ⟨?_, ?_⟩
      · have ne : m.root ≠ v := by omega
        simpa [set, ne] using rootLive
      · intro q t h
        have hp := pins q t h
        have ne : t ≠ v := by
          intro eq; subst t; exact clear q h
        exact ⟨hp.1, by simpa [set, ne] using hp.2⟩

theorem snapshot_coherent {m : Memory Reader} (safe : m.Safe)
    (h : m.view r = some v) : m.live v = true := (safe.2 r v h).2

theorem protected_not_reclaimable {m : Memory Reader} (safe : m.Safe)
    (h : m.view r = some v) : ¬ (∀ q, m.hazard q ≠ some v) := by
  intro clear
  exact clear r (safe.2 r v h).1

end Locus
