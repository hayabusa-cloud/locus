namespace Locus.Frames

abbrev Address := Fin 4
abbrev Cells (α : Type) := Address → Option (Nat × α)
abbrev History (α : Type) := Nat → Option α

def headWord (v : Nat) (i : Address) (marker sealed : Bool) : Nat :=
  v * 65536 + i.val + (if marker then 32768 else 0) + (if sealed then 2^63 else 0)

theorem head_decodes (v : Nat) (bound : v < 2^47) (i : Address) (marker sealed : Bool) :
    let w := headWord v i marker sealed
    w % 4 = i.val ∧ w % 2^63 / 65536 = v ∧
    w / 32768 % 2 = marker.toNat ∧ w / 2^63 = sealed.toNat := by
  have small := i.isLt
  cases marker <;> cases sealed <;> simp [headWord, Bool.toNat] <;> omega

structure Head where
  version : Nat
  address : Address
  payloadVersion : Nat

inductive Publications (start : Head) : Head → Prop where
  | initial : Publications start start
  | close : Publications start h → Publications start {h with version := h.version + 1}
  | publish : Publications start h → (a : Address) →
      Publications start ⟨h.version + 1, a, h.version + 1⟩

-- Closing keeps the payload. Every material publication creates a newer one.
theorem payload_interval {first last : Head} (run : Publications first last) :
    first.version ≤ last.version ∧
      ((last.address = first.address ∧ last.payloadVersion = first.payloadVersion) ∨
       (first.version < last.payloadVersion ∧ last.payloadVersion ≤ last.version)) := by
  induction run with
  | initial => exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩
  | close _ ih =>
    exact ⟨Nat.le_succ_of_le ih.1,
      ih.2.imp id fun ⟨fresh, issued⟩ => ⟨fresh, Nat.le_succ_of_le issued⟩⟩
  | publish _ _ ih =>
    have fresh := Nat.lt_succ_of_le ih.1
    exact ⟨Nat.le_of_lt fresh, .inr ⟨fresh, Nat.le_refl _⟩⟩

theorem later_address {base later : Head} (run : Publications base later) :
    base.version ≤ later.version ∧
      (base.address ≠ later.address → base.version < later.payloadVersion) := by
  obtain ⟨ordered, same | fresh⟩ := payload_interval run
  · exact ⟨ordered, fun different => (different same.1.symm).elim⟩
  · exact ⟨ordered, fun _ => fresh.1⟩

-- The reference history has an entry exactly when a version produced a frame.
-- Every retained payload decodes faithfully, and every owed material entry exists.
structure Represents (cells : Cells α) (history : History α) (owes : Nat → Prop) : Prop where
  sound : ∀ i v x, cells i = some (v, x) → history v = some x
  complete : ∀ v x, owes v → history v = some x → ∃ i, cells i = some (v, x)

-- Several watches can owe the same payload. Each distinct material version
-- they still need must occur among the four physical tags.
theorem retained_bound (rep : Represents cells history owes) (versions : List Nat)
    (distinct : versions.Nodup)
    (owed : ∀ v ∈ versions, owes v ∧ ∃ x, history v = some x) :
    versions.length ≤ 4 := by
  let tag := fun i : Address => (cells i).map Prod.fst
  have covered : versions ⊆ (List.finRange 4).filterMap tag := by
    intro v member
    obtain ⟨needed, x, material⟩ := owed v member
    obtain ⟨i, stored⟩ := rep.complete v x needed material
    exact List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [tag, stored]⟩
  exact Nat.le_trans (distinct.length_le_of_subset covered)
    (by simpa using List.length_filterMap_le tag (List.finRange 4))

def replaceAt [DecidableEq ι] (f : ι → β) (i : ι) (value : β) (j : ι) : β :=
  if j = i then value else f j

theorem publish {cells : Cells α} {history : History α}
    (rep : Represents cells history owes) (dst : Address) (v : Nat) (x : α)
    (fresh : history v = none)
    (available : ∀ u y, cells dst = some (u, y) → ¬ owes u)
    (prior : ∀ u, next u → u ≠ v → owes u) :
    Represents (replaceAt cells dst (some (v, x))) (replaceAt history v (some x)) next := by
  constructor
  · intro i u y stored
    by_cases same : i = dst
    · subst i
      simp [replaceAt] at stored
      obtain ⟨rfl, rfl⟩ := stored
      simp [replaceAt]
    · have old := rep.sound i u y (by simpa [replaceAt, same] using stored)
      have ne : u ≠ v := by intro eq; subst u; simp_all
      simpa [replaceAt, ne] using old
  · intro u y needed lookup
    by_cases eq : u = v
    · subst u
      simp [replaceAt] at lookup
      subst y
      exact ⟨dst, by simp [replaceAt]⟩
    · have needed' := prior u needed eq
      obtain ⟨i, stored⟩ := rep.complete u y needed' (by simpa [replaceAt, eq] using lookup)
      have other : i ≠ dst := by intro same; subst i; exact available u y stored needed'
      exact ⟨i, by simpa [replaceAt, other] using stored⟩

-- An individual or global close adds no material entry. Tightening the reader's
-- interval preserves every entry it can still request, including older snapshots.
theorem close (rep : Represents cells history owes) (narrow : ∀ v, next v → owes v) :
    Represents cells history next :=
  ⟨rep.sound, fun v x needed => rep.complete v x (narrow v needed)⟩

theorem silent_iff_absent (rep : Represents cells history owes) (needed : owes v) :
    history v = none ↔ ∀ i x, cells i ≠ some (v, x) := by
  constructor
  · intro silent i x found
    have := rep.sound i v x found
    simp_all
  · intro missing
    cases entry : history v with
    | none => rfl
    | some x =>
      obtain ⟨i, found⟩ := rep.complete v x needed entry
      exact False.elim (missing i x found)

-- A snapshot pins its address even if closes publish more versions at that address.
theorem pinned_payload (cells : Cells α) (pinned : Address → Prop)
    (pin : pinned address) (available : ¬ pinned dst) :
    replaceAt cells dst payload address = cells address := by
  have different : address ≠ dst := by intro same; subst address; exact available pin
  simp [replaceAt, different]

end Locus.Frames
