import Locus.Protection

namespace Locus

inductive Mark where
  | free
  | reserved
  | committed (version : Nat)
  deriving DecidableEq

structure Cell (Owner Value : Type) where
  mark : Mark
  payload : Option (Nat × Value)
  owner : Option Owner

-- Value/location/live are ghost maps. Only cells and the root token exist in Go.
structure Store (Slot Owner Value : Type) where
  root : Nat
  live : Nat → Bool
  location : Nat → Slot
  value : Nat → Value
  cells : Slot → Cell Owner Value

def Store.Resident (s : Store Slot Owner Value) (v : Nat) : Prop :=
  (s.cells (s.location v)).payload = some (v, s.value v) ∧
  (s.cells (s.location v)).owner = none ∧
  ((s.cells (s.location v)).mark = .committed v ∨
    (v = s.root ∧ (s.cells (s.location v)).mark = .reserved))

structure Store.Safe (s : Store Slot Owner Value) : Prop where
  current : s.live s.root = true
  past : ∀ v, s.live v = true → v ≤ s.root
  resident : ∀ v, s.live v = true → s.Resident v
  committed : ∀ i v, (s.cells i).mark = .committed v →
    s.live v = true ∧ s.location v = i
  privateMark : ∀ i owner, (s.cells i).owner = some owner →
    (s.cells i).mark = .reserved
  exclusive : ∀ i j owner, (s.cells i).owner = some owner →
    (s.cells j).owner = some owner → i = j
  reservation : ∀ i, (s.cells i).mark = .reserved →
    (∃ owner, (s.cells i).owner = some owner) ∨ s.location s.root = i

theorem resident_unique {s : Store Slot Owner Value} (safe : s.Safe)
    (ha : s.live a = true) (hb : s.live b = true)
    (same : s.location a = s.location b) : a = b := by
  have left := (safe.resident a ha).1
  have right := (safe.resident b hb).1
  rw [same, right] at left
  exact (Prod.mk.inj (Option.some.inj left)).1.symm

theorem private_not_live {s : Store Slot Owner Value} (safe : s.Safe)
    (owned : (s.cells i).owner = some owner) (live : s.live v = true) :
    s.location v ≠ i := by
  intro same
  have none := (safe.resident v live).2.1
  rw [same, owned] at none
  contradiction

-- Claim/abort modifies one physical slot. Any previous incarnation at that
-- address ceases to be resident; the scan proof supplies its lack of readers.
def Store.reuse [DecidableEq Slot] (s : Store Slot Owner Value)
    (i : Slot) (cell : Cell Owner Value) : Store Slot Owner Value :=
  {s with live := fun v => if s.location v = i then false else s.live v,
          cells := set s.cells i cell}

theorem reuse_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (notRoot : s.location s.root ≠ i)
    (unpublished : ∀ v, cell.mark ≠ .committed v)
    (privateMark : ∀ owner, cell.owner = some owner → cell.mark = .reserved)
    (exclusive : ∀ j owner, j ≠ i → cell.owner = some owner →
      (s.cells j).owner ≠ some owner)
    (reservation : cell.mark = .reserved → ∃ owner, cell.owner = some owner) :
    (s.reuse i cell).Safe := by
  constructor
  · simpa [Store.reuse, notRoot] using safe.current
  · intro v live
    have old : s.live v = true := by
      have h : s.location v ≠ i ∧ s.live v = true := by simpa [Store.reuse] using live
      exact h.2
    exact safe.past v old
  · intro v live
    have different : s.location v ≠ i := by
      intro same; simp [Store.reuse, same] at live
    have old : s.live v = true := by simpa [Store.reuse, different] using live
    simpa [Store.Resident, Store.reuse, set, different] using safe.resident v old
  · intro j v marked
    by_cases same : j = i
    · subst j
      exact False.elim (unpublished v (by simpa [Store.reuse, set] using marked))
    · have old := safe.committed j v (by simpa [Store.reuse, set, same] using marked)
      constructor
      · simpa [Store.reuse, old.2, same] using old.1
      · exact old.2
  · intro j owner held
    by_cases same : j = i
    · subst j
      simpa [Store.reuse, set] using privateMark owner (by simpa [Store.reuse, set] using held)
    · simpa [Store.reuse, set, same] using
        safe.privateMark j owner (by simpa [Store.reuse, set, same] using held)
  · intro j k owner hj hk
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · exact ki.symm
      · exact False.elim (exclusive k owner ki
          (by simpa [Store.reuse, set] using hj)
          (by simpa [Store.reuse, set, ki] using hk))
    · by_cases ki : k = i
      · subst k
        exact False.elim (exclusive j owner ji
          (by simpa [Store.reuse, set] using hk)
          (by simpa [Store.reuse, set, ji] using hj))
      · exact safe.exclusive j k owner
          (by simpa [Store.reuse, set, ji] using hj)
          (by simpa [Store.reuse, set, ki] using hk)
  · intro j marked
    by_cases same : j = i
    · subst j
      exact Or.inl (by simpa [Store.reuse,set] using reservation (by simpa [Store.reuse,set] using marked))
    · rcases safe.reservation j (by simpa [Store.reuse,set,same] using marked) with owned | root
      · exact Or.inl (by simpa [Store.reuse,set,same] using owned)
      · exact Or.inr root

def Store.prepare [DecidableEq Slot] (s : Store Slot Owner Value)
    (i : Slot) (version : Nat) (value : Value) : Store Slot Owner Value :=
  {s with cells := set s.cells i {s.cells i with payload := some (version, value)}}

theorem prepare_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (owned : (s.cells i).owner = some owner) :
    (s.prepare i v value).Safe := by
  constructor
  · exact safe.current
  · exact safe.past
  · intro t live
    have different := private_not_live safe owned live
    simpa [Store.Resident, Store.prepare, set, different] using safe.resident t live
  · intro j t marked
    have unchanged : ((s.prepare i v value).cells j).mark = (s.cells j).mark := by
      by_cases h : j = i <;> simp [Store.prepare, set, h]
    exact safe.committed j t (by simpa [unchanged] using marked)
  · intro j a held
    have own : ((s.prepare i v value).cells j).owner = (s.cells j).owner := by
      by_cases h : j = i <;> simp [Store.prepare, set, h]
    have mark : ((s.prepare i v value).cells j).mark = (s.cells j).mark := by
      by_cases h : j = i <;> simp [Store.prepare, set, h]
    simpa [mark] using safe.privateMark j a (by simpa [own] using held)
  · intro j k a hj hk
    apply safe.exclusive j k a
    · by_cases h : j = i <;> simpa [Store.prepare, set, h] using hj
    · by_cases h : k = i <;> simpa [Store.prepare, set, h] using hk
  · intro j marked
    have oldMark : (s.cells j).mark = .reserved := by
      by_cases same : j = i <;> simpa [Store.prepare,set,same] using marked
    rcases safe.reservation j oldMark with own | root
    · left
      by_cases same : j = i <;> simpa [Store.prepare,set,same] using own
    · exact Or.inr root

def Store.finalize [DecidableEq Slot] (s : Store Slot Owner Value) (v : Nat) : Store Slot Owner Value :=
  {s with cells := set s.cells (s.location v) {s.cells (s.location v) with mark := .committed v}}

theorem finalize_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (live : s.live v = true) : (s.finalize v).Safe := by
  constructor
  · exact safe.current
  · exact safe.past
  · intro t ht
    by_cases same : s.location t = s.location v
    · have equal := resident_unique safe ht live same
      subst t
      have old := safe.resident v live
      exact ⟨by simpa [Store.finalize, set] using old.1,
        by simpa [Store.finalize, set] using old.2.1,
        Or.inl (by simp [Store.finalize, set])⟩
    · simpa [Store.Resident, Store.finalize, set, same] using safe.resident t ht
  · intro i t marked
    by_cases same : i = s.location v
    · subst i
      have equal : v = t := by simpa [Store.finalize, set] using marked
      subst t
      exact ⟨live, rfl⟩
    · exact safe.committed i t (by simpa [Store.finalize, set, same] using marked)
  · intro i owner held
    by_cases same : i = s.location v
    · subst i
      have none := (safe.resident v live).2.1
      simp [Store.finalize, set, none] at held
    · simpa [Store.finalize, set, same] using
        safe.privateMark i owner (by simpa [Store.finalize, set, same] using held)
  · intro i j owner hi hj
    apply safe.exclusive i j owner
    · by_cases h : i = s.location v <;> simpa [Store.finalize, set, h] using hi
    · by_cases h : j = s.location v <;> simpa [Store.finalize, set, h] using hj
  · intro i marked
    by_cases same : i = s.location v
    · subst i; simp [Store.finalize,set] at marked
    · rcases safe.reservation i (by simpa [Store.finalize,set,same] using marked) with own | root
      · exact Or.inl (by simpa [Store.finalize,set,same] using own)
      · exact Or.inr root

def Store.commit [DecidableEq Slot] (s : Store Slot Owner Value)
    (i : Slot) (value : Value) : Store Slot Owner Value :=
  {root := s.root + 1, live := set s.live (s.root + 1) true,
   location := set s.location (s.root + 1) i,
   value := set s.value (s.root + 1) value,
   cells := set s.cells i {s.cells i with owner := none}}

theorem commit_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (owned : (s.cells i).owner = some owner)
    (prepared : (s.cells i).payload = some (s.root + 1, value))
    (finalized : (s.cells (s.location s.root)).mark = .committed s.root) :
    (s.commit i value).Safe := by
  have privateMark := safe.privateMark i owner owned
  constructor
  · simp [Store.commit, set]
  · intro v live
    by_cases newest : v = s.root + 1
    · simp [Store.commit, newest]
    · have old := safe.past v (by simpa [Store.commit, set, newest] using live)
      change v ≤ s.root + 1
      omega
  · intro v live
    by_cases newest : v = s.root + 1
    · subst v
      exact ⟨by simpa [Store.commit, set] using prepared,
        by simp [Store.commit, set], Or.inr ⟨rfl, by simpa [Store.commit, set] using privateMark⟩⟩
    · have oldLive : s.live v = true := by simpa [Store.commit, set, newest] using live
      have different := private_not_live safe owned oldLive
      have old := safe.resident v oldLive
      have committed : (s.cells (s.location v)).mark = .committed v := by
        rcases old.2.2 with done | ⟨atRoot, _⟩
        · exact done
        · simpa [atRoot] using finalized
      exact ⟨by simpa [Store.commit, set, newest, different] using old.1,
        by simpa [Store.commit, set, newest, different] using old.2.1,
        Or.inl (by simpa [Store.commit, set, newest, different] using committed)⟩
  · intro j v marked
    have oldMark : (s.cells j).mark = .committed v := by
      by_cases h : j = i <;> simpa [Store.commit, set, h] using marked
    have old := safe.committed j v oldMark
    have bound := safe.past v old.1
    have newest : v ≠ s.root + 1 := by omega
    exact ⟨by simpa [Store.commit, set, newest] using old.1,
      by simpa [Store.commit, set, newest] using old.2⟩
  · intro j a held
    by_cases same : j = i
    · subst j; simp [Store.commit, set] at held
    · simpa [Store.commit, set, same] using
        safe.privateMark j a (by simpa [Store.commit, set, same] using held)
  · intro j k a hj hk
    have ji : j ≠ i := by intro eq; subst j; simp [Store.commit, set] at hj
    have ki : k ≠ i := by intro eq; subst k; simp [Store.commit, set] at hk
    exact safe.exclusive j k a
      (by simpa [Store.commit, set, ji] using hj)
      (by simpa [Store.commit, set, ki] using hk)
  · intro j marked
    by_cases same : j = i
    · subst j; right; simp [Store.commit,set]
    · have oldMark : (s.cells j).mark = .reserved := by simpa [Store.commit,set,same] using marked
      rcases safe.reservation j oldMark with own | root
      · exact Or.inl (by simpa [Store.commit,set,same] using own)
      · rw [←root,finalized] at oldMark
        contradiction

theorem live_avoids_free {s : Store Slot Owner Value} (safe : s.Safe)
    (free : (s.cells i).mark = .free) (live : s.live v = true) : s.location v ≠ i := by
  intro same
  have mark := (safe.resident v live).2.2
  rcases mark with done | ⟨_, pending⟩ <;> simp_all

theorem reuse_private_live [DecidableEq Slot] {s : Store Slot Owner Value}
    (unused : ∀ v, s.live v = true → s.location v ≠ i) :
    (s.reuse i cell).live = s.live := by
  funext v
  cases hv : s.live v with
  | false => simp [Store.reuse, hv]
  | true => simp [Store.reuse, hv, unused v hv]

theorem reuse_retired_live [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (marked : (s.cells i).mark = .committed old) :
    (s.reuse i cell).live = set s.live old false := by
  have oldLive := safe.committed i old marked
  funext v
  by_cases same : v = old
  · subst v; simp [Store.reuse, set, oldLive.2]
  · cases hv : s.live v with
    | false => simp [Store.reuse, set, same, hv]
    | true =>
        have different : s.location v ≠ i := by
          intro eq
          exact same (resident_unique safe hv oldLive.1 (eq.trans oldLive.2.symm))
        simp [Store.reuse, set, same, different]

theorem reserve_free_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (free : (s.cells i).mark = .free)
    (available : ∀ j, (s.cells j).owner ≠ some owner) :
    (s.reuse i ⟨.reserved, (s.cells i).payload, some owner⟩).Safe := by
  apply reuse_safe safe (live_avoids_free safe free safe.current)
  · intro v; simp
  · intro a held; rfl
  · intro j a different held
    have same : owner = a := Option.some.inj held
    subst a
    exact available j
  · intro marked; exact ⟨owner,rfl⟩

theorem reserve_retired_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (marked : (s.cells i).mark = .committed v) (older : v < s.root)
    (available : ∀ j, (s.cells j).owner ≠ some owner) :
    (s.reuse i ⟨.reserved, (s.cells i).payload, some owner⟩).Safe := by
  have located := safe.committed i v marked
  have notRoot : s.location s.root ≠ i := by
    intro same
    have eq := resident_unique safe safe.current located.1 (same.trans located.2.symm)
    omega
  apply reuse_safe safe notRoot
  · intro t; simp
  · intro a held; rfl
  · intro j a different held
    have same : owner = a := Option.some.inj held
    subst a
    exact available j
  · intro reserved; exact ⟨owner,rfl⟩

theorem abort_safe [DecidableEq Slot] {s : Store Slot Owner Value}
    (safe : s.Safe) (owned : (s.cells i).owner = some owner) :
    (s.reuse i ⟨.free, (s.cells i).payload, none⟩).Safe := by
  apply reuse_safe safe (private_not_live safe owned safe.current)
  · intro v; simp
  · intro a held; cases held
  · intro j a different held; cases held
  · intro marked; cases marked

def Store.initial [DecidableEq Slot] (slot : Slot) (value : Value) : Store Slot Owner Value :=
  {root := 1, live := set (fun _ => false) 1 true,
   location := fun _ => slot, value := fun _ => value,
   cells := fun i => if i = slot then ⟨.committed 1, some (1,value), none⟩
                    else ⟨.free, none, none⟩}

theorem initial_store_safe [DecidableEq Slot] (slot : Slot) (value : Value) :
    (Store.initial (Owner := Owner) slot value).Safe := by
  constructor
  · simp [Store.initial, set]
  · intro v live
    have eq : v = 1 := by simpa [Store.initial, set] using live
    simp [Store.initial, eq]
  · intro v live
    have eq : v = 1 := by simpa [Store.initial, set] using live
    subst v
    simp [Store.Resident, Store.initial]
  · intro i v marked
    by_cases same : i = slot
    · subst i
      have eq : v = 1 := by simpa [Store.initial] using marked.symm
      simp [Store.initial, set, eq]
    · simp [Store.initial, same] at marked
  · intro i a owned
    by_cases same : i = slot <;> simp [Store.initial, same] at owned
  · intro i j a owned other
    by_cases same : i = slot <;> simp [Store.initial, same] at owned
  · intro i marked
    by_cases same : i = slot <;> simp [Store.initial,same] at marked

-- The live-version map is injective into the provisioned physical arena.
theorem resident_count_bounded {s : Store (Fin capacity) Owner Value}
    (safe : s.Safe) (versions : List Nat) (unique : versions.Nodup)
    (live : ∀ v ∈ versions, s.live v = true) : versions.length ≤ capacity := by
  have mapped : (versions.map s.location).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem ?_ unique
    intro a b ha hb different equal
    exact different (resident_unique safe (live a ha) (live b hb) equal)
  have bound := mapped.length_le_of_subset
    (l₂ := List.finRange capacity) (by intro i hi; exact List.mem_finRange i)
  simpa using bound

end Locus
