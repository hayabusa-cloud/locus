import Locus.Authority

namespace Locus

-- none denotes the ordinary pool. Each other address is private to one seal lane.
structure Layout (Slot Owner Watch : Type) where
  entities : Nat
  watchKeys : List Watch
  distinctKeys : watchKeys.Nodup
  sealLane : Slot → Option Owner
  unique : ∀ i j a, sealLane i = some a → sealLane j = some a → i = j

def Layout.array (entities watches ordinary writers : Nat) (lane : Fin writers → Owner)
    (distinct : ∀ a b, lane a = lane b → a = b) : Layout (Fin (ordinary+writers)) Owner (Fin watches) where
  entities := entities
  watchKeys := List.finRange watches
  distinctKeys := List.nodup_finRange watches
  sealLane i := if h : i.val < ordinary then none else some (lane ⟨i.val-ordinary,by omega⟩)
  unique := by
    intro i j a left right
    split at left <;> split at right <;> try contradiction
    have eq := distinct _ _ (Option.some.inj (left.trans right.symm))
    have := congrArg Fin.val eq
    apply Fin.ext
    simp only at this
    omega

def Layout.watches (l : Layout Slot Owner Watch) := l.watchKeys.length

def Layout.Allows (l : Layout Slot Owner Watch) (actor : Owner) (cut : Cut Watch) (i : Slot) : Prop :=
  l.sealLane i = if cut.seals then some actor else none

def Layout.height (l : Layout Slot Owner Watch) := heapHeight l.entities
def Layout.nodes (l : Layout Slot Owner Watch) := 2^(l.height+1)-1

def Layout.visits [DecidableEq Watch] (l : Layout Slot Owner Watch) (w : Watch) : Cut Watch → Nat
  | .activate who | .region who => if w = who then l.nodes else 1
  | .close who => if w = who then 0 else 1
  | .seal => 0
  | .keep => 1

def Layout.versionLimit (l : Layout Slot Owner Watch) : Cut Watch → Nat
  | .close _ | .seal => 2^47-1
  | _ => 2^47-1-l.watches-1

def Cut.scans : Cut Watch → Bool
  | .close _ | .seal => false
  | _ => true

def Cut.Decoded (cut : Cut Watch) (s : Shared Reader Watch) (w : Watch) : Prop :=
  cut = .activate w ∨ (OpenWatch s w ∧ cut ≠ .close w ∧ cut ≠ .seal)

-- A failed candidate observation can see an unvalidated hazard as well as a
-- retained window. Go scans against its protected base, which may now be old.
def Machine.Obstructed (m : Machine Slot Owner Reader Watch Value Op) (base : Nat) (i : Slot) : Prop :=
  match (m.store.cells i).mark with
  | .free => False
  | .reserved => True
  | .committed v => base ≤ v ∨ (∃ r, m.shared.hazard r = some v) ∨ ∃ w, m.shared.Owes w v

abbrev Misses (Owner Slot : Type) := List (Owner × Slot)

def clearMisses [DecidableEq Owner] (a : Owner) (misses : Misses Owner Slot) :=
  misses.filter (fun pair => decide (pair.1 ≠ a))

-- Ordinary work clears the selected attempt's partial scan. A miss can keep
-- the previous samples only while spending that same attempt's preparation fuel.
inductive ScanStep [DecidableEq Owner] (l : Layout Slot Owner Watch) (a : Owner) (c : Cut Watch)
    (m : Machine Slot Owner Reader Watch Value Op) (before : Misses Owner Slot) :
    Writer → Writer → Machine Slot Owner Reader Watch Value Op → Misses Owner Slot → Prop
  | reset : ScanStep l a c m before old next n (clearMisses a before)
  | miss (i : Slot) (scanning : c.scans = true) (ordinary : l.sealLane i = none)
      (unclaimed : ∀ j, (m.store.cells j).owner ≠ some a) (observed : m.Obstructed base i) :
      ScanStep l a c m before ⟨base,.prepare (k+1)⟩ ⟨base,.prepare k⟩ m ((a,i)::before)

-- Ownership is acquired only from the operation's address class. A dedicated
-- seal address may be charged only to its lane, including during preparation.
def Layout.Claims (l : Layout Slot Owner Watch) (a : Owner) (c : Cut Watch)
    (m n : Machine Slot Owner Reader Watch Value Op) : Prop :=
  ∀ i o, (n.store.cells i).owner = some o → (m.store.cells i).owner ≠ some o →
    l.Allows a c i ∧ (c.seals = true → o = a)

end Locus
