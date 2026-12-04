import Std

namespace Locus

structure View (State : Type) where
  version : Nat
  value : State

structure Candidate (State Op : Type) where
  base : View State
  input : Op
  value : State

def publish (current : View State) (candidate : Candidate State Op) : View State :=
  if current.version = candidate.base.version then
    ⟨current.version+1, candidate.value⟩
  else current

-- The immutable history binds a version to exactly one value. Candidate
-- preparation and source loads must preserve this correspondence.
theorem publication_refines (apply : State → Op → State)
    (history : Nat → State) (current : View State) (c : Candidate State Op)
    (rootCorresponds : current.value = history current.version)
    (baseCorresponds : c.base.value = history c.base.version)
    (prepared : c.value = apply c.base.value c.input) :
    (publish current c).value =
      if current.version = c.base.version then apply current.value c.input else current.value := by
  by_cases equal : current.version = c.base.version
  · have values : current.value = c.base.value := by
      rw [rootCorresponds, baseCorresponds, equal]
    simp [publish, equal, prepared, values]
  · simp [publish, equal]

theorem failed_publication_unchanged (current : View State) (c : Candidate State Op)
    (changed : current.version ≠ c.base.version) : publish current c = current := by
  simp [publish, changed]

theorem publication_fresh (current : View State) (c : Candidate State Op)
    (matched : current.version = c.base.version) :
    current.version < (publish current c).version := by
  simp [publish, matched]

-- A finalized root can be replaced. Finalization has no designated owner.
structure Publication where
  root : Nat
  pending : Option Nat

def Publication.Valid (p : Publication) : Prop :=
  ∀ v, p.pending = some v → v = p.root

def Publication.finalize (p : Publication) : Publication := {p with pending := none}
def Publication.next (p : Publication) : Publication := ⟨p.root+1, some (p.root+1)⟩

theorem finalization_finishes (p : Publication) : p.finalize.pending = none := rfl

theorem finalization_preserves (p : Publication) : p.finalize.Valid := by
  intro v h; simp [Publication.finalize] at h

theorem pending_is_current (p : Publication) : p.next.Valid := by
  intro v h
  simpa [Publication.next] using h.symm

-- Fold over successful publications; failed CAS attempts leave this sequence
-- unchanged. The sequence supplies the sequential specification history.
def replayOps (apply : State → Op → State) (initial : State) (ops : List Op) : State :=
  ops.foldl apply initial

theorem replay_ops_append (apply : State → Op → State) (initial : State)
    (earlier suffix : List Op) :
    replayOps apply initial (earlier ++ suffix) =
      replayOps apply (replayOps apply initial earlier) suffix := by
  exact List.foldl_append

structure LogState (State Op : Type) where
  history : List Op
  value : State

def LogState.Valid (apply : State → Op → State) (initial : State)
    (s : LogState State Op) : Prop := s.value = replayOps apply initial s.history

def commitPrepared (apply : State → Op → State) (initial : State)
    (s : LogState State Op) (base : List Op) (input : Op) : LogState State Op :=
  if s.history.length = base.length then
    ⟨s.history ++ [input], apply (replayOps apply initial base) input⟩
  else s

theorem history_linearizable (apply : State → Op → State) (initial : State)
    (s : LogState State Op) (base : List Op) (input : Op)
    (valid : s.Valid apply initial)
    (observed : ∃ suffix, s.history = base ++ suffix) :
    (commitPrepared apply initial s base input).Valid apply initial := by
  obtain ⟨suffix, earlier⟩ := observed
  by_cases matched : s.history.length = base.length
  · have empty : suffix = [] := by
      have lengths := congrArg List.length earlier
      simp only [List.length_append] at lengths
      have zero : suffix.length = 0 := by omega
      cases suffix with
      | nil => rfl
      | cons head tail => simp at zero
    have same : s.history = base := by simpa [empty] using earlier
    simp [commitPrepared, LogState.Valid, replayOps, List.foldl_append, same]
  · simpa [commitPrepared, matched] using valid

theorem real_time_order {invokeA commitA returnA invokeB commitB returnB : Nat}
    (insideA : invokeA ≤ commitA ∧ commitA ≤ returnA)
    (insideB : invokeB ≤ commitB ∧ commitB ≤ returnB)
    (precedes : returnA < invokeB) : commitA < commitB := by omega

end Locus
