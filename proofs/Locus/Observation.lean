import Locus.Relation

namespace Locus

-- An open group holds its returned rows and its pending rows. A version with
-- no events still has an open group until the reader finishes checking it.
structure Prefix (Event : Type) where
  complete : List (List Event)
  active : Option (List Event × List Event)
  later : List (List Event)

def Prefix.emitted (p : Prefix Event) : List Event :=
  p.complete.flatten ++ p.active.elim [] Prod.fst

def Prefix.pending (p : Prefix Event) : List Event := p.active.elim [] Prod.snd

def Prefix.unreturned (p : Prefix Event) : List Event := p.pending ++ p.later.flatten

def Prefix.history (p : Prefix Event) : List (List Event) :=
  p.complete ++ match p.active with
    | none => p.later
    | some (sent, owed) => (sent ++ owed) :: p.later

theorem change_prefix_complete (p : Prefix Event) :
    p.emitted ++ p.unreturned = p.history.flatten := by
  rcases p with ⟨past, _ | ⟨sent, owed⟩, later⟩ <;>
    simp [Prefix.emitted, Prefix.unreturned, Prefix.pending, Prefix.history,
      List.flatten_append, List.append_assoc]

theorem Prefix.complete_prefix (p : Prefix Event) : p.complete <+: p.history :=
  ⟨_, rfl⟩

-- Finishing represents completion of the traversal, which may still have
-- work to do after returning the last row.
inductive Prefix.Step : Prefix Event → Prefix Event → Prop where
  | next : Step ⟨past, none, group :: future⟩ ⟨past, some ([], group), future⟩
  | emit : Step ⟨past, some (sent, event :: owed), future⟩
      ⟨past, some (sent ++ [event], owed), future⟩
  | finish : Step ⟨past, some (sent, []), future⟩ ⟨past ++ [sent], none, future⟩

theorem Prefix.Step.history_eq {p q : Prefix Event} (step : p.Step q) :
    q.history = p.history := by
  cases step <;> simp [Prefix.history, List.append_assoc]

theorem Prefix.Step.output_eq {p q : Prefix Event} (step : p.Step q) :
    q.emitted = p.emitted ++ p.pending.take 1 := by
  cases step <;> simp [Prefix.emitted, Prefix.pending, List.flatten_append, List.append_assoc]

theorem Prefix.Step.frontier {p q : Prefix Event} (step : p.Step q) :
    q.complete.length = p.complete.length + (if q.active.isNone then 1 else 0) := by
  cases step <;> simp

theorem Prefix.at_end (past : List (List Event)) (q : Prefix Event) :
    ¬ Prefix.Step ⟨past, none, []⟩ q := by
  intro step
  cases step

-- A closure marker has no synthetic entity transitions. Cancellation discards
-- precisely the unreturned suffix, including a partly emitted group.
theorem terminal_exact (p : Prefix Event) (currentDone : p.pending = [])
    (noLater : p.later = []) : p.emitted = p.history.flatten := by
  have h := change_prefix_complete p
  simpa [Prefix.unreturned, currentDone, noLater] using h

theorem cancellation_prefix (p : Prefix Event) :
    ∃ abandoned, p.history.flatten = p.emitted ++ abandoned :=
  ⟨p.unreturned, (change_prefix_complete p).symm⟩

end Locus
