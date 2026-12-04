import Locus.Observation
import Locus.Protection

namespace Locus

structure Event (Entity : Type) where
  entity : Entity
  present : Bool
  deriving DecidableEq

def transition (entity : Entity) (old next : Entity → Bool) : Option (Event Entity) :=
  if old entity = next entity then none else some ⟨entity,next entity⟩

def changes (rows : List Entity) (old next : Entity → Bool) : List (Event Entity) :=
  rows.filterMap (fun e => transition e old next)

theorem changes_cons (e : Entity) (rows : List Entity) (old next : Entity → Bool) :
    changes (e::rows) old next =
      if old e = next e then changes rows old next else ⟨e,next e⟩ :: changes rows old next := by
  by_cases same : old e = next e <;> simp [changes,transition,same]

def deliver [DecidableEq Entity] (membership : Entity → Bool) : List (Event Entity) → Entity → Bool
  | [] => membership
  | event::tail => deliver (set membership event.entity event.present) tail

theorem deliver_append [DecidableEq Entity] (membership : Entity → Bool)
    (first rest : List (Event Entity)) :
    deliver membership (first++rest) = deliver (deliver membership first) rest := by
  induction first generalizing membership with
  | nil => rfl
  | cons e tail ih => exact ih _

theorem transition_sound (rows : List Entity) (old next : Entity → Bool)
    (member : event ∈ changes rows old next) :
    event.entity ∈ rows ∧ old event.entity ≠ next event.entity ∧ event.present = next event.entity := by
  obtain ⟨e,found,equal⟩ := List.mem_filterMap.mp member
  unfold transition at equal
  split at equal
  · cases equal
  · cases equal
    exact ⟨found,by assumption,rfl⟩

theorem transitions_unique (rows : List Entity) (old next : Entity → Bool)
    (unique : rows.Nodup) :
    ((changes rows old next).map Event.entity).Nodup := by
  have projection : (changes rows old next).map Event.entity =
      rows.filter (fun e => old e != next e) := by
    clear unique
    induction rows with
    | nil => rfl
    | cons e tail ih =>
        by_cases same : old e = next e <;> simp [changes_cons,same,ih]
  rw [projection]
  exact List.Pairwise.filter _ unique

theorem deliver_changes_at [DecidableEq Entity]
    (rows : List Entity) (old next initial : Entity → Bool) (e : Entity) :
    deliver initial (changes rows old next) e =
      if e ∈ rows ∧ old e ≠ next e then next e else initial e := by
  induction rows generalizing initial with
  | nil => simp [changes,deliver]
  | cons x xs ih =>
      by_cases same : old x = next x
      · by_cases target : e = x
        · subst e
          simp [changes_cons,same,ih]
        · simp [changes_cons,same,ih,List.mem_cons,target]
      · by_cases target : e = x
        · subst e
          simp [changes_cons,same,deliver,ih,set]
        · simp [changes_cons,same,deliver,ih,set,target]

theorem group_reconstructs [DecidableEq Entity]
    (rows : List Entity) (old next : Entity → Bool)
    (complete : ∀ e, old e ≠ next e → e ∈ rows) :
    deliver old (changes rows old next) = next := by
  funext e
  rw [deliver_changes_at]
  by_cases same : old e = next e
  · simp [same]
  · simp [same,complete e same]

-- Each commit may visit entities in a different order. The index finds every
-- match, and each entity appears once. Splitting the results across output
-- buffers preserves both properties.
inductive Delivery : (Entity → Bool) → List (List (Event Entity)) → (Entity → Bool) → Prop
  | refl (membership) : Delivery membership [] membership
  | commit (rows : List Entity) (old next final : Entity → Bool)
      (unique : rows.Nodup) (complete : ∀ e, old e ≠ next e → e ∈ rows)
      (tail : Delivery next groups final) :
      Delivery old (changes rows old next :: groups) final

theorem history_reconstructs [DecidableEq Entity]
    {initial final : Entity → Bool} {groups : List (List (Event Entity))}
    (history : Delivery initial groups final) : deliver initial groups.flatten = final := by
  induction history with
  | refl => rfl
  | commit rows old next final unique complete tail ih =>
      rw [List.flatten_cons,deliver_append,group_reconstructs rows old next complete]
      exact ih

theorem streamed_membership_reconstructs [DecidableEq Entity]
    (state : Prefix (Event Entity)) (history : Delivery initial state.history final)
    (groupDone : state.pending = []) (closed : state.later = []) :
    deliver initial state.emitted = final := by
  rw [terminal_exact state groupDone closed]
  exact history_reconstructs history

theorem partial_delivery_exact [DecidableEq Entity]
    (state : Prefix (Event Entity)) (history : Delivery initial state.history final) :
    deliver (deliver initial state.emitted) state.unreturned = final := by
  rw [←deliver_append,change_prefix_complete]
  exact history_reconstructs history

-- A close commit is a boundary, not an empty-world mutation. The history
-- before the cut remains owed, and later commits cannot enter that prefix.
theorem close_cut_exact (groups : List (List (Event Entity))) (cut : Nat) :
    (groups.take cut).flatten ++ (groups.drop cut).flatten = groups.flatten := by
  rw [←List.flatten_append,List.take_append_drop]

theorem close_has_no_exits (rows : List Entity) (membership : Entity → Bool) :
    changes rows membership membership = [] := by
  simp [changes,transition]

theorem cancel_abandons_suffix (state : Prefix (Event Entity)) :
    ∃ discarded, state.emitted ++ discarded = state.history.flatten :=
  ⟨state.unreturned,change_prefix_complete state⟩

end Locus
