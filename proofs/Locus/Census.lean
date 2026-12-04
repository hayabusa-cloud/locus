import Locus.Spatial

namespace Locus

-- The row list is part of the immutable frame, not an oracle supplied for
-- every reached state. Placement abstracts the bounded key-order search.
structure Indexed (Entity Watch Shape : Type) where
  state : Spatial Entity Watch Shape
  rows : List Entity

def Placement (Entity Watch Shape : Type) :=
  Spatial Entity Watch Shape → (rows : List Entity) → Entity → Fin (rows.length+1)

def Indexed.Valid (frame : Indexed Entity Watch Shape) : Prop :=
  frame.state.Census frame.rows

def indexedApply [DecidableEq Entity] [DecidableEq Watch] [BEq Entity]
    (place : Placement Entity Watch Shape) (frame : Indexed Entity Watch Shape)
    (op : SpatialOp Entity Watch Shape) : Indexed Entity Watch Shape :=
  let state := spatialApply frame.state op
  match op with
  | .entity key shape =>
      ⟨state,editOrder frame.rows key shape.isSome (place state (frame.rows.erase key) key).val⟩
  | .region .. | .activate .. | .close _ | .seal => ⟨state,frame.rows⟩

theorem indexed_apply_valid [DecidableEq Entity] [DecidableEq Watch]
    [BEq Entity] [LawfulBEq Entity]
    (place : Placement Entity Watch Shape) (frame : Indexed Entity Watch Shape)
    (op : SpatialOp Entity Watch Shape) (valid : frame.Valid) :
    (indexedApply place frame op).Valid := by
  cases op with
  | entity key shape =>
      exact entity_census_preserved frame.state frame.rows key shape _ valid
        (by have := (place (spatialApply frame.state (.entity key shape))
              (frame.rows.erase key) key).isLt; omega)
  | region | activate | close | «seal» => exact valid

theorem indexed_apply_state [DecidableEq Entity] [DecidableEq Watch] [BEq Entity]
    (place : Placement Entity Watch Shape) (frame : Indexed Entity Watch Shape)
    (op : SpatialOp Entity Watch Shape) :
    (indexedApply place frame op).state = spatialApply frame.state op := by
  cases op <;> rfl

theorem indexed_fold_valid [DecidableEq Entity] [DecidableEq Watch]
    [BEq Entity] [LawfulBEq Entity]
    (place : Placement Entity Watch Shape) (frame : Indexed Entity Watch Shape)
    (outputs : List (Option (SpatialOp Entity Watch Shape))) (valid : frame.Valid) :
    (outputs.foldl (applyOutput (indexedApply place)) frame).Valid := by
  induction outputs generalizing frame with
  | nil => exact valid
  | cons output rest ih =>
      cases output with
      | none => exact ih frame valid
      | some op => exact ih _ (indexed_apply_valid place frame op valid)

def indexedGroups [DecidableEq Entity] [DecidableEq Watch] [BEq Entity]
    (intersects : Shape → Shape → Bool) (place : Placement Entity Watch Shape)
    (watch : Watch) (frame : Indexed Entity Watch Shape) :
    List (Option (SpatialOp Entity Watch Shape)) → List (List (Event Entity))
  | [] => []
  | none::rest => indexedGroups intersects place watch frame rest
  | some op::rest =>
      changes (spatialCandidates intersects frame.state frame.rows watch op)
        (frame.state.member intersects watch) ((spatialApply frame.state op).member intersects watch) ::
      indexedGroups intersects place watch (indexedApply place frame op) rest

theorem indexed_history_delivery [DecidableEq Entity] [DecidableEq Watch]
    [BEq Entity] [LawfulBEq Entity]
    (intersects : Shape → Shape → Bool) (place : Placement Entity Watch Shape)
    (watch : Watch) (frame : Indexed Entity Watch Shape)
    (outputs : List (Option (SpatialOp Entity Watch Shape))) (valid : frame.Valid) :
    Delivery (frame.state.member intersects watch) (indexedGroups intersects place watch frame outputs)
      ((outputs.foldl (applyOutput (indexedApply place)) frame).state.member intersects watch) := by
  induction outputs generalizing frame with
  | nil => exact .refl _
  | cons output rest ih =>
      cases output with
      | none => exact ih frame valid
      | some op =>
          have tail := ih _ (indexed_apply_valid place frame op valid)
          rw [indexed_apply_state] at tail
          exact .commit _ _ _ _
            (spatial_candidates_unique intersects frame.state frame.rows watch op valid)
            (fun _ h => spatial_delta_complete intersects frame.state frame.rows watch op valid h) tail

-- Starting with a valid list of live entities, each publication preserves that
-- list's agreement with the frame. The trace also identifies the retained
-- data and the events produced by each commit.
theorem indexed_source_reconstructs [DecidableEq Slot] [DecidableEq Reader]
    [DecidableEq Entity] [DecidableEq Watch] [BEq Entity] [LawfulBEq Entity]
    {m n : Machine Slot Owner Reader Watch (Indexed Entity Watch Shape) (SpatialOp Entity Watch Shape)}
    (intersects : Shape → Shape → Bool) (place : Placement Entity Watch Shape) (watch : Watch)
    (safe : m.Safe (indexedApply place)) (valid : m.observe.Valid)
    (run : Machine.Run (indexedApply place) m outputs n) :
    n.Safe (indexedApply place) ∧ n.observe.Valid ∧
      deliver (m.observe.state.member intersects watch)
        (indexedGroups intersects place watch m.observe outputs).flatten =
          n.observe.state.member intersects watch := by
  have refinement := source_trace_refines safe run
  refine ⟨refinement.1,?_,?_⟩
  · rw [refinement.2]
    exact indexed_fold_valid place m.observe outputs valid
  · rw [refinement.2]
    exact history_reconstructs (indexed_history_delivery intersects place watch m.observe outputs valid)

end Locus
