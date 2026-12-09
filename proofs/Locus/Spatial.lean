import Locus.Lifecycle
import Locus.Delivery
import Locus.Traversal
import Locus.Permutation

namespace Locus

-- Entity keys include their incarnation. Shapes and their exact intersection
-- predicate are parameters so the same theorem serves 2D and 3D.
structure Spatial (Entity Watch Shape : Type) where
  entities : Entity → Option Shape
  regions : Watch → Shape

inductive SpatialOp (Entity Watch Shape : Type) where
  | entity (key : Entity) (shape : Option Shape)
  | region (watch : Watch) (shape : Shape)
  | activate (watch : Watch) (shape : Shape)
  | close (watch : Watch)
  | seal

def SpatialOp.cut : SpatialOp Entity Watch Shape → Cut Watch
  | .entity .. => .keep
  | .region w _ => .region w
  | .activate w _ => .activate w
  | .close w => .close w
  | .seal => .seal

def spatialApply [DecidableEq Entity] [DecidableEq Watch]
    (state : Spatial Entity Watch Shape) : SpatialOp Entity Watch Shape → Spatial Entity Watch Shape
  | .entity e shape => {state with entities := set state.entities e shape}
  | .activate w shape | .region w shape => {state with regions := set state.regions w shape}
  | .close _ | .seal => state

def Spatial.member (intersects : Shape → Shape → Bool)
    (state : Spatial Entity Watch Shape) (watch : Watch) (entity : Entity) : Bool :=
  match state.entities entity with
  | none => false
  | some shape => intersects shape (state.regions watch)

def Spatial.Census (state : Spatial Entity Watch Shape) (rows : List Entity) : Prop :=
  rows.Nodup ∧ ∀ e, e ∈ rows ↔ state.entities e ≠ none

theorem activation_initial_membership [DecidableEq Entity] [DecidableEq Watch]
    (state : Spatial Entity Watch Shape) (intersects : Shape → Shape → Bool)
    (w : Watch) (q : Shape) (e : Entity) :
    (spatialApply state (.activate w q)).member intersects w e =
      match state.entities e with | none => false | some shape => intersects shape q := by
  simp [Spatial.member,spatialApply,set]

theorem entity_census_preserved [DecidableEq Entity] [DecidableEq Watch]
    [BEq Entity] [LawfulBEq Entity]
    (state : Spatial Entity Watch Shape) (rows : List Entity) (key : Entity)
    (shape : Option Shape) (cut : Nat) (valid : state.Census rows)
    (within : cut ≤ (rows.erase key).length) :
    (spatialApply state (.entity key shape)).Census (editOrder rows key shape.isSome cut) := by
  refine ⟨live_permutation_unique rows key shape.isSome cut valid.1 within,?_⟩
  intro e
  rw [live_permutation_exact rows key shape.isSome cut valid.1 within]
  by_cases same : e = key
  · subst e
    cases shape <;> simp [spatialApply,set]
  · simpa [spatialApply,set,same] using valid.2 e

def spatialCandidates [DecidableEq Entity] [DecidableEq Watch]
    (intersects : Shape → Shape → Bool) (state : Spatial Entity Watch Shape)
    (rows : List Entity) (watch : Watch) (op : SpatialOp Entity Watch Shape) : List Entity :=
  match op with
  | .entity e _ => [e]
  | .activate w _ | .region w _ => if w = watch then rows.filter (fun e =>
      state.member intersects watch e || (spatialApply state op).member intersects watch e) else []
  | .close _ | .seal => []

theorem spatial_candidates_unique [DecidableEq Entity] [DecidableEq Watch]
    (intersects : Shape → Shape → Bool) (state : Spatial Entity Watch Shape)
    (rows : List Entity) (watch : Watch) (op : SpatialOp Entity Watch Shape)
    (census : state.Census rows) : (spatialCandidates intersects state rows watch op).Nodup := by
  cases op with
  | entity => simp [spatialCandidates]
  | activate w shape | region w shape =>
      by_cases same : w = watch
      · simp only [spatialCandidates,ite_eq_left same]
        exact List.Pairwise.filter _ census.1
      · simp [spatialCandidates,same]
  | close | «seal» => simp [spatialCandidates]

theorem spatial_delta_complete [DecidableEq Entity] [DecidableEq Watch]
    (intersects : Shape → Shape → Bool) (state : Spatial Entity Watch Shape)
    (rows : List Entity) (watch : Watch) (op : SpatialOp Entity Watch Shape)
    (census : state.Census rows)
    (changed : state.member intersects watch e ≠ (spatialApply state op).member intersects watch e) :
    e ∈ spatialCandidates intersects state rows watch op := by
  cases op with
  | entity key shape =>
      by_cases same : e = key
      · simp [spatialCandidates,same]
      · simp [spatialApply,Spatial.member,set,same] at changed
  | activate who shape | region who shape =>
      by_cases same : who = watch
      · subst who
        have present : state.entities e ≠ none := by
          intro absent
          simp [Spatial.member,spatialApply,absent] at changed
        change state.member intersects watch e ≠ (spatialApply state (.region watch shape)).member intersects watch e at changed
        have unionHit : (state.member intersects watch e ||
            (spatialApply state (.region watch shape)).member intersects watch e) = true := by
          cases a : state.member intersects watch e <;>
            cases b : (spatialApply state (.region watch shape)).member intersects watch e <;> simp_all
        simp only [spatialCandidates,↓reduceIte]
        apply List.mem_filter.mpr
        exact ⟨(census.2 e).mpr present,unionHit⟩
      · have different : watch ≠ who := Ne.symm same
        simp [Spatial.member,spatialApply,set,different] at changed
  | close | «seal» => exact False.elim (changed rfl)

theorem spatial_group_reconstructs [DecidableEq Entity] [DecidableEq Watch]
    (intersects : Shape → Shape → Bool) (state : Spatial Entity Watch Shape)
    (rows : List Entity) (watch : Watch) (op : SpatialOp Entity Watch Shape)
    (census : state.Census rows) :
    deliver (state.member intersects watch)
      (changes (spatialCandidates intersects state rows watch op)
        (state.member intersects watch) ((spatialApply state op).member intersects watch)) =
      (spatialApply state op).member intersects watch := by
  apply group_reconstructs
  intro e changed
  exact spatial_delta_complete intersects state rows watch op census changed

end Locus
