import Locus.Execution

namespace Locus

-- One space per machine. The successful Insert CAS supplies the birth version.
abbrev EntityID := Nat × Nat

def SpatialOp.Admitted (next : Nat) (frame : Indexed EntityID Watch Shape) :
    SpatialOp EntityID Watch Shape → Prop
  | .entity e none => frame.state.entities e ≠ none
  | .entity e (some shape) =>
      match frame.state.entities e with
      | some old => old ≠ shape
      | none => e.2 = next ∧ ∀ other, other.1 = e.1 → frame.state.entities other = none
  | .region w shape => frame.state.regions w ≠ shape
  | _ => True

inductive SpatialCall (Watch Shape : Type) where
  | insert (shape : Shape)
  | replace (id : EntityID) (shape : Shape)
  | remove (id : EntityID)
  | region (w : Watch) (shape : Shape)
  | watch (w : Watch) (shape : Shape)
  | close (w : Watch)
  | seal

def SpatialCall.request : SpatialCall Watch Shape →
    Request Watch (Indexed EntityID Watch Shape) (SpatialOp EntityID Watch Shape)
  | .insert shape => ⟨.keep,fun f op => ∃ e, f.state.entities e = none ∧ op = .entity e (some shape)⟩
  | .replace e shape => ⟨.keep,fun f op => f.state.entities e ≠ none ∧ op = .entity e (some shape)⟩
  | .remove e => ⟨.keep,fun _ op => op = .entity e none⟩
  | .region w shape => ⟨.region w,fun _ op => op = .region w shape⟩
  | .watch w shape => ⟨.activate w,fun _ op => op = .activate w shape⟩
  | .close w => ⟨.close w,fun _ op => op = .close w⟩
  | .seal => ⟨.seal,fun _ op => op = .seal⟩

def spatialProgram [DecidableEq Watch] (layout : Layout Slot Owner Watch) (lease : Owner → Option Watch)
    (hit : Shape → Shape → Bool) (place : Placement EntityID Watch Shape) (g : Geometry Shape) :
    Program Slot Owner Watch (Indexed EntityID Watch Shape) (SpatialOp EntityID Watch Shape) (Event EntityID) where
  layout := layout
  apply := indexedApply place
  cut := SpatialOp.cut
  rows := spatialRows hit
  visits := spatialVisits g layout.height hit
  lease := lease
  admit v f op := op.Admitted v f ∧ match op with
    | .entity e _ => e.1 < layout.entities
    | _ => True
  invocable req := ∃ c : SpatialCall Watch Shape, req = c.request

-- A newly visible generation occupies a previously vacant slot. Its birth
-- version and slot exclusion both follow from the successful operation.
private theorem live_origin [DecidableEq Watch] (f : Indexed EntityID Watch Shape)
    (op : SpatialOp EntityID Watch Shape) (legal : op.Admitted next f)
    (live : (spatialApply f.state op).entities e ≠ none) :
    f.state.entities e ≠ none ∨ (e.2 = next ∧ ∀ other, other.1 = e.1 →
      (spatialApply f.state op).entities other ≠ none → other = e) := by
  by_cases was : f.state.entities e = none
  · right
    cases op with
    | entity k shape =>
      by_cases same : e = k
      · subst k
        cases shape with
        | none => simp [spatialApply,set] at live
        | some q =>
          obtain ⟨birth,vacant⟩ : e.2 = next ∧ ∀ k, k.1 = e.1 → f.state.entities k = none := by
            simpa [SpatialOp.Admitted,was] using legal
          refine ⟨birth,?_⟩
          intro k slot present
          by_cases eq : k = e
          · exact eq
          · exact False.elim (present (by simpa [spatialApply,set,eq] using vacant k slot))
      · simp [spatialApply,set,same,was] at live
    | _ => exact False.elim (live was)
  · exact .inl was

section
variable {Slot Owner Reader Watch Shape : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {layout : Layout Slot Owner Watch} {lease : Owner → Option Watch} {hit : Shape → Shape → Bool} {place : Placement EntityID Watch Shape}
variable {g : Geometry Shape}
local notation "P" => spatialProgram layout lease hit place g
local notation "X" => Executable Slot Owner Reader Watch (Indexed EntityID Watch Shape)
  (SpatialOp EntityID Watch Shape) (Event EntityID)

private theorem executable_live_origin {x y : X} (safe : x.machine.Safe (indexedApply place))
    (step : Executable.Step P bound x act y) (live : y.machine.observe.state.entities e ≠ none) :
    x.machine.observe.state.entities e ≠ none ∨
      (e.2 = x.machine.store.root+1 ∧ ∀ k, k.1 = e.1 → y.machine.observe.state.entities k ≠ none → k = e) := by
  have obs := (executable_refines safe step).2.1
  cases pub : act.publication with
  | none =>
    have same : y.machine.observe = x.machine.observe := by simpa [pub,applyOutput] using obs
    exact .inl (same ▸ live)
  | some op =>
    obtain ⟨a,b,rfl⟩ : ∃ a b, act = .writer a (some op) b := by cases act <;> simp_all [Action.publication]
    have frame : y.machine.observe.state = spatialApply x.machine.observe.state op :=
      (congrArg Indexed.state obs).trans (indexed_apply_state place _ _)
    rw [frame] at live ⊢
    exact live_origin _ _ (executable_admitted step).2.1 live

-- At most one generation per slot is visible, and every live birth version
-- is within the published history. The empty spatial state satisfies both.
def Generations (root : Nat) (frame : Indexed EntityID Watch Shape) : Prop :=
  (∀ e, frame.state.entities e ≠ none → e.2 ≤ root) ∧
    ∀ e k, frame.state.entities e ≠ none → frame.state.entities k ≠ none → e.1 = k.1 → e = k

theorem executable_generations {x y : X} (run : Executable.Run P bound x acts y)
    (safe : x.machine.Safe (indexedApply place)) (initial : Generations x.machine.store.root x.machine.observe) :
    Generations y.machine.store.root y.machine.observe := by
  induction run with
  | refl => exact initial
  | @next _ act _ _ _ step _ ih =>
    apply ih (executable_refines safe step).1
    have root := executable_root_change step
    constructor
    · intro e live
      rcases executable_live_origin safe step live with old | ⟨fresh,_⟩
      · have h := initial.1 e old; split at root <;> omega
      · cases pub : act.publication with
        | none =>
          have obs := (executable_refines safe step).2.1
          simp only [pub,applyOutput] at obs
          rw [obs] at live
          have h := initial.1 e live
          simp only [pub] at root
          omega
        | some op => simp [pub] at root; omega
    · intro e k live resident same
      rcases executable_live_origin safe step live with old | ⟨_,only⟩
      · rcases executable_live_origin safe step resident with prior | ⟨_,only⟩
        · exact initial.2 e k old prior same
        · exact only e same live
      · exact (only k same.symm resident).symm

theorem executable_retired_absent {x y : X} (run : Executable.Run P bound x acts y)
    (safe : x.machine.Safe (indexedApply place)) (past : e.2 ≤ x.machine.store.root)
    (missing : x.machine.observe.state.entities e = none) : y.machine.observe.state.entities e = none := by
  induction run with
  | refl => exact missing
  | next step _ ih =>
    have root := executable_root_change step
    apply ih (executable_refines safe step).1 (by split at root <;> omega)
    apply Classical.byContradiction
    intro present
    rcases executable_live_origin safe step present with old | ⟨fresh,_⟩
    · exact old missing
    · omega

theorem executable_removal_retires {x y z : X} (safe : x.machine.Safe (indexedApply place))
    (gens : Generations x.machine.store.root x.machine.observe)
    (remove : Executable.Step P bound x (.writer a (some (.entity e none)) done) y)
    (later : Executable.Run P bound y acts z) : z.machine.observe.state.entities e = none := by
  have old : x.machine.observe.state.entities e ≠ none := (executable_admitted remove).2.1
  have birth := gens.1 e old
  have root := executable_root_change remove
  have frame := (executable_refines safe remove).2.1
  apply executable_retired_absent later (executable_refines safe remove).1
  · change y.machine.store.root = x.machine.store.root + 1 at root
    omega
  · change y.machine.observe = indexedApply place x.machine.observe (.entity e none) at frame
    simp [frame,indexed_apply_state,spatialApply,set]

end
end Locus
