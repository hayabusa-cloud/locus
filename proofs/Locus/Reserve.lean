import Locus.Execution

namespace Locus

private theorem open_cut [DecidableEq Watch] (s : Shared Reader Watch) (c : Cut Watch)
    (openNow : OpenWatch (c.apply s) w) :
    (c = .activate w ∨ OpenWatch s w) ∧ c ≠ .close w := by
  obtain ⟨win,found,live⟩ := openNow
  cases c with
  | keep | region => exact ⟨.inr ⟨_,found,live⟩,by intro h; cases h⟩
  | activate who =>
    by_cases same : w = who
    · subst who; exact ⟨.inl rfl,by intro h; cases h⟩
    · exact ⟨.inr ⟨_,by simpa [Cut.apply,set,same] using found,live⟩,by intro h; cases h⟩
  | close who =>
    by_cases same : w = who
    · subst who
      simp [Cut.apply,set] at found
      obtain ⟨_,_,rfl⟩ := found
      contradiction
    · exact ⟨.inr ⟨_,by simpa [Cut.apply,set,same] using found,live⟩,by simp [Ne.symm same]⟩
  | «seal» =>
    obtain ⟨old,_,rfl⟩ := Option.map_eq_some_iff.mp found
    cases h : old.closed <;> simp [Window.closeAt,h] at live

section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "X" => Executable Slot Owner Reader Watch Value Op Row

omit [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch] in
theorem initial_reserved (lease : Owner → Option Watch) (slot : Slot) (value : Value) :
    Reserved lease (Machine.initial slot value : Machine Slot Owner Reader Watch Value Op) := by
  rintro w ⟨win,found,_⟩
  cases found

theorem Executable.Step.reserved {x y : X} (step : Executable.Step p bound x act y)
    (safe : x.machine.Safe p.apply) (prior : Reserved p.lease x.machine) : Reserved p.lease y.machine := by
  intro w live
  cases step with
  | invoke | read => exact prior w live
  | localWork m n _ _ _ _ _ _ windows _ keep =>
    have was : OpenWatch m.shared w := by simpa [OpenWatch,windows] using live
    obtain ⟨i,o,tag,held⟩ := prior w was
    exact ⟨i,o,tag,keep w i o was tag held⟩
  | publish m _ actor _ _ i d draft _ _ _ _ _ charge access _ _ _ _ reserve =>
    obtain ⟨origin,other⟩ := open_cut (m.commit p.apply i d (p.cut d.input).seals).shared (p.cut d.input) live
    obtain ⟨j,o,tag,held⟩ := origin.elim (fun h => (reserve w h).2) (prior w)
    have diff : j ≠ i := by
      rintro rfl
      have owner := Option.some.inj (held.symm.trans (safe.prepared j d draft).1)
      subst o
      have lane : p.lease actor = none := access.lane
      cases cut : p.cut d.input with
      | close who =>
        have kind : p.lease d.owner = some who := by simpa [cut,Rights.Publishes,Program.rights] using charge
        exact other (cut.trans (congrArg Cut.close (Option.some.inj (kind.symm.trans tag))))
      | _ =>
        have same : d.owner = actor := by simpa [cut,Rights.Publishes] using charge
        have impossible : (none : Option Watch) = some w := lane.symm.trans (same ▸ tag)
        cases impossible
    exact ⟨j,o,tag,by simpa [Machine.cut,Machine.commit,Store.commit,set,diff] using held⟩
  | passive m n _ _ _ windows owners =>
    obtain ⟨i,o,tag,held⟩ := prior w (by simpa [OpenWatch,windows] using live)
    exact ⟨i,o,tag,(owners i).trans held⟩
  | advance x who win found =>
    obtain ⟨new,current,openNow⟩ := live
    by_cases same : w = who
    · subst who
      simp [set] at current
      subst new
      exact prior w ⟨win,found,openNow⟩
    · exact prior w ⟨new,by simpa [set,same] using current,openNow⟩
  | giveBack x who win found closed i a lease owned =>
    obtain ⟨j,o,tag,held⟩ := prior w live
    have diff : j ≠ i := by
      rintro rfl
      cases Option.some.inj (held.symm.trans owned)
      cases Option.some.inj (tag.symm.trans lease)
      obtain ⟨old,was,h⟩ := live
      cases Option.some.inj (was.symm.trans found)
      simp [h] at closed
    exact ⟨j,o,tag,by simpa [Machine.reuse,Store.reuse,set,diff] using held⟩
  | release x who =>
    obtain ⟨win,found,openNow⟩ := live
    by_cases same : w = who
    · subst who; simp [set] at found
    · exact prior w ⟨win,by simpa [set,same] using found,openNow⟩

theorem executable_refusal_reserve {x y : X} (step : Executable.Step p bound x (.writer a none true) y)
    (live : OpenWatch x.machine.shared w) (tag : p.lease o = some w)
    (held : (x.machine.store.cells i).owner = some o) : (y.machine.store.cells i).owner = some o := by
  generalize label : Action.writer a (none : Option Op) true = act at step
  cases step with
  | localWork _ _ _ _ _ _ _ _ _ _ keep => exact keep w i o live tag held
  | _ => cases label

theorem executable_activation_reserve {x y : X}
    (step : Executable.Step p bound x (.writer a (some op) done) y)
    (safe : x.machine.Safe p.apply) (opening : p.cut op = .activate w) :
    ∃ j o, p.lease o = some w ∧ (x.machine.store.cells j).owner = some o ∧
      j ≠ y.machine.store.location y.machine.store.root := by
  cases step with
  | publish m _ actor _ _ i d draft _ _ _ _ _ charge access _ _ _ _ reserve =>
    obtain ⟨j,o,tag,held⟩ := (reserve w opening).2
    have ordinary : d.owner = a := by simpa [opening,Rights.Publishes] using charge
    have actual := (safe.prepared i d draft).1
    have lane : p.lease a = none := access.lane
    have diff : j ≠ i := by
      rintro rfl
      have same := (Option.some.inj (held.symm.trans actual)).trans ordinary
      simp [same,lane] at tag
    exact ⟨j,o,tag,held,by simpa [Machine.cut,Machine.commit,Store.commit,set] using diff⟩

theorem executable_reserves {x y : X} (run : Executable.Run p bound x acts y)
    (safe : x.machine.Safe p.apply) (prior : Reserved p.lease x.machine) : Reserved p.lease y.machine := by
  induction run with
  | refl => exact prior
  | next step _ ih => exact ih (executable_refines safe step).1 (step.reserved safe prior)

-- Provisioning assigns at most one charge to each watch. Physical exclusivity
-- then makes its resident address unique while the registration is open.
theorem executable_reserve_unique {x y : X} (run : Executable.Run p bound x acts y)
    (safe : x.machine.Safe p.apply) (prior : Reserved p.lease x.machine)
    (unique : ∀ a b w, p.lease a = some w → p.lease b = some w → a = b)
    (live : OpenWatch y.machine.shared w) :
    ∃ i, (∃ o, p.lease o = some w ∧ (y.machine.store.cells i).owner = some o) ∧
      ∀ j o, p.lease o = some w → (y.machine.store.cells j).owner = some o → j = i := by
  obtain ⟨i,o,tag,held⟩ := executable_reserves run safe prior w live
  refine ⟨i,⟨o,tag,held⟩,?_⟩
  intro j a kind owned
  cases unique a o w kind tag
  exact (executable_trace_refines safe run).1.physical.exclusive j i _ owned held

end
end Locus
