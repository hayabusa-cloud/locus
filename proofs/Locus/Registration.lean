import Locus.Receipt

namespace Locus

theorem array_watch_count (entities watches ordinary writers : Nat) (lane : Fin writers → Owner)
    (distinct : ∀ a b, lane a = lane b → a = b) :
    (Layout.array entities watches ordinary writers lane distinct).watches = watches := by
  simp [Layout.watches,Layout.array]

section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "X" => Executable Slot Owner Reader Watch Value Op Row

theorem executable_selection {x y : X} (step : Executable.Step p bound x (.invoke a c) y) :
    p.Selects x.machine.shared x.writers x.calls c := by
  cases step with | invoke => assumption

private theorem opening_key {x y : X} (step : Executable.Step p bound x act y)
    (pub : act.publication = some op) (opens : p.cut op = .activate w) : w ∈ p.layout.watchKeys := by
  cases step with
  | publish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opening =>
    cases pub
    exact (opening w opens).1
  | _ => cases pub

private theorem registration_step {x y : X} (step : Executable.Step p bound x act y)
    (prior : ∀ w, Registered x.machine.shared w → w ∈ p.layout.watchKeys) :
    ∀ w, Registered y.machine.shared w → w ∈ p.layout.watchKeys := by
  rintro w ⟨win,live⟩
  cases old : x.machine.shared.watches w with
  | some prev => exact prior w ⟨prev,old⟩
  | none =>
    obtain ⟨_,pub,_,opens,_⟩ := executable_activation step old live
    exact opening_key step pub opens

-- A closed watch continues to occupy its slot until the owner drains or cancels.
theorem executable_watch_capacity {y : X} (run : Executable.Run p bound (.initial slot seed lanes) acts y)
    (keys : List Watch) (distinct : keys.Nodup) (live : ∀ w ∈ keys, Registered y.machine.shared w) :
    keys.length ≤ p.layout.watches := by
  have transport {x z : X} {trace : List (Action Owner Watch Op Row)} (r : Executable.Run p bound x trace z)
      (prior : ∀ w, Registered x.machine.shared w → w ∈ p.layout.watchKeys) :
      ∀ w, Registered z.machine.shared w → w ∈ p.layout.watchKeys := by
    induction r with
    | refl => exact prior
    | next step _ ih => exact ih (registration_step step prior)
  apply distinct.length_le_of_subset
  intro w member
  exact transport run (by rintro _ ⟨_,h⟩; cases h) w (live w member)

-- A writer can hold a stale draft across a seal. It cannot hold a draft for
-- the new sealed head in the CAS phase.
private def Prepared (root : Nat) (sealed : Bool) (pool : List (Owner × Writer)) :=
  ∀ a w, (a,w) ∈ pool → w.expected ≤ root ∧ (w.phase = .publish → w.expected = root → sealed = false)

private theorem prepared_replace (prior : Prepared root sealed (front ++ (a,old)::back))
    (selected : next.expected ≤ root ∧ (next.phase = .publish → next.expected = root → sealed = false)) :
    Prepared root sealed (front ++ (a,next)::back) := by
  intro o w member
  rcases List.mem_append.mp member with pre | suffix
  · exact prior _ _ (List.mem_append_left _ pre)
  rcases List.mem_cons.mp suffix with same | tail
  · cases same; exact selected
  · exact prior _ _ (List.mem_append_right _ (.tail _ tail))

private theorem prepared_step {x y : X} (step : Executable.Step p bound x act y)
    (prior : Prepared x.machine.store.root x.machine.sealed x.writers) :
    Prepared y.machine.store.root y.machine.sealed y.writers := by
  cases step with
  | invoke => exact prepared_replace prior ⟨Nat.le_refl _,by intro h; cases h⟩
  | @localWork old next m n book a front back calls ctrl phys windows access keep misses after claims scan outcome staged =>
    have root : n.store.root = m.store.root := by cases phys <;> rfl
    have sealedEq : n.sealed = m.sealed := by cases phys <;> rfl
    change Prepared n.store.root n.sealed _
    rw [root,sealedEq]
    apply prepared_replace prior
    have was := (prior a old (List.mem_append_right front (.head back))).1
    constructor
    · cases ctrl <;> first | exact Nat.le_refl _ | exact was
    · intro publication matched
      cases next with
      | mk expected phase =>
        change phase = .publish at publication
        subst phase
        obtain ⟨_,_,_,_,_,_,_,_,_,guard⟩ := staged
        exact sealedEq.symm.trans (guard (matched.trans root.symm)).openHead
  | publish m _ a front back =>
    change Prepared (m.store.root+1) _ _
    apply prepared_replace (old := ⟨m.store.root,.publish⟩)
    · intro o w member
      have before : w.expected ≤ m.store.root := (prior o w member).1
      exact ⟨Nat.le_succ_of_le before,fun _ eq => False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le before)) eq)⟩
    · exact ⟨Nat.le_succ _,by intro h; cases h⟩
  | passive _ _ _ _ phys => cases phys <;> exact prior
  | _ => exact prior

theorem executable_sealed_writer {y : X} (run : Executable.Run p bound (.initial slot seed lanes) acts y)
    (closed : y.machine.sealed = true) (member : (a,⟨base,.publish⟩) ∈ y.writers) :
    base < y.machine.store.root := by
  have transport {x z : X} {trace : List (Action Owner Watch Op Row)} (r : Executable.Run p bound x trace z)
      (prior : Prepared x.machine.store.root x.machine.sealed x.writers) :
      Prepared z.machine.store.root z.machine.sealed z.writers := by
    induction r with
    | refl => exact prior
    | next step _ ih => exact ih (prepared_step step prior)
  have inv := transport run (by
    intro o w mem
    obtain ⟨_,_,pair⟩ := List.mem_map.mp mem
    cases pair; exact ⟨Nat.le_refl _,by intro h; cases h⟩)
  obtain ⟨before,openHead⟩ := inv a _ member
  exact Nat.lt_of_le_of_ne before (fun eq => Bool.noConfusion (closed.symm.trans (openHead rfl eq)))

-- This postcondition holds for every nonpublishing return of a repeat Close.
theorem executable_repeat_close_clear {x y : X}
    (step : Executable.Step p bound x (.writer a none true) y)
    (request : (x.calls a).cut = .close w) (live : x.machine.shared.watches w = some win)
    (closed : win.closed = some cut) :
    y.machine.shared.watches w = some win ∧
      (∀ i o, p.lease o = some w → (y.machine.store.cells i).owner ≠ some o) := by
  generalize label : Action.writer a none true = act at step
  cases step with
  | localWork m n book actor front back ctrl physical windows access keep claims scan outcome staged pins cleanup =>
    obtain ⟨same,_,done⟩ := Action.writer.inj label
    subst actor
    have returned : ∀ ph : Phase, true = ph.done → ph = .returned := by
      intro ph; cases ph <;> simp [Phase.done]
    have kept := (congrFun windows w).trans live
    exact ⟨kept,cleanup (returned _ done) w win request kept (by simp [closed])⟩
  | _ => cases label

end
end Locus
