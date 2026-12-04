import Locus.Machine

namespace Locus

def Window.closeAt (window : Window) (cut : Nat) : Window :=
  match window.closed with
  | none => {window with closed := some cut}
  | some _ => window

theorem closed_window_needs {window : Window} (needed : (window.closeAt cut).Needs root v) :
    window.Needs root v := by
  cases closed : window.closed <;> simp_all [Window.closeAt,Window.Needs]

inductive Cut (Watch : Type) where
  | keep
  | region (watch : Watch)
  | activate (watch : Watch)
  | close (watch : Watch)
  | seal

def Cut.seals : Cut Watch → Bool
  | .seal => true
  | _ => false

def Cut.Enabled (cut : Cut Watch) (s : Shared Reader Watch) : Prop :=
  match cut with
  | .keep => True
  | .activate w => s.watches w = none
  | .region w | .close w => ∃ window, s.watches w = some window ∧ window.closed = none
  | .seal => True

def Cut.apply [DecidableEq Watch] (cut : Cut Watch) (s : Shared Reader Watch) : Shared Reader Watch :=
  match cut with
  | .keep | .region _ => s
  | .activate w => {s with watches := set s.watches w (some ⟨s.root,s.root,none⟩)}
  | .close w =>
      {s with watches := set s.watches w ((s.watches w).map fun window => {window with closed := some s.root})}
  | .seal => {s with watches := fun w => (s.watches w).map (·.closeAt s.root)}

theorem cut_memory [DecidableEq Watch] (cut : Cut Watch) (s : Shared Reader Watch) :
    (cut.apply s).toMemory = s.toMemory := by cases cut <;> rfl

theorem cut_safe [DecidableEq Watch] (cut : Cut Watch) (s : Shared Reader Watch)
    (safe : s.Safe) (enabled : cut.Enabled s) : (cut.apply s).Safe := by
  cases cut with
  | keep | region => exact safe
  | activate w => exact watch_cut s safe w
  | close w =>
      obtain ⟨window,found,openWindow⟩ := enabled
      simpa [Cut.apply,found] using history_close s safe found openWindow
  | «seal» =>
      refine ⟨safe.1,?_⟩
      intro w window found v needed
      obtain ⟨old,present,equal⟩ := Option.map_eq_some_iff.mp found
      subst window
      exact safe.2 w old present v (closed_window_needs needed)

theorem cut_old_history [DecidableEq Reader] [DecidableEq Watch]
    (cut : Cut Watch) (s : Shared Reader Watch) (enabled : cut.Enabled s)
    (older : v < s.root) (clear : ¬s.Owes w v) : ¬(cut.apply s).Owes w v := by
  cases cut with
  | keep | region => exact clear
  | activate who => exact old_history_not_created (.activate s who enabled) older clear
  | close who =>
      obtain ⟨window,found,openWindow⟩ := enabled
      simpa [Cut.apply,found] using
        old_history_not_created (.close s who window found openWindow) older clear
  | «seal» =>
      intro ⟨window,found,needed⟩
      obtain ⟨old,present,equal⟩ := Option.map_eq_some_iff.mp found
      subst window
      exact clear ⟨old,present,closed_window_needs needed⟩

theorem cut_scans [DecidableEq Reader] [DecidableEq Watch]
    (cut : Cut Watch) (s : Shared Reader Watch) (enabled : cut.Enabled s)
    {hs : HazardScan Reader} {ws : HistoryScan Watch}
    (hazards : hs.Valid s.toMemory) (history : ws.Valid s) :
    hs.Valid (cut.apply s).toMemory ∧ ws.Valid (cut.apply s) := by
  refine ⟨by simpa [cut_memory] using hazards,history.1,?_,?_⟩
  · cases cut <;> exact history.2.1
  · intro w checked
    exact cut_old_history cut s enabled (by have := history.1; have := history.2.1; omega)
      (history.2.2 w checked)

def Machine.cut [DecidableEq Watch] (m : Machine Slot Owner Reader Watch Value Op) (cut : Cut Watch) :=
  {m with shared := cut.apply m.shared}

@[simp] theorem machine_cut_root [DecidableEq Watch] (m : Machine Slot Owner Reader Watch Value Op)
    (cut : Cut Watch) : (m.cut cut).shared.root = m.shared.root := by cases cut <;> rfl

theorem machine_cut_safe [DecidableEq Watch] {m : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (enabled : cut.Enabled m.shared) : (m.cut cut).Safe apply := by
  refine ⟨safe.physical,cut_safe cut m.shared safe.readers enabled,?_,?_,safe.prepared⟩
  · cases cut <;> exact safe.root
  · cases cut <;> exact safe.live

-- Only publication can create a window or establish its close cut. A client
-- can borrow a root, consume frames, or return a lease after its cut.
inductive Client.Step [DecidableEq Reader] [DecidableEq Watch] :
    Shared Reader Watch → Shared Reader Watch → Prop
  | access (s : Shared Reader Watch) (m : Memory Reader) (step : Memory.Step s.toMemory m)
      (live : m.live = s.live) (root : m.root = s.root) :
      Step s {s with toMemory := m}
  | advance (s : Shared Reader Watch) (w : Watch) (window : Window)
      (found : s.watches w = some window) (needed : window.Needs s.root window.lower)
      (nonterminal : window.closed ≠ some window.lower) :
      Step s {s with watches := set s.watches w (some {window with lower := window.lower + 1})}
  | release (s : Shared Reader Watch) (w : Watch) (window : Window)
      (found : s.watches w = some window) (closed : window.closed.isSome) :
      Step s {s with watches := set s.watches w none}

theorem client_projects [DecidableEq Reader] [DecidableEq Watch]
    {s t : Shared Reader Watch} (step : Client.Step s t) :
    Shared.Step s t ∧ t.root = s.root ∧ t.live = s.live := by
  cases step with
  | access m step live root => exact ⟨.memory _ m step live root,root,live⟩
  | advance w window found needed nonterminal => exact ⟨.advance _ w window _ found (by omega),rfl,rfl⟩
  | release w window found closed => exact ⟨.cancel _ w,rfl,rfl⟩

theorem client_window_origin [DecidableEq Reader] [DecidableEq Watch]
    {s t : Shared Reader Watch} (step : Client.Step s t) (found : t.watches w = some win) :
    ∃ old, s.watches w = some old ∧ old.first = win.first ∧ old.closed = win.closed := by
  cases step with
  | access => exact ⟨win,found,rfl,rfl⟩
  | advance who old prior needed nonterminal =>
      by_cases same : w = who
      · subst who
        have eq : {old with lower := old.lower + 1} = win := by simpa [set] using found
        subst win
        exact ⟨old,prior,rfl,rfl⟩
      · exact ⟨win,by simpa [set,same] using found,rfl,rfl⟩
  | release who old prior closed =>
      by_cases same : w = who
      · simp [set,same] at found
      · exact ⟨win,by simpa [set,same] using found,rfl,rfl⟩

theorem cut_enabled_commit [DecidableEq Slot] (cut : Cut Watch)
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op) :
    cut.Enabled (m.commit apply i d sealing).shared ↔ cut.Enabled m.shared := by
  cases cut <;> rfl

-- Each publishing constructor is one atomic publication, including its ghost window
-- change. There is no state at which another actor can interleave between
-- the physical CAS and that change. Source preparation initializes the raw
-- frontier before CAS; this model step linearizes the abstract registration.
inductive Lifecycle.Step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) (classify : Op → Cut Watch) : Machine Slot Owner Reader Watch Value Op → Option Op →
      Machine Slot Owner Reader Watch Value Op → Prop
  | localWork (step : Machine.Step apply m none n) (windows : n.shared.watches = m.shared.watches) :
      Step apply classify m none n
  | client (m) (step : Client.Step m.shared next) :
      Step apply classify m none {m with shared := next}
  | publish (m) (i : Slot) (d : Draft Owner Op)
      (draft : m.drafts i = some d) (openHead : m.sealed = false)
      (matched : d.base = m.store.root)
      (finalized : (m.store.cells (m.store.location m.store.root)).mark = .committed m.store.root)
      (enabled : (classify d.input).Enabled m.shared) :
      Step apply classify m (some d.input)
        ((m.commit apply i d (classify d.input).seals).cut (classify d.input))

theorem lifecycle_enabled [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (step : Lifecycle.Step apply classify m out n) (published : out = some op) :
    (classify op).Enabled m.shared := by
  cases step with
  | localWork | client => cases published
  | publish _ i d draft openHead matched finalized enabled =>
      cases Option.some.inj published
      exact enabled

theorem lifecycle_step_refines [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (step : Lifecycle.Step apply classify m output n) :
    n.Safe apply ∧ n.observe = applyOutput apply m.observe output := by
  cases step with
  | localWork step windows => exact go_refines_machine safe step
  | client _ step =>
      obtain ⟨physical,root,live⟩ := client_projects step
      exact go_refines_machine safe (.client _ _ physical root live)
  | publish _ i d draft openHead matched finalized enabled =>
      let cut := classify d.input
      have one := go_refines_machine safe
        (.publish m i d draft cut.seals openHead matched finalized)
      have next : cut.Enabled (m.commit apply i d cut.seals).shared := by
        exact (cut_enabled_commit cut m i d).mpr enabled
      exact ⟨machine_cut_safe one.1 next,one.2⟩

theorem lifecycle_scans_survive [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (step : Lifecycle.Step apply classify m output n)
    {hs : HazardScan Reader} {ws : HistoryScan Watch}
    (hazards : hs.Valid m.shared.toMemory) (history : ws.Valid m.shared) :
    hs.Valid n.shared.toMemory ∧ ws.Valid n.shared := by
  cases step with
  | localWork step windows => exact machine_scans_survive step hazards history
  | client _ step =>
      obtain ⟨physical,root,live⟩ := client_projects step
      exact machine_scans_survive (apply := apply) (Machine.Step.client _ _ physical root live) hazards history
  | publish _ i d draft openHead matched finalized enabled =>
      let cut := classify d.input
      have one := machine_scans_survive (apply := apply)
        (.publish m i d draft cut.seals openHead matched finalized) hazards history
      exact cut_scans cut _ (by
        exact (cut_enabled_commit cut m i d).mpr enabled) one.1 one.2

theorem activation_cut_exact [DecidableEq Slot] [DecidableEq Watch]
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op) (watch : Watch) :
    ((m.commit apply i d false).cut (.activate watch)).shared.watches watch =
      some ⟨m.shared.root+1,m.shared.root+1,none⟩ := by
  simp [Machine.cut,Machine.commit,Cut.apply,set]

theorem subscription_cut_exact [DecidableEq Slot] [DecidableEq Watch]
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op)
    (found : m.shared.watches watch = some window) :
    ((m.commit apply i d false).cut (.close watch)).shared.watches watch =
      some {window with closed := some (m.shared.root+1)} := by
  simp [Machine.cut,Machine.commit,Cut.apply,set,found]

theorem seal_cut_exact [DecidableEq Slot] [DecidableEq Watch]
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op)
    (found : m.shared.watches watch = some window) :
    ((m.commit apply i d true).cut .seal).sealed = true ∧
    ((m.commit apply i d true).cut .seal).shared.watches watch =
      some (window.closeAt (m.shared.root+1)) := by
  simp [Machine.cut,Machine.commit,Cut.apply,found]

theorem lifecycle_sealed_quiet [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (closed : m.sealed = true) (step : Lifecycle.Step apply classify m output n) :
    n.sealed = true ∧ output = none ∧ n.store.root = m.store.root := by
  cases step with
  | localWork step windows => exact sealed_step_quiet closed step
  | client => exact ⟨closed,rfl,rfl⟩
  | publish _ i d draft openHead => simp_all

private theorem cut_opens [DecidableEq Watch] (cut : Cut Watch) (s : Shared Reader Watch)
    (empty : s.watches w = none) (found : (cut.apply s).watches w = some win) :
    cut = .activate w ∧ win = ⟨s.root,s.root,none⟩ := by
  cases cut with
  | keep | region | «seal» => simp [Cut.apply,empty] at found
  | activate who =>
      by_cases same : w = who
      · subst who
        exact ⟨rfl,by simpa [Cut.apply,set] using found.symm⟩
      · simp [Cut.apply,set,same,empty] at found
  | close who =>
      by_cases same : w = who
      · subst who; simp [Cut.apply,set,empty] at found
      · simp [Cut.apply,set,same,empty] at found

theorem lifecycle_activation [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (step : Lifecycle.Step apply classify m output n)
    (empty : m.shared.watches w = none) (found : n.shared.watches w = some win) :
    ∃ op, output = some op ∧ classify op = .activate w ∧ m.sealed = false ∧
      n.store.root = m.store.root + 1 ∧ win = ⟨n.shared.root,n.shared.root,none⟩ := by
  cases step with
  | localWork physical same => simp [same,empty] at found
  | client _ change =>
      obtain ⟨old,prior,_⟩ := client_window_origin change found
      simp [empty] at prior
  | publish _ i d draft openHead matched finalized enabled =>
      obtain ⟨tag,window⟩ := cut_opens (classify d.input) (m.commit apply i d (classify d.input).seals).shared empty found
      exact ⟨d.input,rfl,tag,openHead,rfl,by simpa only [machine_cut_root] using window⟩

private theorem cut_closes [DecidableEq Watch] (cut : Cut Watch) (s : Shared Reader Watch)
    (was : s.watches w = some old) (live : old.closed = none)
    (now : (cut.apply s).watches w = some win) (closed : win.closed = some v) :
    (cut = .close w ∨ cut = .seal) ∧ v = s.root := by
  cases cut with
  | keep | region =>
      have eq : old = win := by simpa [Cut.apply,was] using now
      simp_all
  | activate who =>
      by_cases same : w = who
      · subst who
        have eq : win = ⟨s.root,s.root,none⟩ := by simpa [Cut.apply,set] using now.symm
        simp_all
      · have eq : old = win := by simpa [Cut.apply,set,same,was] using now
        simp_all
  | close who =>
      by_cases same : w = who
      · subst who
        have eq : win = {old with closed := some s.root} := by simpa [Cut.apply,set,was] using now.symm
        exact ⟨Or.inl rfl,by simpa [eq] using closed.symm⟩
      · have eq : old = win := by simpa [Cut.apply,set,same,was] using now
        simp_all
  | «seal» =>
      have eq : win = {old with closed := some s.root} := by
        simpa [Cut.apply,Window.closeAt,was,live] using now.symm
      exact ⟨Or.inr rfl,by simpa [eq] using closed.symm⟩

theorem lifecycle_closure [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (step : Lifecycle.Step apply classify m output n)
    (was : m.shared.watches w = some old) (live : old.closed = none)
    (now : n.shared.watches w = some win) (closed : win.closed = some v) :
    ∃ op, output = some op ∧ (classify op = .close w ∨ classify op = .seal) ∧
      m.sealed = false ∧ n.store.root = m.store.root + 1 ∧ v = n.shared.root := by
  cases step with
  | localWork physical same =>
      have eq : old = win := by simpa [same,was] using now
      simp_all
  | client _ change =>
      obtain ⟨prior,found,_,cut⟩ := client_window_origin change now
      have eq : old = prior := by simpa [was] using found
      simp_all
  | publish _ i d draft openHead matched finalized enabled =>
      obtain ⟨tag,atRoot⟩ := cut_closes (classify d.input) (m.commit apply i d (classify d.input).seals).shared was live now closed
      exact ⟨d.input,rfl,tag,openHead,rfl,by simpa only [machine_cut_root] using atRoot⟩

def Machine.WindowsClosed (m : Machine Slot Owner Reader Watch Value Op) : Prop :=
  m.sealed = true → ∀ w win, m.shared.watches w = some win → win.closed.isSome = true

theorem initial_closed_windows [DecidableEq Slot] (slot : Slot) (v : Value) :
    (Machine.initial slot v : Machine Slot Owner Reader Watch Value Op).WindowsClosed := by
  intro sealedHead
  contradiction

theorem lifecycle_closed_windows [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (step : Lifecycle.Step apply classify m output n)
    (invariant : m.WindowsClosed) : n.WindowsClosed := by
  intro sealedHead w win found
  cases step with
  | localWork physical windows =>
      have same : n.sealed = m.sealed := by cases physical <;> rfl
      exact invariant (same ▸ sealedHead) w win (windows ▸ found)
  | client _ change =>
      obtain ⟨old,prior,_,cut⟩ := client_window_origin change found
      rw [←cut]
      exact invariant sealedHead w old prior
  | publish _ i d draft openHead matched finalized enabled =>
      cases tag : classify d.input with
      | keep | region | activate | close => simp [Machine.cut,Machine.commit,tag,Cut.seals] at sealedHead
      | «seal» =>
          have mapped : (m.shared.watches w).map (·.closeAt (m.shared.root+1)) = some win := by
            simpa [Machine.cut,Machine.commit,tag,Cut.apply] using found
          obtain ⟨old,_,rfl⟩ := Option.map_eq_some_iff.mp mapped
          cases eq : old.closed <;> simp [Window.closeAt,eq]

inductive Lifecycle.Run [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) (classify : Op → Cut Watch) : Machine Slot Owner Reader Watch Value Op →
      List (Option Op) → Machine Slot Owner Reader Watch Value Op → Prop
  | refl (m) : Run apply classify m [] m
  | next (step : Step apply classify m output n) (rest : Run apply classify n outputs last) :
      Run apply classify m (output::outputs) last

theorem lifecycle_trace_refines [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (safe : m.Safe apply)
    (run : Lifecycle.Run apply classify m outputs n) :
    n.Safe apply ∧ n.observe = outputs.foldl (applyOutput apply) m.observe := by
  induction run with
  | refl => exact ⟨safe,rfl⟩
  | next step rest ih =>
      have one := lifecycle_step_refines safe step
      have tail := ih one.1
      exact ⟨tail.1,by simpa [List.foldl,one.2] using tail.2⟩

end Locus
