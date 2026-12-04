import Locus.Lease
import Locus.Execution
import Locus.Refinement

namespace Locus

inductive Decoder where
  | initial
  | changes (through : Nat)

def Decoder.lower (a : Nat) : Decoder → Nat
  | .initial => a
  | .changes t => t + 1

-- The distinct frames a watch still needs to finish reading through a fixed version.
-- The initial cursor reads the activation payload before the change groups.
def Decoder.frames (a last : Nat) : Decoder → List Nat
  | .initial => (if a ≤ last then [a] else []) ++ List.range' (a+1) (last-a)
  | .changes t => List.range' (t+1) (last-t)

private theorem initial_frames (a last v : Nat) :
    v ∈ Decoder.initial.frames a last ↔ a ≤ v ∧ v ≤ last := by
  by_cases h : a ≤ last <;> simp [Decoder.frames,h] <;> omega

private theorem change_frames (a last t v : Nat) :
    v ∈ (Decoder.changes t).frames a last ↔ t < v ∧ v ≤ last := by
  simp [Decoder.frames]; omega

theorem decoder_window_exact (phase : Decoder) (a head v : Nat) (cut : Option Nat)
    (ordered : match phase with | .initial => True | .changes t => a ≤ t) :
    (Window.mk a (phase.lower a) cut).Needs head v ↔
      v ∈ phase.frames a (min head (cut.getD head)) := by
  cases phase <;> cases cut <;> simp_all [Decoder.lower,Window.Needs,initial_frames,change_frames] <;> omega

inductive Decoder.Completes (a : Nat) : Decoder → Decoder → Prop
  | initial : Completes a .initial (.changes a)
  | group (t : Nat) : Completes a (.changes t) (.changes (t+1))

theorem decoder_complete_advances (step : Decoder.Completes a before after) :
    after.lower a = before.lower a + 1 := by cases step <;> rfl

theorem decoder_step_projects [DecidableEq Reader] [DecidableEq Watch]
    (s : Shared Reader Watch) (w : Watch) (step : Decoder.Completes a before after)
    (found : s.watches w = some ⟨a,before.lower a,cut⟩)
    (needed : (Window.mk a (before.lower a) cut).Needs s.root (before.lower a))
    (nonterminal : cut ≠ some (before.lower a)) :
    Client.Step s {s with watches := set s.watches w (some ⟨a,after.lower a,cut⟩)} ∧
      Lease.Step ⟨generation,before.lower a⟩ ⟨generation,after.lower a⟩ := by
  rw [decoder_complete_advances step]
  exact ⟨.advance s w _ found needed nonterminal,.advance _ _ (Nat.le_succ _)⟩

theorem decoder_reactivation (phase : Decoder) (a head : Nat)
    (readable : match phase with | .initial => a ≤ head | .changes t => t ≤ head) :
    phase.lower a ≤ Decoder.initial.lower (head+1) := by
  cases phase <;> simp_all [Decoder.lower] <;> omega

private theorem past_step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (step : Lifecycle.Step apply classify m out n)
    (past : a ≤ m.store.root) :
    a ≤ n.store.root ∧ n.store.location a = m.store.location a ∧ n.store.value a = m.store.value a := by
  cases step with
  | localWork physical _ => cases physical <;> exact ⟨past,rfl,rfl⟩
  | client => exact ⟨past,rfl,rfl⟩
  | publish =>
      have diff : a ≠ m.store.root+1 := by omega
      exact ⟨Nat.le_trans past (Nat.le_succ _),by simp [Machine.cut,Machine.commit,Store.commit,set,diff],
        by simp [Machine.cut,Machine.commit,Store.commit,set,diff]⟩

private theorem lifecycle_past [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (run : Lifecycle.Run apply classify m outs n)
    (past : a ≤ m.store.root) :
    a ≤ n.store.root ∧ n.store.location a = m.store.location a ∧
      n.store.value a = m.store.value a := by
  induction run with
  | refl => exact ⟨past,rfl,rfl⟩
  | next step rest ih =>
      obtain ⟨forward,addr,value⟩ := past_step step past
      obtain ⟨last,endAddr,endValue⟩ := ih forward
      exact ⟨last,endAddr.trans addr,endValue.trans value⟩

theorem executable_past [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Executable Slot Owner Reader Watch Value Op Row} (run : Executable.Run p bound m acts n)
    (past : a ≤ m.machine.store.root) :
    a ≤ n.machine.store.root ∧ n.machine.store.location a = m.machine.store.location a ∧
      n.machine.store.value a = m.machine.store.value a := lifecycle_past run.project past

-- Until Initial finishes, the watch can still read its starting frame at the
-- saved address, however many other operations have taken place.
theorem activation_token_payload [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Executable Nat Owner Reader Watch Value Op Row} {p : Program Nat Owner Watch Value Op Row} (safe : m.machine.Safe p.apply)
    (run : Executable.Run p bound m acts n) (past : a ≤ m.machine.store.root)
    (address : m.machine.store.location a = slot) (encoded : slot < 65536)
    (registered : n.machine.shared.watches w = some ⟨a,a,cut⟩) (openAt : beforeCut cut a) :
    (n.machine.store.cells (rootSlot (rootWord a slot))).payload = some (a,m.machine.store.value a) := by
  obtain ⟨forward,addr,value⟩ := executable_past run past
  have finalSafe := (executable_trace_refines safe run).1
  have started : a ≤ n.machine.shared.root := finalSafe.root ▸ forward
  rw [word_slot_exact encoded,←address,←addr,←value]
  apply (authorized_payload finalSafe ?_).1
  exact Or.inr ⟨w,_,registered,by simp [Window.Needs,started]; exact openAt⟩

-- The seal token permanently names the same resident payload. A late
-- subscription Close can read its recorded cut without taking a writer lane.
theorem sealed_root_payload [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Executable Slot Owner Reader Watch Value Op Row} {p : Program Slot Owner Watch Value Op Row}
    (safe : m.machine.Safe p.apply) (sealed : m.machine.sealed = true) (run : Executable.Run p bound m acts n) :
    n.machine.store.root = m.machine.store.root ∧
    (n.machine.store.cells (m.machine.store.location m.machine.store.root)).payload =
      some (m.machine.store.root,m.machine.observe) := by
  have same : n.machine.store.root = m.machine.store.root := by
    induction run with
    | refl => rfl
    | next step _ ih =>
      have quiet := lifecycle_sealed_quiet sealed (executable_lifecycle step)
      exact (ih (executable_refines safe step).1 quiet.1).trans quiet.2.2
  obtain ⟨_,addr,value⟩ := executable_past run (Nat.le_refl _)
  have final := (executable_trace_refines safe run).1.physical
  have resident := (final.resident _ final.current).1
  rw [same,addr,value] at resident
  exact ⟨same,resident⟩

private theorem keeps_closed [DecidableEq Watch] (c : Cut Watch) (s : Shared Reader Watch)
    (ok : c.Enabled s) (old : s.watches w = some win) (closed : win.closed = some v) :
    ∃ new, (c.apply s).watches w = some new ∧ new.closed = some v := by
  cases c with
  | keep | region => exact ⟨win,old,closed⟩
  | activate who =>
    by_cases same : w = who
    · subst who; change s.watches w = none at ok; simp_all
    · exact ⟨win,by simpa [Cut.apply,set,same] using old,closed⟩
  | close who =>
    by_cases same : w = who
    · subst who; obtain ⟨prior,found,live⟩ := ok
      cases Option.some.inj (found.symm.trans old); simp_all
    · exact ⟨win,by simpa [Cut.apply,set,same] using old,closed⟩
  | «seal» => exact ⟨win,by simp [Cut.apply,old,Window.closeAt,closed],closed⟩

-- The lease owner may cache this scalar until release. The watch slot can
-- subsequently acquire a new generation with an independent cut.
theorem executable_live_cut [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
    {x y : Executable Slot Owner Reader Watch Value Op Row} (run : Executable.Run p bound x acts y)
    (old : x.machine.shared.watches w = some win) (closed : win.closed = some v)
    (held : ∀ cut how, Action.release w cut how ∉ acts) :
    ∃ new, y.machine.shared.watches w = some new ∧ new.closed = some v := by
  induction run generalizing win with
  | refl => exact ⟨win,old,closed⟩
  | @next _ act mid _ _ step _ ih =>
    have next : ∃ new, mid.machine.shared.watches w = some new ∧ new.closed = some v := by
      cases step with
      | invoke | read | giveBack => exact ⟨win,old,closed⟩
      | localWork _ n _ _ _ _ _ _ windows | passive _ n _ _ _ windows =>
        exact ⟨win,by change n.shared.watches w = some win; rwa [windows],closed⟩
      | publish m _ _ _ _ i d _ _ _ _ enabled =>
        exact keeps_closed (p.cut d.input) (m.commit p.apply i d (p.cut d.input).seals).shared
          ((cut_enabled_commit _ m i d).mpr enabled) old closed
      | advance _ who prior found =>
        by_cases same : w = who
        · subst who; cases Option.some.inj (found.symm.trans old)
          exact ⟨{win with lower := win.lower+1},by simp [set],closed⟩
        · exact ⟨win,by simpa [set,same] using old,closed⟩
      | release _ who _ cut how =>
        have diff : w ≠ who := by rintro rfl; exact held cut how (.head _)
        exact ⟨win,by simpa [set,diff] using old,closed⟩
    exact ih next.choose_spec.1 next.choose_spec.2 (fun cut how h => held cut how (.tail _ h))

end Locus
