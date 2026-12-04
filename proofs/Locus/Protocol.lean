import Locus.Capacity
import Locus.Census
import Locus.Lifecycle

namespace Locus

-- These are the steps of an admitted writer call. Copying, scanning, validation
-- and cleanup each use part of its finite work allowance. Only a new call can
-- start with a fresh allowance, after the previous call returns.
inductive Phase where
  | acquire
  | prepare (remaining : Nat)
  | publish
  | returned

structure Writer where
  expected : Nat
  phase : Phase

def Writer.rank (root bound : Nat) (w : Writer) : Nat :=
  match w.phase with
  | .acquire => bound+3
  | .prepare left => (if w.expected = root then 0 else bound+4)+left+2
  | .publish => (if w.expected = root then 0 else bound+4)+1
  | .returned => 0

inductive WriterStep (root bound : Nat) : Writer → Bool → Writer → Prop
  | acquire (expected : Nat) : WriterStep root bound ⟨expected,.acquire⟩ false ⟨root,.prepare bound⟩
  | work (expected remaining : Nat) :
      WriterStep root bound ⟨expected,.prepare (remaining+1)⟩ false ⟨expected,.prepare remaining⟩
  | ready (expected : Nat) : WriterStep root bound ⟨expected,.prepare 0⟩ false ⟨expected,.publish⟩
  | retry (expected : Nat) (stale : expected ≠ root) :
      WriterStep root bound ⟨expected,.publish⟩ false ⟨expected,.acquire⟩
  | commit : WriterStep root bound ⟨root,.publish⟩ true ⟨root,.returned⟩
  | refuse (w : Writer) (pending : w.phase ≠ .returned) :
      WriterStep root bound w false {w with phase := .returned}

theorem writer_step_decreases (step : WriterStep root bound before published after) :
    after.rank root bound < before.rank root bound := by
  cases step with
  | acquire => simp [Writer.rank]
  | work => simp [Writer.rank]
  | ready => simp [Writer.rank]
  | retry expected stale => simp [Writer.rank,stale]
  | commit => simp [Writer.rank]
  | refuse pending => cases phase : before.phase <;> simp_all [Writer.rank]

def writerRank (root bound : Nat) (writers : List (Owner × Writer)) : Nat :=
  (writers.map (fun w => w.2.rank root bound)).sum

inductive WritersStep (root bound : Nat) (owner : Owner) :
    List (Owner × Writer) → Bool → List (Owner × Writer) → Prop
  | head (step : WriterStep root bound before published after) (rest : List (Owner × Writer)) :
      WritersStep root bound owner ((owner,before)::rest) published ((owner,after)::rest)
  | tail (head : Owner × Writer) (step : WritersStep root bound owner before published after) :
      WritersStep root bound owner (head::before) published (head::after)

theorem writers_step_decreases (step : WritersStep root bound owner before published after) :
    writerRank root bound after < writerRank root bound before := by
  induction step with
  | head step rest =>
      have := writer_step_decreases step
      simp only [writerRank,List.map_cons,List.sum_cons]; omega
  | tail head step ih => simp only [writerRank,List.map_cons,List.sum_cons] at *; omega

-- Fixed-head suffixes cannot contain infinitely many admitted source steps
-- without returning a call. A failed head CAS witnesses a changed head;
-- a capacity refusal is a response and is explicitly not a publication.
theorem source_control_progress (run : Nat → List (Owner × Writer))
    (owners : Nat → Owner) (published : Nat → Bool)
    (steps : ∀ n, WritersStep root bound (owners n) (run n) (published n) (run (n+1))) : False := by
  have bounded : ∀ n, n + writerRank root bound (run n) ≤ writerRank root bound (run 0) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := writers_step_decreases (steps n); omega
  have := bounded (writerRank root bound (run 0)+1)
  omega

theorem publishing_writer (step : WritersStep root bound owner before published after)
    (committed : published = true) :
    ∃ front back,
      before = front ++ (owner,⟨root,.publish⟩) :: back ∧
      after = front ++ (owner,⟨root,.returned⟩) :: back := by
  induction step with
  | head step rest =>
      cases step <;> simp_all
      exact ⟨[],rest,rfl,rfl⟩
  | tail head step ih =>
      obtain ⟨front,back,hbefore,hafter⟩ := ih committed
      exact ⟨head::front,back,by simp [hbefore],by simp [hafter]⟩

theorem writers_commit (front back : List (Owner × Writer)) (owner : Owner) :
    WritersStep root bound owner (front ++ (owner,⟨root,.publish⟩)::back) true
      (front ++ (owner,⟨root,.returned⟩)::back) := by
  induction front with
  | nil => exact .head .commit back
  | cons head rest ih => exact .tail head ih

-- Projection onto publication, writer control and physical windows.
-- The executable relation also checks private authority and actual read responses.
structure Protocol (Slot Owner Reader Watch Value Op : Type) where
  machine : Machine Slot Owner Reader Watch Value Op
  writers : List (Owner × Writer)

-- Environment activity includes readers, consumer frontiers and retained
-- finalization. It neither publishes nor spends a writer's finite work budget.
inductive Environment.Step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) : Machine Slot Owner Reader Watch Value Op →
      Machine Slot Owner Reader Watch Value Op → Prop
  | idle (m) : Step apply m m
  | client (m) (step : Client.Step m.shared next) :
      Step apply m {m with shared := next}
  | finalize (m) (v : Nat) (authority : m.Authorized v) :
      Step apply m {m with store := m.store.finalize v}
  | giveBack (m) (i : Slot) (owner : Owner) (held : (m.store.cells i).owner = some owner) :
      Step apply m (m.reuse i ⟨.free,(m.store.cells i).payload,none⟩ m.shared)

theorem environment_step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (step : Environment.Step apply m n) :
    Lifecycle.Step apply classify m none n := by
  cases step with
  | idle => exact .localWork (.idle _) rfl
  | client _ change => exact .client _ change
  | finalize _ v authority => exact .localWork (.finalize _ v authority) rfl
  | giveBack _ i owner held => exact .localWork (.abort _ i owner held) rfl

inductive Protocol.Step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) (classify : Op → Cut Watch) (bound : Nat) :
    Protocol Slot Owner Reader Watch Value Op → Protocol Slot Owner Reader Watch Value Op →
      Option Op → Bool → Prop
  | writer {before after : Protocol Slot Owner Reader Watch Value Op}
      (owner : Owner) (physical : Lifecycle.Step apply classify before.machine output after.machine)
      (control : WritersStep before.machine.store.root bound owner before.writers output.isSome after.writers) :
      Step apply classify bound before after output true
  | environment {before after : Machine Slot Owner Reader Watch Value Op}
      (physical : Environment.Step apply before after) (writers : List (Owner × Writer)) :
      Step apply classify bound ⟨before,writers⟩ ⟨after,writers⟩ none false

theorem protocol_refines [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {before after : Protocol Slot Owner Reader Watch Value Op}
    (safe : before.machine.Safe apply) (step : Protocol.Step apply classify bound before after output active) :
    after.machine.Safe apply ∧
    after.machine.observe = applyOutput apply before.machine.observe output ∧
    (before.machine.store.root = after.machine.store.root →
      writerRank after.machine.store.root bound after.writers + (if active then 1 else 0) ≤
        writerRank before.machine.store.root bound before.writers) := by
  cases step with
  | writer owner physical control =>
      have refinement := lifecycle_step_refines safe physical
      refine ⟨refinement.1,refinement.2,?_⟩
      intro unchanged
      rw [←unchanged]
      exact writers_step_decreases control
  | environment physical writers =>
      have refinement := lifecycle_step_refines safe (environment_step (classify := classify) physical)
      refine ⟨refinement.1,refinement.2,?_⟩
      intro unchanged
      dsimp at unchanged
      simp [←unchanged]

def writerSteps (active : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => writerSteps active n + if active n then 1 else 0

theorem protocol_fixed_head_bound [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (run : Nat → Protocol Slot Owner Reader Watch Value Op) (outputs : Nat → Option Op)
    (active : Nat → Bool) (safe : (run 0).machine.Safe apply)
    (steps : ∀ n, Protocol.Step apply classify bound (run n) (run (n+1)) (outputs n) (active n))
    (fixed : ∀ n, (run n).machine.store.root = root) (n : Nat) :
    (run n).machine.Safe apply ∧
      writerSteps active n + writerRank root bound (run n).writers ≤
        writerRank root bound (run 0).writers := by
  induction n with
  | zero => exact ⟨safe,by simp [writerSteps]⟩
  | succ n ih =>
      have one := protocol_refines ih.1 (steps n)
      have decrease := one.2.2 ((fixed n).trans (fixed (n+1)).symm)
      simp only [fixed] at decrease
      refine ⟨one.1,?_⟩
      simp only [writerSteps]
      omega

theorem protocol_control_progress [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (run : Nat → Protocol Slot Owner Reader Watch Value Op) (outputs : Nat → Option Op)
    (active : Nat → Bool) (safe : (run 0).machine.Safe apply)
    (steps : ∀ n, Protocol.Step apply classify bound (run n) (run (n+1)) (outputs n) (active n))
    (fixed : ∀ n, (run n).machine.store.root = root)
    (continuing : ∀ k, ∃ n, k < writerSteps active n) : False := by
  obtain ⟨n,more⟩ := continuing (writerRank root bound (run 0).writers)
  have := (protocol_fixed_head_bound run outputs active safe steps fixed n).2
  omega

inductive Protocol.Run [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) (classify : Op → Cut Watch) (bound : Nat) :
    Protocol Slot Owner Reader Watch Value Op → List (Option Op) →
      Protocol Slot Owner Reader Watch Value Op → Prop
  | refl (m) : Run apply classify bound m [] m
  | next (step : Step apply classify bound m n output active) (rest : Run apply classify bound n outputs last) :
      Run apply classify bound m (output::outputs) last

theorem protocol_lifecycle [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value Op}
    (step : Protocol.Step apply classify bound m n output active) :
    Lifecycle.Step apply classify m.machine output n.machine := by
  cases step with
  | writer owner physical => exact physical
  | environment physical => exact environment_step physical

theorem protocol_activation [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value Op}
    (step : Protocol.Step apply classify bound m n output active)
    (empty : m.machine.shared.watches w = none) (found : n.machine.shared.watches w = some win) :
    ∃ op, output = some op ∧ active = true ∧ classify op = .activate w ∧ m.machine.sealed = false ∧
      n.machine.store.root = m.machine.store.root + 1 ∧ win = ⟨n.machine.shared.root,n.machine.shared.root,none⟩ := by
  obtain ⟨op,out,tag,openHead,fresh,window⟩ := lifecycle_activation (protocol_lifecycle step) empty found
  exact ⟨op,out,by cases step <;> simp_all,tag,openHead,fresh,window⟩

theorem protocol_region_open [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value (SpatialOp Entity Watch Shape)}
    (step : Protocol.Step apply SpatialOp.cut bound m n (some (.region w shape)) active) :
    ∃ win, m.machine.shared.watches w = some win ∧ win.closed = none :=
  lifecycle_enabled (protocol_lifecycle step) rfl

theorem protocol_sealed_absent [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value Op}
    (run : Protocol.Run apply classify bound m outputs n)
    (sealedHead : m.machine.sealed = true) (empty : m.machine.shared.watches w = none) :
    n.machine.shared.watches w = none := by
  induction run with
  | refl => exact empty
  | @next before mid out active outputs last step rest ih =>
      apply ih (lifecycle_sealed_quiet sealedHead (protocol_lifecycle step)).1
      cases found : mid.machine.shared.watches w with
      | none => rfl
      | some win =>
          obtain ⟨_,_,_,_,openHead,_,_⟩ := protocol_activation step empty found
          simp_all

theorem protocol_trace_closed_windows [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value Op}
    (run : Protocol.Run apply classify bound m outputs n) (initial : m.machine.WindowsClosed) :
    n.machine.WindowsClosed := by
  induction run with
  | refl => exact initial
  | next step rest ih => exact ih (lifecycle_closed_windows (protocol_lifecycle step) initial)

theorem protocol_trace_refines [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Protocol Slot Owner Reader Watch Value Op}
    (safe : m.machine.Safe apply) (run : Protocol.Run apply classify bound m outputs n) :
    n.machine.Safe apply ∧
      n.machine.observe = outputs.foldl (applyOutput apply) m.machine.observe := by
  induction run with
  | refl => exact ⟨safe,rfl⟩
  | next step rest ih =>
      have one := protocol_refines safe step
      have tail := ih one.1
      exact ⟨tail.1,by simpa [List.foldl,one.2.1] using tail.2⟩

-- The publication projection carries physical safety, writer control, atomic
-- lifecycle cuts and the maintained live rows used to reconstruct membership.
theorem protocol_membership [DecidableEq Slot] [DecidableEq Reader]
    [DecidableEq Entity] [DecidableEq Watch] [BEq Entity] [LawfulBEq Entity]
    {m n : Protocol Slot Owner Reader Watch (Indexed Entity Watch Shape) (SpatialOp Entity Watch Shape)}
    (intersects : Shape → Shape → Bool) (place : Placement Entity Watch Shape) (watch : Watch)
    (safe : m.machine.Safe (indexedApply place)) (valid : m.machine.observe.Valid)
    (run : Protocol.Run (indexedApply place) SpatialOp.cut bound m outputs n) :
    n.machine.Safe (indexedApply place) ∧ n.machine.observe.Valid ∧
      deliver (m.machine.observe.state.member intersects watch)
        (indexedGroups intersects place watch m.machine.observe outputs).flatten =
          n.machine.observe.state.member intersects watch := by
  have refinement := protocol_trace_refines safe run
  refine ⟨refinement.1,?_,?_⟩
  · rw [refinement.2]
    exact indexed_fold_valid place m.machine.observe outputs valid
  · rw [refinement.2]
    exact history_reconstructs
      (indexed_history_delivery intersects place watch m.machine.observe outputs valid)

theorem writers_at (step : WriterStep root bound old published next)
    (front back : List (Owner × Writer)) (owner : Owner) :
    WritersStep root bound owner (front ++ (owner,old)::back) published (front ++ (owner,next)::back) := by
  induction front with
  | nil => exact .head step back
  | cons hd _ ih => exact .tail hd ih

end Locus
