import Locus.Store
import Locus.Scan
import Locus.Lease

namespace Locus

structure Draft (Owner Op : Type) where
  owner : Owner
  base : Nat
  input : Op

structure Machine (Slot Owner Reader Watch Value Op : Type) where
  store : Store Slot Owner Value
  shared : Shared Reader Watch
  drafts : Slot → Option (Draft Owner Op)
  sealed : Bool

def Machine.Drafts (apply : Value → Op → Value)
    (m : Machine Slot Owner Reader Watch Value Op) : Prop :=
  ∀ i d, m.drafts i = some d →
    (m.store.cells i).owner = some d.owner ∧ d.base ≤ m.store.root ∧
    (m.store.cells i).payload = some (d.base+1, apply (m.store.value d.base) d.input)

structure Machine.Safe (apply : Value → Op → Value)
    (m : Machine Slot Owner Reader Watch Value Op) : Prop where
  physical : m.store.Safe
  readers : m.shared.Safe
  root : m.shared.root = m.store.root
  live : m.shared.live = m.store.live
  prepared : m.Drafts apply

def Machine.Authorized (m : Machine Slot Owner Reader Watch Value Op) (v : Nat) : Prop :=
  (∃ r, m.shared.view r = some v) ∨ ∃ w, m.shared.Owes w v

theorem authorized_live {m : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (authority : m.Authorized v) : m.store.live v = true := by
  rw [←safe.live]
  rcases authority with ⟨r,view⟩ | ⟨w,window,found,needed⟩
  · exact (safe.readers.1.2 r v view).2
  · exact safe.readers.2 w window found v needed

theorem authorized_payload {m : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (authority : m.Authorized v) :
    (m.store.cells (m.store.location v)).payload = some (v,m.store.value v) ∧
    (m.store.cells (m.store.location v)).owner = none :=
  ⟨(safe.physical.resident v (authorized_live safe authority)).1,
   (safe.physical.resident v (authorized_live safe authority)).2.1⟩

def Machine.reuse [DecidableEq Slot] (m : Machine Slot Owner Reader Watch Value Op)
    (i : Slot) (cell : Cell Owner Value) (shared : Shared Reader Watch) :=
  {m with store := m.store.reuse i cell, shared := shared, drafts := set m.drafts i none}

def Machine.prepare [DecidableEq Slot] (apply : Value → Op → Value)
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op) :=
  {m with
    store := m.store.prepare i (d.base+1) (apply (m.store.value d.base) d.input)
    drafts := set m.drafts i (some d)}

def Machine.commit [DecidableEq Slot] (apply : Value → Op → Value)
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (d : Draft Owner Op) (closing : Bool) :
    Machine Slot Owner Reader Watch Value Op :=
  {store := m.store.commit i (apply (m.store.value d.base) d.input),
   shared := {m.shared with
     root := m.shared.root+1
     live := set m.shared.live (m.shared.root+1) true},
   drafts := set m.drafts i none, sealed := closing}

-- These are SC source phases. Private field copies stutter until prepare;
-- compare-and-swap failures and finite local computations also stutter.
inductive Machine.Step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) :
    Machine Slot Owner Reader Watch Value Op → Option Op →
      Machine Slot Owner Reader Watch Value Op → Prop
  | idle (m) : Step apply m none m
  | client (m) (next : Shared Reader Watch) (step : Shared.Step m.shared next)
      (root : next.root = m.shared.root) (live : next.live = m.shared.live) :
      Step apply m none {m with shared := next}
  | reserve (m) (i : Slot) (owner : Owner) (free : (m.store.cells i).mark = .free)
      (available : ∀ j, (m.store.cells j).owner ≠ some owner) :
      Step apply m none (m.reuse i ⟨.reserved,(m.store.cells i).payload,some owner⟩ m.shared)
  | reclaim (m) (i : Slot) (owner : Owner) (v : Nat)
      (marked : (m.store.cells i).mark = .committed v)
      (hs : HazardScan Reader) (ws : HistoryScan Watch)
      (hazards : hs.Valid m.shared.toMemory) (history : ws.Valid m.shared)
      (hv : hs.retired = v) (wv : ws.retired = v)
      (allReaders : ∀ r, hs.checked r = true) (allWatches : ∀ w, ws.checked w = true)
      (available : ∀ j, (m.store.cells j).owner ≠ some owner) :
      Step apply m none (m.reuse i ⟨.reserved,(m.store.cells i).payload,some owner⟩
        {m.shared with live := set m.shared.live v false})
  | abort (m) (i : Slot) (owner : Owner) (owned : (m.store.cells i).owner = some owner) :
      Step apply m none (m.reuse i ⟨.free,(m.store.cells i).payload,none⟩ m.shared)
  | prepare (m) (i : Slot) (d : Draft Owner Op)
      (owned : (m.store.cells i).owner = some d.owner) (base : m.Authorized d.base) :
      Step apply m none (m.prepare apply i d)
  | finalize (m) (v : Nat) (authority : m.Authorized v) :
      Step apply m none {m with store := m.store.finalize v}
  | publish (m) (i : Slot) (d : Draft Owner Op) (draft : m.drafts i = some d)
      (closing : Bool) (openHead : m.sealed = false)
      (matched : d.base = m.store.root)
      (finalized : (m.store.cells (m.store.location m.store.root)).mark = .committed m.store.root) :
      Step apply m (some d.input) (m.commit apply i d closing)

theorem reuse_drafts [DecidableEq Slot] {m : Machine Slot Owner Reader Watch Value Op}
    (valid : m.Drafts apply) : (m.reuse i cell shared).Drafts apply := by
  intro j d found
  by_cases same : j = i
  · subst j; simp [Machine.reuse, set] at found
  · have old := valid j d (by simpa [Machine.reuse, set, same] using found)
    simpa [Machine.Drafts, Machine.reuse, Store.reuse, set, same] using old

theorem prepare_drafts [DecidableEq Slot] {m : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (owned : (m.store.cells i).owner = some d.owner)
    (base : m.Authorized d.base) : (m.prepare apply i d).Drafts apply := by
  intro j e found
  by_cases same : j = i
  · subst j
    have equal : e = d := by simpa [Machine.prepare, set] using found.symm
    subst e
    exact ⟨by simpa [Machine.prepare, Store.prepare, set] using owned,
      safe.physical.past _ (authorized_live safe base), by simp [Machine.prepare, Store.prepare, set]⟩
  · have old := safe.prepared j e (by simpa [Machine.prepare, set, same] using found)
    simpa [Machine.prepare, Store.prepare, set, same] using old

theorem finalize_drafts [DecidableEq Slot] {m : Machine Slot Owner Reader Watch Value Op}
    (valid : m.Drafts apply) : ({m with store := m.store.finalize v}).Drafts apply := by
  intro i d found
  have old := valid i d found
  by_cases same : i = m.store.location v <;> simpa [Store.finalize, set, same] using old

theorem commit_drafts [DecidableEq Slot] {m : Machine Slot Owner Reader Watch Value Op}
    (valid : m.Drafts apply) : (m.commit apply i d closing).Drafts apply := by
  intro j e found
  by_cases same : j = i
  · subst j; simp [Machine.commit, set] at found
  · have old := valid j e (by simpa [Machine.commit, set, same] using found)
    have older : e.base ≠ m.store.root+1 := by have := old.2.1; omega
    exact ⟨by simpa [Machine.commit, Store.commit, set, same] using old.1,
      by change e.base ≤ m.store.root+1; have := old.2.1; omega,
      by simpa [Machine.commit, Store.commit, set, same, older] using old.2.2⟩

theorem machine_step_safe [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (safe : m.Safe apply)
    (step : Machine.Step apply m output n) : n.Safe apply := by
  cases step with
  | idle => exact safe
  | client next step root live =>
      exact ⟨safe.physical,shared_step_safe safe.readers step,
        root.trans safe.root,live.trans safe.live,safe.prepared⟩
  | reserve i owner free available =>
      refine ⟨reserve_free_safe safe.physical free available,safe.readers,safe.root,?_,
        reuse_drafts safe.prepared⟩
      exact safe.live.trans (reuse_private_live (fun _ h => live_avoids_free safe.physical free h)).symm
  | reclaim i owner v marked hs ws hazards history hv wv allReaders allWatches available =>
      have older : v < m.shared.root := by have := hazards.1; have := hazards.2.1; omega
      have readerClear : ∀ r, m.shared.view r ≠ some v := by
        simpa [hv] using scan_complete hs hazards allReaders
      have historyClear : ∀ w window, m.shared.watches w = some window →
          ¬window.Needs m.shared.root v := by
        simpa [wv] using history_scan_complete ws history allWatches
      refine ⟨reserve_retired_safe safe.physical marked (by simpa [safe.root] using older) available,
        joint_reclaim m.shared safe.readers older readerClear historyClear,safe.root,?_,
        reuse_drafts safe.prepared⟩
      change set m.shared.live v false = (m.store.reuse i _).live
      rw [safe.live, reuse_retired_live safe.physical marked]
  | abort i owner owned =>
      refine ⟨abort_safe safe.physical owned,safe.readers,safe.root,?_,reuse_drafts safe.prepared⟩
      exact safe.live.trans (reuse_private_live (fun _ h => private_not_live safe.physical owned h)).symm
  | prepare i d owned base =>
      exact ⟨prepare_safe safe.physical owned,safe.readers,safe.root,safe.live,
        prepare_drafts safe owned base⟩
  | finalize v authority =>
      exact ⟨finalize_safe safe.physical (authorized_live safe authority),safe.readers,
        safe.root,safe.live,finalize_drafts safe.prepared⟩
  | publish i d draft closing openHead matched finalized =>
      have prepared := safe.prepared i d draft
      refine ⟨commit_safe safe.physical prepared.1 (by simpa [matched] using prepared.2.2) finalized,
        joint_publish m.shared safe.readers,?_,?_,commit_drafts safe.prepared⟩
      · simpa [Machine.commit, Store.commit] using safe.root
      · simp [Machine.commit, Store.commit, safe.root, safe.live]

def Machine.observe (m : Machine Slot Owner Reader Watch Value Op) : Value := m.store.value m.store.root

def applyOutput (apply : Value → Op → Value) (s : Value) : Option Op → Value
  | none => s
  | some op => apply s op

-- A successful CAS applies the prepared input to its actual predecessor;
-- every other modeled source phase leaves the observable state unchanged.
theorem go_refines_machine [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (safe : m.Safe apply) (step : Machine.Step apply m output n) :
    n.Safe apply ∧ n.observe = applyOutput apply m.observe output := by
  refine ⟨machine_step_safe safe step,?_⟩
  cases step <;> simp_all [Machine.observe, Machine.reuse, Store.reuse,
    Machine.prepare, Store.prepare, Store.finalize, Machine.commit, Store.commit, set, applyOutput]

inductive Machine.Run [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    (apply : Value → Op → Value) : Machine Slot Owner Reader Watch Value Op →
      List (Option Op) → Machine Slot Owner Reader Watch Value Op → Prop
  | refl (m) : Run apply m [] m
  | next (step : Step apply m output n) (rest : Run apply n outputs last) :
      Run apply m (output::outputs) last

theorem source_trace_refines [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (safe : m.Safe apply)
    (run : Machine.Run apply m outputs n) :
    n.Safe apply ∧ n.observe = outputs.foldl (applyOutput apply) m.observe := by
  induction run with
  | refl => exact ⟨safe,rfl⟩
  | next step rest ih =>
      have one := go_refines_machine safe step
      have tail := ih one.1
      exact ⟨tail.1,by simpa [List.foldl,one.2] using tail.2⟩

theorem machine_shared_step [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (step : Machine.Step apply m output n) : Shared.Run m.shared n.shared := by
  cases step with
  | idle => exact .refl _
  | client next step root live => exact .next step (.refl _)
  | reserve => exact .refl _
  | reclaim i owner v marked hs ws hazards history hv wv allReaders allWatches available =>
      have older : v < m.shared.root := by have := hazards.1; have := hazards.2.1; omega
      exact .next (.reclaim m.shared v older
        (by simpa [hv] using scan_complete hs hazards allReaders)
        (by simpa [wv] using history_scan_complete ws history allWatches)) (.refl _)
  | abort => exact .refl _
  | prepare => exact .refl _
  | finalize => exact .refl _
  | publish => exact .next (.publish _) (.refl _)

theorem machine_scans_survive [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    {hs : HazardScan Reader} {ws : HistoryScan Watch}
    (step : Machine.Step apply m output n)
    (hvalid : hs.Valid m.shared.toMemory) (wvalid : ws.Valid m.shared) :
    hs.Valid n.shared.toMemory ∧ ws.Valid n.shared :=
  shared_scans_transport hvalid wvalid (machine_shared_step step)

theorem machine_root_monotone [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (step : Machine.Step apply m output n) : m.store.root ≤ n.store.root := by
  cases step <;> simp [Machine.reuse,Store.reuse,Machine.prepare,Store.prepare,
    Store.finalize,Machine.commit,Store.commit]

theorem sealed_step_quiet [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (closed : m.sealed = true) (step : Machine.Step apply m output n) :
    n.sealed = true ∧ output = none ∧ n.store.root = m.store.root := by
  cases step <;> simp_all [Machine.reuse,Store.reuse,Machine.prepare,Store.prepare,Store.finalize]

theorem sealed_trace_quiet [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (closed : m.sealed = true) (run : Machine.Run apply m outputs n) :
    n.sealed = true ∧ n.store.root = m.store.root ∧ ∀ output ∈ outputs, output = none := by
  induction run with
  | refl => exact ⟨closed,rfl,by simp⟩
  | next step rest ih =>
      have one := sealed_step_quiet closed step
      have tail := ih one.1
      refine ⟨tail.1,tail.2.1.trans one.2.2,?_⟩
      intro out member
      rcases List.mem_cons.mp member with equal | later
      · exact equal.trans one.2.1
      · exact tail.2.2 out later

theorem committed_value_immutable [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (step : Machine.Step apply m output n) (past : v ≤ m.store.root) :
    n.store.value v = m.store.value v := by
  cases step <;> simp_all [Machine.reuse,Store.reuse,Machine.prepare,Store.prepare,
    Store.finalize,Machine.commit,Store.commit,set]
  have different : v ≠ m.store.root+1 := by omega
  simp [different]

theorem trace_value_immutable [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op}
    (run : Machine.Run apply m outputs n) (past : v ≤ m.store.root) :
    n.store.value v = m.store.value v := by
  induction run with
  | refl => rfl
  | next step rest ih =>
      have forward := machine_root_monotone step
      exact (ih (by omega)).trans (committed_value_immutable step past)

theorem retained_payload_stable [DecidableEq Slot] [DecidableEq Reader] [DecidableEq Watch]
    {m n : Machine Slot Owner Reader Watch Value Op} (safe : m.Safe apply)
    (run : Machine.Run apply m outputs n)
    (before : m.Authorized v) (after : n.Authorized v) :
    (n.store.cells (n.store.location v)).payload = some (v,m.store.value v) := by
  have finalSafe := (source_trace_refines safe run).1
  have old := safe.physical.past v (authorized_live safe before)
  rw [←trace_value_immutable run old]
  exact (authorized_payload finalSafe after).1

def Machine.initial [DecidableEq Slot] (slot : Slot) (value : Value) :
    Machine Slot Owner Reader Watch Value Op :=
  {store := Store.initial slot value,
   shared := {
     root := 1,live := set (fun _ => false) 1 true
     hazard := fun _ => none,view := fun _ => none,watches := fun _ => none},
   drafts := fun _ => none, sealed := false}

theorem initial_machine_safe [DecidableEq Slot] (slot : Slot) (value : Value) :
    (Machine.initial (Owner := Owner) (Reader := Reader) (Watch := Watch) slot value).Safe apply := by
  refine ⟨initial_store_safe slot value,?_,rfl,rfl,?_⟩
  · exact ⟨⟨by simp [Machine.initial,set],by intro r v h; cases h⟩,
      by intro w window h; cases h⟩
  · intro i d h; cases h

theorem real_time_order {invokeA commitA returnA invokeB commitB returnB : Nat}
    (insideA : invokeA ≤ commitA ∧ commitA ≤ returnA)
    (insideB : invokeB ≤ commitB ∧ commitB ≤ returnB)
    (precedes : returnA < invokeB) : commitA < commitB := by omega

end Locus
