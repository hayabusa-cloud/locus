import Locus.Provision
import Locus.Visits

namespace Locus

-- A request fixes the invocation arguments while leaving its CAS base and
-- the slot and birth version selected by Insert to the successful attempt.
structure Request (Watch Value Op : Type) where
  cut : Cut Watch
  accepts : Value → Op → Prop

structure Program (Slot Owner Watch Value Op Row : Type) where
  layout : Layout Slot Owner Watch
  apply : Value → Op → Value
  cut : Op → Cut Watch
  rows : Watch → Value → Op → List Row
  visits : Watch → Value → Op → List (Option Row)
  lease : Owner → Option Watch
  admit : Nat → Value → Op → Prop
  invocable : Request Watch Value Op → Prop

def Program.rights (p : Program Slot Owner Watch Value Op Row) (calls : Owner → Request Watch Value Op) :
    Rights Owner Watch := ⟨p.lease,fun a => (calls a).cut⟩

-- Selecting the raw watch slot precedes the represented activation request.
-- Closed registrations keep their slot until the lease is released.
def Program.Selects (p : Program Slot Owner Watch Value Op Row)
    (s : Shared Reader Watch) (pool : List (Owner × Writer)) (calls : Owner → Request Watch Value Op) :
    Cut Watch → Prop
  | .activate w => w ∈ p.layout.watchKeys ∧ s.watches w = none ∧
      ∀ a, Pending pool a → (calls a).cut ≠ .activate w
  | _ => True

def Program.Opening (p : Program Slot Owner Watch Value Op Row)
    (m : Machine Slot Owner Reader Watch Value Op) (cut : Cut Watch) : Prop :=
  ∀ w, cut = .activate w → w ∈ p.layout.watchKeys ∧
    ∃ j o, p.lease o = some w ∧ (m.store.cells j).owner = some o

structure Program.Eligible (p : Program Slot Owner Watch Value Op Row)
    (m : Machine Slot Owner Reader Watch Value Op) (cut : Cut Watch) : Prop where
  openHead : m.sealed = false
  finalized : (m.store.cells (m.store.location m.store.root)).mark = .committed m.store.root
  enabled : cut.Enabled m.shared
  version : m.store.root+1 ≤ p.layout.versionLimit cut
  reserve : p.Opening m cut

-- Reasons are checked after admission. Capacity may have been observed one
-- ordinary address at a time. A private candidate already held by this actor
-- ends the ordinary scan and cannot itself justify a capacity return.
inductive ReturnCause (p : Program Slot Owner Watch Value Op Row) (actor : Owner)
    (req : Request Watch Value Op) (m : Machine Slot Owner Reader Watch Value Op)
    (base : Nat) (misses : Misses Owner Slot) : Prop
  | sealed (h : m.sealed = true)
  | disabled (h : ¬ req.cut.Enabled m.shared)
  | version (h : p.layout.versionLimit req.cut < base+1)
  | request (h : ¬ ∃ op, req.accepts (m.store.value base) op ∧ p.admit (base+1) (m.store.value base) op)
  | capacity (scans : req.cut.scans = true) (empty : ∀ i, (m.store.cells i).owner ≠ some actor)
      (blocked : ∀ i, p.layout.sealLane i = none → (actor,i) ∈ misses ∨ m.Obstructed base i)

-- Finite preparation cannot run down its last unit without obtaining the
-- destination or observing a return cause. Ready names the actual legal draft.
def Program.Staged (p : Program Slot Owner Watch Value Op Row) (a : Owner)
    (calls : Owner → Request Watch Value Op) (m : Machine Slot Owner Reader Watch Value Op)
    (writer : Writer) (misses : Misses Owner Slot) : Prop :=
  match writer.phase with
  | .prepare 0 => ReturnCause p a (calls a) m writer.expected misses ∨
      ∃ i o, (m.store.cells i).owner = some o ∧ (p.rights calls).Publishes a o (calls a).cut ∧
        p.layout.Allows a (calls a).cut i
  | .publish => ∃ i d, m.drafts i = some d ∧ d.base = writer.expected ∧
      (calls a).cut = p.cut d.input ∧ (p.rights calls).Publishes a d.owner (p.cut d.input) ∧
      p.layout.Allows a (p.cut d.input) i ∧ (calls a).accepts (m.store.value d.base) d.input ∧
      p.admit (d.base+1) (m.store.value d.base) d.input ∧
      (writer.expected = m.store.root → p.Eligible m (p.cut d.input))
  | _ => True

-- A repeat Close on a retained registration gives back its unused frame.
def Program.CloseClear (p : Program Slot Owner Watch Value Op Row) (intent : Cut Watch)
    (m : Machine Slot Owner Reader Watch Value Op) : Prop :=
  ∀ w win, intent = .close w → m.shared.watches w = some win → win.closed.isSome →
    ∀ i o, p.lease o = some w → (m.store.cells i).owner ≠ some o

-- A newly charged watch frame belongs to an opener before registration.
def Program.NewReserves (p : Program Slot Owner Watch Value Op Row) (intent : Cut Watch)
    (m n : Machine Slot Owner Reader Watch Value Op) : Prop :=
  ∀ i o w, p.lease o = some w → (n.store.cells i).owner = some o →
    (m.store.cells i).owner ≠ some o → intent = .activate w ∧ m.shared.watches w = none

inductive End where
  | drain
  | cancel

inductive Action (Owner Watch Op Row : Type) where
  | invoke (actor : Owner) (intent : Cut Watch)
  | writer (actor : Owner) (op : Option Op) (returned : Bool)
  | passive
  | read (watch : Watch) (version : Nat) (rows : List Row) (used budget room : Nat)
  | advance (watch : Watch) (version : Nat)
  | giveBack (watch : Watch)
  | release (watch : Watch) (cut : Nat) (how : End)

def Phase.done : Phase → Bool
  | .returned => true
  | _ => false

def Action.publication : Action Owner Watch Op Row → Option Op
  | .writer _ op _ => op
  | _ => none

def Action.admission : Action Owner Watch Op Row → Bool
  | .invoke .. => true
  | _ => false

def Action.active : Action Owner Watch Op Row → Bool
  | .writer .. => true
  | _ => false

def Action.output [DecidableEq Watch] (w : Watch) (v : Nat) : Action Owner Watch Op Row → List Row
  | .read who version rows _ _ _ => if who = w ∧ version = v then rows else []
  | _ => []

structure Executable (Slot Owner Reader Watch Value Op Row : Type) extends Protocol Slot Owner Reader Watch Value Op where
  cursors : Cursors Watch Row
  calls : Owner → Request Watch Value Op
  misses : Misses Owner Slot

def Executable.initial [DecidableEq Slot] (slot : Slot) (value : Value) (lanes : List Owner) :
    Executable Slot Owner Reader Watch Value Op Row :=
  ⟨⟨Machine.initial slot value,lanes.map (fun a => (a,⟨1,.returned⟩))⟩,
    (fun _ _ => .start []),(fun _ => ⟨.keep,fun _ _ => False⟩),[]⟩

section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "M" => Machine Slot Owner Reader Watch Value Op
local notation "X" => Executable Slot Owner Reader Watch Value Op Row
local notation "A" => Action Owner Watch Op Row

-- Each constructor determines the physical change, selected actor, consumer
-- response and successor cursor together. Cursors and returned rows are proof state.
inductive Executable.Step (p : Program Slot Owner Watch Value Op Row) (bound : Nat) : X → A → X → Prop
  | invoke (m : M) (book : Cursors Watch Row) (calls : Owner → Request Watch Value Op)
      (actor : Owner) (front back : List (Owner × Writer)) (old : Nat) (request : Request Watch Value Op)
      (lane : p.lease actor = none) (available : ¬ Pending (front ++ (actor,⟨old,.returned⟩)::back) actor)
      (input : p.invocable request)
      (selected : p.Selects m.shared (front ++ (actor,⟨old,.returned⟩)::back) calls request.cut) {misses : Misses Owner Slot} :
      Step p bound ⟨⟨m,front ++ (actor,⟨old,.returned⟩)::back⟩,book,calls,misses⟩ (.invoke actor request.cut)
        ⟨⟨m,front ++ (actor,⟨m.store.root,.acquire⟩)::back⟩,book,set calls actor request,clearMisses actor misses⟩
  | localWork (m n : M) (book : Cursors Watch Row) (actor : Owner) (front back : List (Owner × Writer))
      {calls : Owner → Request Watch Value Op}
      (control : WriterStep m.store.root bound old false next)
      (physical : Machine.Step p.apply m none n) (windows : n.shared.watches = m.shared.watches)
      (access : WriterAccess (p.rights calls) actor next m n)
      (keep : ∀ w i o, OpenWatch m.shared w → p.lease o = some w →
        (m.store.cells i).owner = some o → (n.store.cells i).owner = some o)
      {misses after : Misses Owner Slot}
      (claims : p.layout.Claims actor (calls actor).cut m n)
      (scan : ScanStep p.layout actor (calls actor).cut m misses old next n after)
      (outcome : next.phase = .returned → old.phase ≠ .publish ∧
        ReturnCause p actor (calls actor) m old.expected misses)
      (staged : p.Staged actor calls n next after)
      (pins : n.shared.hazard = m.shared.hazard ∧ n.shared.view = m.shared.view)
      (cleanup : next.phase = .returned → p.CloseClear (calls actor).cut n)
      (charges : p.NewReserves (calls actor).cut m n) :
      Step p bound ⟨⟨m,front ++ (actor,old)::back⟩,book,calls,misses⟩ (.writer actor none next.phase.done)
        ⟨⟨n,front ++ (actor,next)::back⟩,book,calls,after⟩
  | publish (m : M) (book : Cursors Watch Row) (actor : Owner) (front back : List (Owner × Writer))
      {calls : Owner → Request Watch Value Op}
      (i : Slot) (d : Draft Owner Op) (draft : m.drafts i = some d)
      (openHead : m.sealed = false) (matched : d.base = m.store.root)
      (finalized : (m.store.cells (m.store.location m.store.root)).mark = .committed m.store.root)
      (enabled : (p.cut d.input).Enabled m.shared)
      (intent : (calls actor).cut = p.cut d.input)
      (charge : (p.rights calls).Publishes actor d.owner (p.cut d.input))
      (access : WriterAccess (p.rights calls) actor ⟨m.store.root,.returned⟩ m
        ((m.commit p.apply i d (p.cut d.input).seals).cut (p.cut d.input)))
      (visits : Watch → List (Option Row))
      (issued : ∀ w, (visits w).filterMap id = p.rows w m.observe d.input)
      (request : (calls actor).accepts m.observe d.input)
      (legal : p.admit (m.store.root+1) m.observe d.input)
      (reserve : p.Opening m (p.cut d.input))
      {misses : Misses Owner Slot}
      (address : p.layout.Allows actor (p.cut d.input) i)
      (version : m.store.root+1 ≤ p.layout.versionLimit (p.cut d.input))
      (cost : ∀ w, (visits w).length ≤ p.layout.visits w (p.cut d.input) ∧
        ((p.cut d.input).Decoded m.shared w → visits w ≠ []))
      (walk : ∀ w, (p.cut d.input).Decoded m.shared w → visits w = p.visits w m.observe d.input) :
      Step p bound ⟨⟨m,front ++ (actor,⟨m.store.root,.publish⟩)::back⟩,book,calls,misses⟩
        (.writer actor (some d.input) true)
        ⟨⟨(m.commit p.apply i d (p.cut d.input).seals).cut (p.cut d.input),
            front ++ (actor,⟨m.store.root,.returned⟩)::back⟩,issue book (m.store.root+1) visits,calls,clearMisses actor misses⟩
  | passive (m n : M) (pool : List (Owner × Writer)) (book : Cursors Watch Row)
      {calls : Owner → Request Watch Value Op}
      (physical : Environment.Step p.apply m n) (windows : n.shared.watches = m.shared.watches)
      (owners : ∀ i, (n.store.cells i).owner = (m.store.cells i).owner) {misses : Misses Owner Slot} :
      Step p bound ⟨⟨m,pool⟩,book,calls,misses⟩ .passive ⟨⟨n,pool⟩,book,calls,misses⟩
  | read (x : X) (w : Watch) (win : Window) (found : x.machine.shared.watches w = some win)
      (needed : win.Needs x.machine.shared.root win.lower) (nonterminal : win.closed ≠ some win.lower)
      (visits tail : List (Option Row)) (work : visits ≠ [])
      (split : (x.cursors w win.lower).remaining = visits ++ tail)
      (budget room : Nat) (charged : visits.length ≤ budget)
      (buffer : 0 < room ∧ (visits.filterMap id).length ≤ room)
      (stop : tail ≠ [] → visits.length = budget ∨ (visits.filterMap id).length = room)
      (spaceLeft : (visits.dropLast.filterMap id).length < room) :
      Step p bound x (.read w win.lower (visits.filterMap id) visits.length budget room)
        {x with cursors := consume x.cursors w win.lower visits tail}
  | advance (x : X) (w : Watch) (win : Window) (found : x.machine.shared.watches w = some win)
      (needed : win.Needs x.machine.shared.root win.lower) (nonterminal : win.closed ≠ some win.lower)
      (finished : (x.cursors w win.lower).remaining = []) :
      Step p bound x (.advance w win.lower)
        {x with machine := {x.machine with shared := {x.machine.shared with
          watches := set x.machine.shared.watches w (some {win with lower := win.lower+1})}}}
  | giveBack (x : X) (w : Watch) (win : Window) (found : x.machine.shared.watches w = some win)
      (closed : win.closed.isSome) (i : Slot) (o : Owner) (lease : p.lease o = some w)
      (held : (x.machine.store.cells i).owner = some o) :
      Step p bound x (.giveBack w)
        {x with machine := x.machine.reuse i ⟨.free,(x.machine.store.cells i).payload,none⟩ x.machine.shared}
  | release (x : X) (w : Watch) (win : Window) (cut : Nat) (how : End)
      (found : x.machine.shared.watches w = some win) (closed : win.closed = some cut)
      (terminal : how = .drain → win.lower = cut)
      (clear : ∀ i o, p.lease o = some w → (x.machine.store.cells i).owner ≠ some o) :
      Step p bound x (.release w cut how)
        {x with machine := {x.machine with shared := {x.machine.shared with watches := set x.machine.shared.watches w none}}}

variable {calls : Owner → Request Watch Value Op} {misses : Misses Owner Slot}

theorem executable_commit (m : M) (book : Cursors Watch Row) (actor : Owner) (front back : List (Owner × Writer))
    (i : Slot) (d : Draft Owner Op) (safe : m.Safe p.apply) (draft : m.drafts i = some d)
    (openHead : m.sealed = false) (matched : d.base = m.store.root)
    (finalized : (m.store.cells (m.store.location m.store.root)).mark = .committed m.store.root)
    (enabled : (p.cut d.input).Enabled m.shared) (lane : p.lease actor = none)
    (intent : (calls actor).cut = p.cut d.input) (charge : (p.rights calls).Publishes actor d.owner (p.cut d.input))
    (borrowed : d.owner ≠ actor → ∀ j, (m.store.cells j).owner ≠ some actor)
    (visits : Watch → List (Option Row)) (issued : ∀ w, (visits w).filterMap id = p.rows w m.observe d.input)
    (request : (calls actor).accepts m.observe d.input)
    (legal : p.admit (m.store.root+1) m.observe d.input)
    (reserve : p.Opening m (p.cut d.input))
    (address : p.layout.Allows actor (p.cut d.input) i)
    (version : m.store.root+1 ≤ p.layout.versionLimit (p.cut d.input))
    (cost : ∀ w, (visits w).length ≤ p.layout.visits w (p.cut d.input) ∧
      ((p.cut d.input).Decoded m.shared w → visits w ≠ []))
      (walk : ∀ w, (p.cut d.input).Decoded m.shared w → visits w = p.visits w m.observe d.input) :
    Executable.Step p bound ⟨⟨m,front ++ (actor,⟨m.store.root,.publish⟩)::back⟩,book,calls,misses⟩
      (.writer actor (some d.input) true) ⟨⟨(m.commit p.apply i d (p.cut d.input).seals).cut (p.cut d.input),
        front ++ (actor,⟨m.store.root,.returned⟩)::back⟩,issue book (m.store.root+1) visits,calls,clearMisses actor misses⟩ :=
  .publish m book actor front back i d draft openHead matched finalized enabled intent charge
    (commit_access (p.rights calls) m actor i d _ lane safe draft intent charge enabled borrowed) visits issued request legal reserve address version cost walk

theorem executable_rollback (m : M) (book : Cursors Watch Row) (actor : Owner) (front back : List (Owner × Writer))
    (base : Nat) (stale : base ≠ m.store.root) (i : Slot) (held : (m.store.cells i).owner = some actor)
    (safe : m.store.Safe) (lane : p.lease actor = none)
    (leases : ∀ j o w, (m.store.cells j).owner = some o → (p.rights calls).Permits actor o →
      p.lease o = some w → Registered m.shared w) :
    Executable.Step p bound ⟨⟨m,front ++ (actor,⟨base,.publish⟩)::back⟩,book,calls,misses⟩ (.writer actor none false)
      ⟨⟨m.reuse i ⟨.free,(m.store.cells i).payload,none⟩ m.shared,
        front ++ (actor,⟨base,.acquire⟩)::back⟩,book,calls,clearMisses actor misses⟩ :=
  .localWork _ _ _ actor front back (.retry base stale) (.abort _ i actor held) rfl
    (abort_access (p.rights calls) m i actor _ lane safe held leases) (by
      intro w j o _ tag prior
      have diff : j ≠ i := by
        rintro rfl
        cases Option.some.inj (held.symm.trans prior)
        simp_all
      simpa [Machine.reuse,Store.reuse,Locus.set,diff] using prior)
    (by
      intro j o own fresh
      by_cases h : j = i <;> simp_all [Machine.reuse,Store.reuse,Locus.set])
    .reset (by intro h; cases h) trivial ⟨rfl,rfl⟩ (by intro h; cases h) (by
      intro j o w _ charge absent
      by_cases same : j = i <;> simp_all [Machine.reuse,Store.reuse,Locus.set])

theorem Executable.Step.project {x y : X} (step : Executable.Step p bound x act y) (within : act.admission = false) :
    Protocol.Step p.apply p.cut bound x.toProtocol y.toProtocol act.publication act.active := by
  cases step with
  | invoke => cases within
  | localWork _ _ _ actor front back control physical windows _ =>
    exact .writer actor (.localWork physical windows) (writers_at control front back actor)
  | publish m _ actor front back i d draft openHead matched final enabled =>
    exact .writer actor (.publish m i d draft openHead matched final enabled) (writers_commit front back actor)
  | passive _ _ pool _ physical => exact .environment physical pool
  | read x => exact .environment (.idle _) x.writers
  | advance x w win found needed nonterminal _ =>
    exact .environment (.client _ (.advance _ w win found needed nonterminal)) x.writers
  | giveBack x _ _ _ _ i o _ held =>
    exact .environment (.giveBack _ i o held) x.writers
  | release x w win cut _ found closed =>
    exact .environment (.client _ (.release _ w win found (by simp [closed]))) x.writers

inductive Executable.Run (p : Program Slot Owner Watch Value Op Row) (bound : Nat) : X → List A → X → Prop
  | refl (x) : Run p bound x [] x
  | next (step : Step p bound x a y) (rest : Run p bound y acts z) : Run p bound x (a::acts) z

theorem executable_lifecycle {x y : X} (step : Executable.Step p bound x act y) :
    Lifecycle.Step p.apply p.cut x.machine act.publication y.machine := by
  cases h : act.admission
  · exact protocol_lifecycle (step.project h)
  · cases step <;> first | exact .localWork (.idle _) rfl | cases h

theorem Executable.Run.project {x y : X} (run : Executable.Run p bound x acts y) :
    Lifecycle.Run p.apply p.cut x.machine (acts.map Action.publication) y.machine := by
  induction run with
  | refl => exact .refl _
  | next step _ ih => exact .next (executable_lifecycle step) ih

theorem executable_refines {x y : X} (safe : x.machine.Safe p.apply) (step : Executable.Step p bound x act y) :
    y.machine.Safe p.apply ∧ y.machine.observe = applyOutput p.apply x.machine.observe act.publication ∧
    (act.admission = false → x.machine.store.root = y.machine.store.root →
      writerRank y.machine.store.root bound y.writers + (if act.active then 1 else 0) ≤
        writerRank x.machine.store.root bound x.writers) := by
  obtain ⟨ok,view⟩ := lifecycle_step_refines safe (executable_lifecycle step)
  exact ⟨ok,view,fun within => (protocol_refines safe (step.project within)).2.2⟩

theorem executable_trace_refines {x y : X} (safe : x.machine.Safe p.apply) (run : Executable.Run p bound x acts y) :
    y.machine.Safe p.apply ∧ y.machine.observe = (acts.map Action.publication).foldl (applyOutput p.apply) x.machine.observe :=
  lifecycle_trace_refines safe run.project

theorem executable_root_change {x y : X} (step : Executable.Step p bound x act y) :
    y.machine.store.root = x.machine.store.root + (if act.publication.isSome then 1 else 0) := by
  have law {m n : Machine Slot Owner Reader Watch Value Op} {op : Option Op}
      (physical : Lifecycle.Step p.apply p.cut m op n) :
      n.store.root = m.store.root + (if op.isSome then 1 else 0) := by
    cases physical with
    | localWork one _ => cases one <;> rfl
    | client | publish => rfl
  exact law (executable_lifecycle step)

theorem executable_invocation {x y : X} (step : Executable.Step p bound x (.invoke actor cut) y) :
    y.machine = x.machine ∧ y.cursors = x.cursors ∧ ¬ Pending x.writers actor ∧
      Pending y.writers actor ∧ p.invocable (y.calls actor) ∧ (y.calls actor).cut = cut ∧
      ∀ o, o ≠ actor → y.calls o = x.calls o := by
  cases step with
  | invoke m _ calls actor front back old request lane available input =>
    refine ⟨rfl,rfl,available,⟨(⟨m.store.root,.acquire⟩ : Writer),by simp,by intro h; cases h⟩,?_,?_,?_⟩
    · simpa [set] using input
    · simp [set]
    · intro o other; simp [set,other]

-- The request seen by a response is the one installed for that lane,
-- even when other writers are admitted during the call.
theorem executable_request_interval {x y : X} (run : Executable.Run p bound x acts y)
    (within : ∀ cut, Action.invoke actor cut ∉ acts) : y.calls actor = x.calls actor := by
  induction run with
  | refl => rfl
  | @next _ act _ _ _ step _ ih =>
    apply Eq.trans (ih (fun c member => within c (.tail _ member)))
    cases step with
    | invoke _ _ _ other _ _ _ req =>
      have diff : actor ≠ other := by rintro rfl; exact within req.cut (.head _)
      simp [set,diff]
    | _ => rfl

theorem executable_admitted {x y : X} (step : Executable.Step p bound x (.writer actor (some op) done) y) :
    (x.calls actor).accepts x.machine.observe op ∧ p.admit (x.machine.store.root+1) x.machine.observe op := by
  cases step with | publish => exact ⟨by assumption,by assumption⟩

theorem executable_activation {x y : X} (step : Executable.Step p bound x act y)
    (empty : x.machine.shared.watches w = none) (found : y.machine.shared.watches w = some win) :
    ∃ op, act.publication = some op ∧ act.active = true ∧ p.cut op = .activate w ∧ x.machine.sealed = false ∧
      y.machine.store.root = x.machine.store.root + 1 ∧ win = ⟨y.machine.shared.root,y.machine.shared.root,none⟩ := by
  obtain ⟨op,pub,tag,rest⟩ := lifecycle_activation (executable_lifecycle step) empty found
  exact ⟨op,pub,by cases act <;> simp_all [Action.publication,Action.active],tag,rest⟩

theorem executable_sealed_absent {x y : X} (run : Executable.Run p bound x acts y)
    (sealed : x.machine.sealed = true) (absent : x.machine.shared.watches w = none) :
    y.machine.shared.watches w = none := by
  induction run with
  | refl => exact absent
  | @next _ _ mid _ _ step _ ih =>
    apply ih (lifecycle_sealed_quiet sealed (executable_lifecycle step)).1
    cases found : mid.machine.shared.watches w with
    | none => rfl
    | some win => obtain ⟨_,_,_,_,openHead,_⟩ := executable_activation step absent found; simp_all

theorem executable_trace_closed_windows {x y : X} (run : Executable.Run p bound x acts y)
    (initial : x.machine.WindowsClosed) : y.machine.WindowsClosed := by
  induction run with
  | refl => exact initial
  | next step _ ih => exact ih (lifecycle_closed_windows (executable_lifecycle step) initial)

theorem executable_fixed_head_bound (run : Nat → X) (actions : Nat → A) (safe : (run 0).machine.Safe p.apply)
    (steps : ∀ n, Executable.Step p bound (run n) (actions n) (run (n+1)))
    (within : ∀ n, (actions n).admission = false)
    (fixed : ∀ n, (run n).machine.store.root = root) (n : Nat) :
    (run n).machine.Safe p.apply ∧ writerSteps (fun i => (actions i).active) n +
      writerRank root bound (run n).writers ≤ writerRank root bound (run 0).writers :=
  protocol_fixed_head_bound (fun i => (run i).toProtocol) _ _ safe (fun i => (steps i).project (within i)) fixed n

theorem executable_control_progress (run : Nat → X) (actions : Nat → A) (safe : (run 0).machine.Safe p.apply)
    (steps : ∀ n, Executable.Step p bound (run n) (actions n) (run (n+1)))
    (within : ∀ n, (actions n).admission = false)
    (fixed : ∀ n, (run n).machine.store.root = root)
    (continuing : ∀ k, ∃ n, k < writerSteps (fun i => (actions i).active) n) : False :=
  protocol_control_progress (fun i => (run i).toProtocol) _ _ safe (fun i => (steps i).project (within i)) fixed continuing

end
end Locus
