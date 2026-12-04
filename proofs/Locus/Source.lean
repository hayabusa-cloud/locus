import Locus.Registration
import Locus.Work
import Locus.Demand

namespace Locus

-- A concrete lane has one hazard slot. All other slots serve snapshot leases.
structure Protection (Owner Reader : Type) where
  owner : Reader → Option Owner
  unique : ∀ r s a, owner r = some a → owner s = some a → r = s

inductive Pin where
  | announce (version : Nat)
  | validate
  | forget
  | clear
  deriving DecidableEq

def Pin.Allowed (op : Pin) (m : Memory Reader) (r : Reader) : Prop :=
  match op with
  | .announce _ => m.view r = none
  | .validate => m.hazard r = some m.root
  | .forget | .clear => True

def Pin.apply [DecidableEq Reader] (op : Pin) (m : Memory Reader) (r : Reader) : Memory Reader :=
  match op with
  | .announce v => {m with hazard := set m.hazard r (some v)}
  | .validate => {m with view := set m.view r (some m.root)}
  | .forget => {m with view := set m.view r none}
  | .clear => {m with hazard := set m.hazard r none, view := set m.view r none}

private theorem pin_step [DecidableEq Reader] {op : Pin} {m : Memory Reader} {r : Reader} (ok : op.Allowed m r) : Memory.Step m (op.apply m r) := by
  cases op with
  | announce v => exact .announce _ _ v ok
  | validate => exact .validate _ _ ok
  | forget => exact .forget _ _
  | clear => exact .release _ _

inductive Reply (Watch : Type) where
  | published (version : Nat)
  | closed (watch : Watch) (cut : Nat)
  | unpublished
  deriving DecidableEq

-- A completed computation can still hold its lane. After deferred cleanup,
-- the private response can be received even if the lane has been reused.
structure Source (Slot Owner Reader Watch Value Op Row : Type) where
  core : Executable Slot Owner Reader Watch Value Op Row
  serial : Nat
  lanes : Owner → Option (Nat × Option (Reply Watch))
  leases : Reader → Nat
  replies : List (Nat × Reply Watch)

inductive CallEvent (Owner Reader Watch Op Row : Type) where
  | action (act : Action Owner Watch Op Row)
  | claim (slot : Reader) (lease : Nat)
  | protect (slot : Reader) (op : Pin)
  | release (slot : Reader) (lease : Nat)
  | leave (lane : Owner) (ticket : Nat) (outcome : Reply Watch)
  | respond (ticket : Nat) (outcome : Reply Watch)
  | wouldBlock
  | sealed (cut : Nat)
  | closed (watch : Watch) (cut : Nat)

def CallEvent.project : CallEvent Owner Reader Watch Op Row → Action Owner Watch Op Row
  | .action act => act
  | _ => .passive

-- The watch owner cannot finish another Close during its Read.
def CallEvent.DuringRead (w : Watch) : CallEvent Owner Reader Watch Op Row → Prop
  | .closed other _ | .leave _ _ (.closed other _) | .respond _ (.closed other _) => other ≠ w
  | _ => True

namespace Source
section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row} {slots : Protection Owner Reader}
local notation "S" => Source Slot Owner Reader Watch Value Op Row
local notation "X" => Executable Slot Owner Reader Watch Value Op Row
local notation "E" => CallEvent Owner Reader Watch Op Row

def initial (slot : Slot) (seed : Value) (lanes : List Owner) : S :=
  ⟨.initial slot seed lanes,0,fun _ => none,fun _ => 0,[]⟩

def protect (x : X) (r : Reader) (op : Pin) : X :=
  {x with machine := {x.machine with shared := {x.machine.shared with
    toMemory := op.apply x.machine.shared.toMemory r}}}

private theorem passive_pin (x : X) (ok : op.Allowed x.machine.shared.toMemory r) :
    Executable.Step p bound x .passive (protect x r op) := by
  exact .passive x.machine _ x.writers x.cursors
    (.client _ (.access _ _ (pin_step ok) (by cases op <;> rfl) (by cases op <;> rfl))) rfl (fun _ => rfl)

private theorem idle (x : X) : Executable.Step p bound x .passive x :=
  .passive _ _ _ _ (.idle _) rfl (fun _ => rfl)

def verdict (x y : X) (actor : Owner) (op : Option Op) : Reply Watch :=
  match (x.calls actor).cut with
  | .close w =>
    match (y.machine.shared.watches w).bind Window.closed with
    | some c => .closed w c
    | none => .unpublished
  | _ => if op.isSome then .published y.machine.store.root else .unpublished

def Settled (s : S) : Prop :=
  s.core.machine.sealed = true ∧ (∀ a, s.lanes a = none) ∧
    (∀ r, s.leases r % 4 = 0) ∧ ∀ w, s.core.machine.shared.watches w = none

inductive Step (p : Program Slot Owner Watch Value Op Row) (slots : Protection Owner Reader) (bound : Nat) :
    S → E → S → Prop
  | invoke (s : S) (step : Executable.Step p bound s.core (.invoke a c) y) (free : s.lanes a = none) :
      Step p slots bound s (.action (.invoke a c))
        {s with core := y, serial := s.serial+1, lanes := set s.lanes a (some (s.serial+1,none))}
  | writer (s : S) (step : Executable.Step p bound s.core (.writer a op done) y)
      (active : s.lanes a = some (ticket,none)) :
      Step p slots bound s (.action (.writer a op done))
        {s with core := y, lanes := if done then set s.lanes a (some (ticket,some (verdict s.core y a op))) else s.lanes}
  | observe (s : S) (step : Executable.Step p bound s.core act y)
      (outside : act.active = false ∧ act.admission = false)
      (pins : y.machine.shared.hazard = s.core.machine.shared.hazard ∧ y.machine.shared.view = s.core.machine.shared.view) :
      Step p slots bound s (.action act) {s with core := y}
  | claim (s : S) (r : Reader) (snapshot : slots.owner r = none)
      (openHead : s.core.machine.sealed = false)
      (free : s.leases r % 4 = 0) (room : s.leases r < 2^64-4) :
      Step p slots bound s (.claim r (s.leases r+1)) {s with leases := set s.leases r (s.leases r+1)}
  | snapshot (s : S) (r : Reader) (op : Pin) (snapshot : slots.owner r = none)
      (active : s.leases r % 4 = 1) (fresh : s.core.machine.shared.view r = none)
      (openHead : op = .validate → s.core.machine.sealed = false)
      (ok : op.Allowed s.core.machine.shared.toMemory r) :
      Step p slots bound s (.protect r op) {s with core := protect s.core r op}
  | lane (s : S) (r : Reader) (op : Pin) (owner : slots.owner r = some a)
      (active : s.lanes a = some (ticket,result))
      (cleanup : result.isSome → op = .clear ∧
        (s.core.machine.shared.hazard r ≠ none ∨ s.core.machine.shared.view r ≠ none))
      (ok : op.Allowed s.core.machine.shared.toMemory r) :
      Step p slots bound s (.protect r op) {s with core := protect s.core r op}
  | release (s : S) (r : Reader) (lease : Nat) (snapshot : slots.owner r = none)
      (same : s.leases r = lease) (active : lease % 4 = 1) :
      Step p slots bound s (.release r lease) {s with core := protect s.core r .clear, leases := set s.leases r (lease+3)}
  | leave (s : S) (a : Owner) (ticket : Nat) (outcome : Reply Watch)
      (decided : s.lanes a = some (ticket,some outcome))
      (clear : ∀ r, slots.owner r = some a → s.core.machine.shared.hazard r = none ∧ s.core.machine.shared.view r = none) :
      Step p slots bound s (.leave a ticket outcome)
        {s with lanes := set s.lanes a none, replies := (ticket,outcome)::s.replies}
  | respond (s : S) (ticket : Nat) (outcome : Reply Watch) (front back : List (Nat × Reply Watch))
      (ready : s.replies = front ++ (ticket,outcome)::back) :
      Step p slots bound s (.respond ticket outcome) {s with replies := front ++ back}
  | wouldBlock (s : S) (openHead : s.core.machine.sealed = false)
      (busy : ∀ a wr, (a,wr) ∈ s.core.writers → (s.lanes a).isSome) :
      Step p slots bound s .wouldBlock s
  | sealed (s : S) (sealed : s.core.machine.sealed = true) :
      Step p slots bound s (.sealed s.core.machine.store.root) s
  | closed (s : S) (w : Watch) (win : Window) (cut : Nat) (live : s.core.machine.shared.watches w = some win)
      (known : win.closed = some cut)
      (clear : ∀ i o, p.lease o = some w → (s.core.machine.store.cells i).owner ≠ some o) :
      Step p slots bound s (.closed w cut) s

theorem Step.project {x y : S} (step : Step p slots bound x event y) :
    Executable.Step p bound x.core event.project y.core := by
  cases step with
  | invoke _ h _ | writer _ h _ | observe _ h _ _ => exact h
  | snapshot _ _ _ _ _ _ _ ok | lane _ _ _ _ _ _ ok => exact passive_pin _ ok
  | release => exact passive_pin _ (op := .clear) trivial
  | _ => exact idle _

inductive Run (p : Program Slot Owner Watch Value Op Row) (slots : Protection Owner Reader) (bound : Nat) :
    S → List E → S → Prop
  | refl (s) : Run p slots bound s [] s
  | next (step : Step p slots bound s event y) (rest : Run p slots bound y tail z) :
      Run p slots bound s (event::tail) z

theorem Run.project {x y : S} (run : Run p slots bound x events y) :
    Executable.Run p bound x.core (events.map CallEvent.project) y.core := by
  induction run with
  | refl => exact .refl _
  | next step _ ih => exact .next step.project ih

theorem Run.append {x y z : S} (before : Run p slots bound x left y) (after : Run p slots bound y right z) :
    Run p slots bound x (left ++ right) z := by
  induction before with
  | refl => exact after
  | next step _ ih => exact .next step (ih after)

theorem Run.reply_origin {x y : S} (run : Run p slots bound x events y) (ready : (ticket,outcome) ∈ y.replies) :
    (ticket,outcome) ∈ x.replies ∨ ∃ a, CallEvent.leave a ticket outcome ∈ events := by
  induction run with
  | refl => exact .inl ready
  | next step _ ih =>
    rcases ih ready with prior | ⟨a,later⟩
    · cases step with
      | leave s a who reply decided clear =>
        rcases List.mem_cons.mp prior with same | old
        · cases same; exact .inr ⟨a,.head _⟩
        · exact .inl old
      | respond s who reply front back present =>
        left; rw [present]; rcases List.mem_append.mp prior with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (.tail _ h)
      | _ => exact .inl prior
    · exact .inr ⟨a,.tail _ later⟩

def Holds (s : S) (r : Reader) (lease version : Nat) : Prop :=
  s.leases r = lease ∧ lease % 4 = 1 ∧ s.core.machine.shared.view r = some version

private theorem writer_pins {x y : X} (step : Executable.Step p bound x (.writer a op done) y) :
    y.machine.shared.view = x.machine.shared.view ∧ y.machine.shared.hazard = x.machine.shared.hazard := by
  cases step with
  | localWork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pins => exact pins.symm
  | publish m book actor front back i d =>
    cases e : p.cut d.input <;> simp [Machine.cut,Cut.apply,Machine.commit]

omit [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Watch] in
private theorem protect_other (x : X) (op : Pin) (different : r ≠ q) :
    (protect x q op).machine.shared.view r = x.machine.shared.view r := by
  cases op <;> simp [protect,Pin.apply,Locus.set,different]

theorem Step.holds {x y : S} (step : Step p slots bound x event y)
    (snapshot : slots.owner r = none) (held : x.Holds r gen v) (keep : event ≠ .release r gen) :
    y.Holds r gen v := by
  obtain ⟨lease,active,view⟩ := held
  cases step with
  | invoke s h free => exact ⟨lease,active,(executable_invocation h).1 ▸ view⟩
  | writer s h live => exact ⟨lease,active,(congrFun (writer_pins h).1 r).trans view⟩
  | observe s h outside pins => exact ⟨lease,active,(congrFun pins.2 r).trans view⟩
  | claim s q _ _ free _ =>
    have diff : r ≠ q := by rintro rfl; rw [lease,active] at free; contradiction
    exact ⟨by simpa [Locus.set,diff] using lease,active,view⟩
  | snapshot s q op _ _ fresh _ _ =>
    have diff : r ≠ q := by rintro rfl; rw [view] at fresh; contradiction
    exact ⟨lease,active,(protect_other _ _ diff).trans view⟩
  | lane s q op owner _ _ _ =>
    have diff : r ≠ q := by rintro rfl; rw [snapshot] at owner; contradiction
    exact ⟨lease,active,(protect_other _ _ diff).trans view⟩
  | release s q ticket _ same _ =>
    have diff : r ≠ q := by rintro rfl; exact keep (by rw [←lease,←same])
    exact ⟨by simpa [Locus.set,diff] using lease,active,(protect_other _ _ diff).trans view⟩
  | leave | respond | wouldBlock | sealed | closed => exact ⟨lease,active,view⟩

theorem Run.holds {x y : S} (run : Run p slots bound x events y) (snapshot : slots.owner r = none)
    (held : x.Holds r gen v) (keep : .release r gen ∉ events) : y.Holds r gen v := by
  induction run with
  | refl => exact held
  | next step _ ih =>
    obtain ⟨diff,rest⟩ := List.ne_and_not_mem_of_not_mem_cons keep
    exact ih (step.holds snapshot held (Ne.symm diff)) rest

-- Both retention and the physical address follow from the owner's history.
theorem snapshot_payload {x y : S} (run : Run p slots bound x events y)
    (safe : x.core.machine.Safe p.apply) (snapshot : slots.owner r = none)
    (held : x.Holds r gen v) (keep : .release r gen ∉ events) :
    let cell := y.core.machine.store.cells (x.core.machine.store.location v)
    cell.payload = some (v,x.core.machine.store.value v) ∧ cell.owner = none := by
  have after := run.holds snapshot held keep
  have past := safe.physical.past v (authorized_live safe (.inl ⟨r,held.2.2⟩))
  have finalSafe := (executable_trace_refines safe run.project).1
  obtain ⟨_,addr,value⟩ := executable_past run.project past
  have payload := authorized_payload finalSafe (.inl ⟨r,after.2.2⟩)
  simpa only [addr,value] using payload

-- A subscription keeps an owed frame even if another writer advances the head.
theorem read_head_frame {x y : S} (run : Run p slots bound x events y)
    (safe : x.core.machine.Safe p.apply) (owed : y.core.machine.shared.Owes w x.core.machine.store.root) :
    let v := x.core.machine.store.root
    let cell := y.core.machine.store.cells (x.core.machine.store.location v)
    cell.payload = some (v,x.core.machine.store.value v) ∧ cell.owner = none := by
  have finalSafe := (executable_trace_refines safe run.project).1
  obtain ⟨_,addr,value⟩ := executable_past run.project (Nat.le_refl x.core.machine.store.root)
  have payload := authorized_payload finalSafe (.inr ⟨w,owed⟩)
  simpa only [addr,value] using payload

-- Each scan step sees the same unique tag for an earlier owed version.
theorem read_older_mark {x y : S} (run : Run p slots bound x events y)
    (safe : x.core.machine.Safe p.apply) (older : v < x.core.machine.store.root)
    (owed : y.core.machine.shared.Owes w v) (i : Slot) :
    (y.core.machine.store.cells i).mark = .committed v ↔ i = x.core.machine.store.location v := by
  have finalSafe := (executable_trace_refines safe run.project).1
  have forward := (executable_past run.project (Nat.le_refl x.core.machine.store.root)).1
  have addr := (executable_past run.project (Nat.le_of_lt older)).2.1
  have live := authorized_live finalSafe (.inr ⟨w,owed⟩)
  constructor
  · intro marked
    exact (finalSafe.physical.committed i v marked).2.symm.trans addr
  · rintro rfl
    rw [←addr]
    rcases (finalSafe.physical.resident v live).2.2 with marked | ⟨current,_⟩
    · exact marked
    · omega

theorem publication_busy {x y : S} (step : Step p slots bound x (.action (.writer a (some op) done)) y)
    (safe : x.core.machine.Safe p.apply) :
    ∃ ticket, x.lanes a = some (ticket,none) ∧ y.lanes a = some (ticket,some (verdict x.core y.core a (some op))) := by
  cases step with
  | writer s raw active =>
    have done := (executable_publication_returns safe raw).1
    exact ⟨_,active,by simp [done]⟩
  | observe _ _ outside _ => cases outside.1

theorem invoke_requires_free {x y : S} (step : Step p slots bound x (.action (.invoke a c)) y) :
    x.lanes a = none := by
  cases step with
  | invoke _ _ free => exact free
  | observe _ _ outside _ => cases outside.2

theorem repeat_close_decision {x y : S} (step : Step p slots bound x (.action (.writer a none true)) y)
    (request : (x.core.calls a).cut = .close w) (live : x.core.machine.shared.watches w = some win)
    (closed : win.closed = some c) :
    (∃ ticket, y.lanes a = some (ticket,some (.closed w c))) ∧ y.core.machine.shared.watches w = some win ∧
      (∀ i o, p.lease o = some w → (y.core.machine.store.cells i).owner ≠ some o) := by
  cases step with
  | writer s raw active =>
    obtain ⟨kept,clear⟩ := executable_repeat_close_clear raw request live closed
    exact ⟨⟨_,by simp [verdict,request,kept,closed]; rfl⟩,kept,clear⟩
  | observe _ _ outside _ => cases outside.1

theorem lane_released {x y : S} (step : Step p slots bound x (.leave a ticket outcome) y) :
    x.lanes a = some (ticket,some outcome) ∧ y.lanes a = none ∧ (ticket,outcome) ∈ y.replies := by
  cases step with
  | leave s a ticket outcome decided clear => exact ⟨decided,by simp,by simp⟩

theorem response_ready {x y : S} (step : Step p slots bound x (.respond ticket outcome) y) :
    (ticket,outcome) ∈ x.replies ∧ y.lanes = x.lanes := by
  cases step with
  | respond s ticket outcome front back ready => exact ⟨by simp [ready],rfl⟩

theorem response_origin {x y : S} {actors : List Owner} (run : Run p slots bound (initial slot seed actors) events x)
    (step : Step p slots bound x (.respond ticket outcome) y) :
    ∃ a, CallEvent.leave a ticket outcome ∈ events := by
  exact (run.reply_origin (response_ready step).1).resolve_left (by simp [initial])

-- Once the caller resumes after its decision, at most one pin clear is
-- needed before it can release the physical lane and receive its result.
theorem finish_decided {s : S} (owner : slots.owner r = some a)
    (decided : s.lanes a = some (ticket,some outcome)) :
    ∃ events y, Run p slots bound s events y ∧
      (events = [.leave a ticket outcome,.respond ticket outcome] ∨
       events = [.protect r .clear,.leave a ticket outcome,.respond ticket outcome]) ∧
      y.lanes a = none ∧ y.replies = s.replies ∧ y.core.machine.store.root = s.core.machine.store.root := by
  have finish (x : S) (live : x.lanes a = some (ticket,some outcome))
      (empty : x.core.machine.shared.hazard r = none ∧ x.core.machine.shared.view r = none) :
      ∃ y, Run p slots bound x [.leave a ticket outcome,.respond ticket outcome] y ∧
        y.lanes a = none ∧ y.replies = x.replies ∧ y.core = x.core := by
    have left := Step.leave (p := p) (slots := slots) (bound := bound) x a ticket outcome live (by
      intro q owns
      exact slots.unique q r a owns owner ▸ empty)
    exact ⟨_,.next left (.next (.respond _ ticket outcome [] x.replies rfl) (.refl _)),by simp,rfl,rfl⟩
  by_cases empty : s.core.machine.shared.hazard r = none ∧ s.core.machine.shared.view r = none
  · obtain ⟨y,run,free,replies,core⟩ := finish s decided empty
    exact ⟨_,y,run,.inl rfl,free,replies,by rw [core]⟩
  · have pending : s.core.machine.shared.hazard r ≠ none ∨ s.core.machine.shared.view r ≠ none := by
      by_cases h : s.core.machine.shared.hazard r = none
      · exact .inr (fun v => empty ⟨h,v⟩)
      · exact .inl h
    have cleared := Step.lane (p := p) (slots := slots) (bound := bound) s r .clear owner decided
      (fun _ => ⟨rfl,pending⟩) trivial
    obtain ⟨y,run,free,replies,core⟩ := finish {s with core := protect s.core r .clear} decided
      (by simp [protect,Pin.apply])
    exact ⟨_,y,.next cleared run,.inr rfl,free,replies,by rw [core]; rfl⟩

omit [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch] in
theorem busy_unsettled {s : S} (busy : s.lanes a = some call) : ¬ s.Settled := by
  intro settled
  have empty := settled.2.1 a
  rw [busy] at empty
  contradiction

-- A still registered watch can lose its reserved address, but only a new
-- activation can acquire a fresh one.
private theorem registered_clear {x y : X} (step : Executable.Step p bound x act y)
    (live : x.machine.shared.watches w = some win)
    (clear : ∀ i o, p.lease o = some w → (x.machine.store.cells i).owner ≠ some o) :
    ∀ i o, p.lease o = some w → (y.machine.store.cells i).owner ≠ some o := by
  intro j o tag charge
  cases step with
  | localWork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ charges =>
    have empty := (charges j o w tag charge (clear j o tag)).2
    rw [live] at empty; contradiction
  | publish m book a front back i d =>
    by_cases eq : j = i <;> simp_all [Machine.cut,Machine.commit,Store.commit,Locus.set]
  | passive _ _ _ _ _ _ owners => exact clear j o tag ((owners j).symm.trans charge)
  | giveBack x who win present closed i ow lease held =>
    by_cases eq : j = i <;> simp_all [Machine.reuse,Store.reuse,Locus.set]
  | _ => exact clear j o tag charge

-- A retained generation stays clear through deferred lane cleanup and the
-- eventual response, even when other callers claim and release the same lane.
theorem closed_reserve_returned {x y : S} (run : Run p slots bound x events y)
    (live : x.core.machine.shared.watches w = some win) (closed : win.closed = some cut)
    (held : ∀ c how, Action.release w c how ∉ events.map CallEvent.project)
    (clear : ∀ i o, p.lease o = some w → (x.core.machine.store.cells i).owner ≠ some o) :
    (y.core.machine.shared.watches w).bind Window.closed = some cut ∧
      ∀ i o, p.lease o = some w → (y.core.machine.store.cells i).owner ≠ some o := by
  induction run generalizing win with
  | refl => exact ⟨by simp [live,closed],clear⟩
  | next step _ ih =>
    obtain ⟨next,found,cutEq⟩ := executable_live_cut (.next step.project (.refl _)) live closed (by
      intro c how mem
      exact held c how (List.mem_cons.mpr (.inl (List.mem_singleton.mp mem))))
    exact ih found cutEq (fun c how mem => held c how (.tail _ mem)) (registered_clear step.project live clear)

theorem cached_close_result {x y : S} (step : Step p slots bound x (.closed w cut) y) :
    y = x ∧ (x.core.machine.shared.watches w).bind Window.closed = some cut ∧
      ∀ i o, p.lease o = some w → (x.core.machine.store.cells i).owner ≠ some o := by
  cases step with
  | closed s w win cut found known clear => exact ⟨rfl,by simp [found,known],clear⟩

-- Each read-loop edge uses its own physical before and after states.
inductive ReadPath (p : Program Slot Owner Watch Value Op Row) (slots : Protection Owner Reader)
    (bound : Nat) (w : Watch) (activation limit : Nat) :
    S → Nat → Nat → List E → S → Nat → Nat → ReadResult → Prop
  | stop (halt : ReadLoop p bound w activation limit x.core budget room [] x.core budget room result) :
      ReadPath p slots bound w activation limit x budget room [] x budget room result
  | read (step : Step p slots bound x (.action (.read w v rows used budget room)) y)
      (within : activation < v ∧ v ≤ limit)
      (rest : ReadPath p slots bound w activation limit y (budget-used) (room-rows.length) tail z left space result) :
      ReadPath p slots bound w activation limit x budget room (.action (.read w v rows used budget room)::tail) z left space result
  | advance (step : Step p slots bound x (.action (.advance w v)) y) (within : activation < v ∧ v ≤ limit)
      (rest : ReadPath p slots bound w activation limit y budget room tail z left space result) :
      ReadPath p slots bound w activation limit x budget room (.action (.advance w v)::tail) z left space result
  | interleave (step : Step p slots bound x event y) (other : event.project.Other x.core w)
      (owner : event.DuringRead w)
      (rest : ReadPath p slots bound w activation limit y budget room tail z left space result) :
      ReadPath p slots bound w activation limit x budget room (event::tail) z left space result
  | giveBack (step : Step p slots bound x (.action (.giveBack w)) y) (win : Window)
      (live : x.core.machine.shared.watches w = some win) (atCut : win.closed = some win.lower)
      (within : win.lower ≤ limit)
      (rest : ReadPath p slots bound w activation limit y budget room tail z left space (.closed win.lower)) :
      ReadPath p slots bound w activation limit x budget room (.action (.giveBack w)::tail) z left space (.closed win.lower)
  | terminal (step : Step p slots bound x (.action (.release w cut .drain)) y)
      (within : activation < cut ∧ cut ≤ limit) :
      ReadPath p slots bound w activation limit x budget room [.action (.release w cut .drain)] y budget room (.closed cut)

theorem ReadPath.project {x y : S} (path : ReadPath p slots bound w a h x b r events y left space result) :
    ReadLoop p bound w a h x.core b r (events.map CallEvent.project) y.core left space result := by
  induction path with
  | stop halt => exact halt
  | read step within _ ih => exact .read step.project within ih
  | advance step within _ ih => exact .advance step.project within ih
  | interleave step other _ _ ih => exact .interleave step.project other ih
  | giveBack step win live atCut within _ ih => exact .giveBack step.project win live atCut within ih
  | terminal step within => exact .terminal step.project within

-- Construct the source release with exactly the remaining allowances, including zero.
theorem ReadPath.drain_ready {x : S} (live : x.core.machine.shared.watches w = some win)
    (closed : win.closed = some win.lower) (within : a < win.lower ∧ win.lower ≤ h)
    (clear : ∀ i o, p.lease o = some w → (x.core.machine.store.cells i).owner ≠ some o) (budget room : Nat) :
    ∃ y, ReadPath p slots bound w a h x budget room [.action (.release w win.lower .drain)]
      y budget room (.closed win.lower) ∧ y.core.machine.shared.watches w = none := by
  have release := Executable.Step.release (p := p) (bound := bound) x.core w win win.lower .drain
    live closed (fun _ => rfl) clear
  exact ⟨_,.terminal (.observe _ release ⟨rfl,rfl⟩ ⟨rfl,rfl⟩) within,by simp [set]⟩

theorem ReadPath.run {x y : S} (path : ReadPath p slots bound w a h x b r events y left space result) :
    Run p slots bound x events y := by
  induction path with
  | stop => exact .refl _
  | read step _ _ ih | advance step _ _ ih | interleave step _ _ _ ih | giveBack step _ _ _ _ _ ih => exact .next step ih
  | terminal step => exact .next step (.refl _)

structure Read (p : Program Slot Owner Watch Value Op Row) (slots : Protection Owner Reader) (bound : Nat)
    (w : Watch) (x : S) (budget room : Nat) (events : List E) (y : S) (left space : Nat) (result : ReadResult) : Prop where
  start : ∃ win, x.core.machine.shared.watches w = some win ∧ win.first < win.lower ∧ 0 < budget ∧ 0 < room ∧
    ReadPath p slots bound w win.first x.core.machine.store.root x budget room events y left space result

theorem Read.call {x y : S} (read : Read p slots bound w x b r events y left space result) :
    ReadCall p bound w x.core b r (events.map CallEvent.project) y.core left space result := by
  obtain ⟨win,live,initial,budget,room,path⟩ := read.start
  exact ⟨win,live,initial,budget,room,path.project⟩

theorem Read.run {x y : S} (read : Read p slots bound w x b r events y left space result) :
    Run p slots bound x events y := by
  obtain ⟨_,_,_,_,_,path⟩ := read.start
  exact path.run

theorem Read.caught_up_cost {x y : S} (read : Read p slots bound w x budget room events y left space (.caughtUp h))
    (live : x.core.machine.shared.watches w = some win) (outstanding : win.lower ≤ v ∧ v ≤ h) :
    (x.core.cursors w v).remaining.length ≤ budget :=
  executable_caught_up_cost read.call live outstanding

-- The caller can take another visit in the retained state before anyone publishes again.
theorem Read.more_can_read {x y : S} (read : Read p slots bound w x budget room events y left space (.more through)) :
    ∃ (rows : List Row) (z : S), rows.length ≤ 1 ∧ Step p slots bound y (.action (.read w (through+1) rows 1 1 1)) z := by
  obtain ⟨_,live,_,_,_,_⟩ := read.start
  obtain ⟨win,found,_,frontier,pending,_,needed,nonterminal,remaining⟩ := executable_call_result read.call live
  rw [show through+1 = win.lower by omega]
  cases suffix : (y.core.cursors w win.lower).remaining with
  | nil => exact (remaining suffix).elim
  | cons visit tail =>
    have fits : ([visit].filterMap id).length ≤ 1 := by cases visit <;> simp
    have step := Executable.Step.read (p := p) (bound := bound) y.core w win found needed nonterminal [visit] tail
      (by simp) suffix 1 1 (by simp) ⟨by decide,fits⟩ (fun _ => .inl rfl) (by simp)
    exact ⟨_,_,fits,.observe _ step ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩

end
end Source
end Locus
