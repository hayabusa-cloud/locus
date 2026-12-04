import Locus.Receipt
import Locus.Demand

namespace Locus

theorem array_seal_address (entities watches ordinary writers : Nat) (lane : Fin writers → Owner)
    (distinct : ∀ a b, lane a = lane b → a = b) (writer : Fin writers) :
    (Layout.array entities watches ordinary writers lane distinct).sealLane
      ⟨ordinary+writer.val,by omega⟩ = some (lane writer) := by
  simp [Layout.array]

theorem array_ordinary_address (entities watches ordinary writers : Nat) (lane : Fin writers → Owner)
    (distinct : ∀ a b, lane a = lane b → a = b) (i : Fin ordinary) :
    (Layout.array entities watches ordinary writers lane distinct).sealLane
      ⟨i.val,by omega⟩ = none := by simp [Layout.array,i.isLt]

section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "X" => Executable Slot Owner Reader Watch Value Op Row

theorem executable_address {x y : X} (step : Executable.Step p bound x (.writer a (some op) done) y) :
    p.layout.Allows a (p.cut op) (y.machine.store.location y.machine.store.root) ∧
    y.machine.sealed = (p.cut op).seals := by
  cases step with
  | publish m book actor front back i d =>
    exact ⟨by simpa [Machine.cut,Machine.commit,Store.commit] using
      (by assumption : p.layout.Allows a (p.cut d.input) i),rfl⟩

private def Charges (l : Layout Slot Owner Watch) (m : Machine Slot Owner Reader Watch Value Op) :=
  ∀ i a o, l.sealLane i = some a → (m.store.cells i).owner = some o → o = a

private theorem charges_step {x y : X} (step : Executable.Step p bound x act y)
    (prior : Charges p.layout x.machine) : Charges p.layout y.machine := by
  intro i a o role held
  cases step with
  | localWork m n book actor front back ctrl phys windows access keep claims =>
    by_cases old : (m.store.cells i).owner = some o
    · exact prior i a o role old
    · obtain ⟨address,owner⟩ := claims i o held old
      simp only [Layout.Allows,role] at address
      split at address
      next sealed => exact (owner sealed).trans (Option.some.inj address).symm
      next => contradiction
  | publish m book actor front back j d =>
    by_cases same : i = j
    · simp [Machine.cut,Machine.commit,Store.commit,set,same] at held
    · exact prior i a o role (by simpa [Machine.cut,Machine.commit,Store.commit,set,same] using held)
  | passive m n pool book phys windows owners => exact prior i a o role ((owners i).symm.trans held)
  | giveBack x w win found closed j =>
    by_cases same : i = j
    · simp [Machine.reuse,Store.reuse,set,same] at held
    · exact prior i a o role (by simpa [Machine.reuse,Store.reuse,set,same] using held)
  | _ => exact prior i a o role held

-- Each publication before the first seal uses an ordinary address. The old
-- ghost locations survive reclamation, so the claim includes retired versions.
private def OpenAddresses (l : Layout Slot Owner Watch) (m : Machine Slot Owner Reader Watch Value Op) :=
  m.sealed = false → ∀ v, v ≤ m.store.root → l.sealLane (m.store.location v) = none

private theorem addresses_step {x y : X} (step : Executable.Step p bound x act y)
    (prior : OpenAddresses p.layout x.machine) : OpenAddresses p.layout y.machine := by
  intro openNow v atHead
  by_cases old : v ≤ x.machine.store.root
  · rw [(executable_past (.next step (.refl _)) old).2.1]
    apply prior _ v old
    cases closed : x.machine.sealed with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (openNow.symm.trans
        (lifecycle_sealed_quiet closed (executable_lifecycle step)).1))
  · have root := executable_root_change step
    cases pub : act.publication with
    | none => simp [pub] at root; omega
    | some op =>
      obtain ⟨a,b,rfl⟩ : ∃ a b, act = .writer a (some op) b := by cases act <;> simp_all [Action.publication]
      obtain ⟨address,seals⟩ := executable_address step
      have eq : v = y.machine.store.root := by simp [Action.publication] at root; omega
      simpa [eq,Layout.Allows,←seals,openNow] using address

-- A free lane's dedicated frame remains claimable even when every ordinary
-- address is retained. Go represents this idle lane-local frame as reserved.
theorem executable_seal_available (locusSlot : Slot) (seed : Value) (lanes : List Owner) {y : X}
    (ordinary : p.layout.sealLane locusSlot = none)
    (run : Executable.Run p bound (.initial locusSlot seed lanes) acts y)
    (openNow : y.machine.sealed = false) (dedicated : p.layout.sealLane i = some a)
    (idle : ∀ j, (y.machine.store.cells j).owner ≠ some a) :
    (y.machine.store.cells i).mark = .free := by
  have transport {x z : X} {word : List (Action Owner Watch Op Row)} (steps : Executable.Run p bound x word z)
      (charges : Charges p.layout x.machine) (addresses : OpenAddresses p.layout x.machine) :
      Charges p.layout z.machine ∧ OpenAddresses p.layout z.machine := by
    induction steps with
    | refl => exact ⟨charges,addresses⟩
    | next step _ ih => exact ih (charges_step step charges) (addresses_step step addresses)
  have init : Charges p.layout ((Executable.initial locusSlot seed lanes : X).machine) := by
    intro j lane o tagged held
    by_cases h : j = locusSlot <;> simp [Executable.initial,Machine.initial,Store.initial,h] at held
  obtain ⟨charges,addresses⟩ := transport run init (fun _ _ _ => ordinary)
  have safe := (executable_trace_refines (initial_machine_safe locusSlot seed) run).1.physical
  have unused (v : Nat) (past : v ≤ y.machine.store.root) : y.machine.store.location v ≠ i := by
    intro eq
    have h := addresses openNow v past
    rw [eq,dedicated] at h; contradiction
  cases mark : (y.machine.store.cells i).mark with
  | free => rfl
  | reserved =>
    rcases safe.reservation i mark with ⟨o,held⟩ | root
    · exact False.elim (idle i ((charges i a o dedicated held) ▸ held))
    · exact False.elim (unused _ (Nat.le_refl _) root)
  | committed v =>
    obtain ⟨live,location⟩ := safe.committed i v mark
    exact False.elim (unused _ (safe.past v live) location)

theorem executable_idle_seal (slot : Slot) (seed : Value) (lanes : List Owner) {y : X}
    (ordinary : p.layout.sealLane slot = none)
    (run : Executable.Run p bound (.initial slot seed lanes) acts y)
    (openNow : y.machine.sealed = false) (dedicated : p.layout.sealLane i = some a)
    (lane : p.lease a = none) (idle : ¬ Pending y.writers a) : (y.machine.store.cells i).mark = .free := by
  apply executable_seal_available slot seed lanes ordinary run openNow dedicated
  intro j held
  exact idle (ordinary_candidate_live run (initial_backing _ _ _ _) lane held)

theorem executable_return_cause {x y : X} (step : Executable.Step p bound x (.writer a none true) y) :
    ∃ old, (a,old) ∈ x.writers ∧ old.phase ≠ .returned ∧ old.phase ≠ .publish ∧
      ReturnCause p a (x.calls a) x.machine old.expected x.misses := by
  generalize label : Action.writer a none true = act at step
  cases step with
  | localWork m n book actor front back ctrl phys windows access keep claims scan outcome =>
    obtain ⟨rfl,_,done⟩ := Action.writer.inj label
    have final : _ := outcome ((show ∀ ph : Phase, true = ph.done → ph = .returned by
      intro ph; cases ph <;> simp [Phase.done]) _ done)
    exact ⟨_,by simp,by cases ctrl <;> simp_all,final⟩
  | _ => cases label

private theorem matching_control (ctrl : WriterStep root bound old false next)
    (ready : old = ⟨root,.publish⟩) (returned : next.phase = .returned → old.phase ≠ .publish) : False := by
  cases ctrl with
  | retry _ stale => exact stale (congrArg Writer.expected ready)
  | refuse _ _ => exact returned rfl (congrArg Writer.phase ready)
  | acquire | work | ready => cases ready

-- Once a matching candidate reaches the CAS, the next writer step must
-- publish. Other actors and reader steps may intervene before that step.
theorem executable_matching_cas {x y : X} (step : Executable.Step p bound x (.writer a op done) y)
    (ready : ∀ w, (a,w) ∈ x.writers → w = ⟨x.machine.store.root,.publish⟩) :
    op.isSome = true ∧ done = true := by
  generalize label : Action.writer a op done = act at step
  cases step with
  | localWork m n book actor front back ctrl phys windows access keep claims scan outcome =>
    obtain ⟨rfl,rfl,rfl⟩ := Action.writer.inj label
    have eq := ready _ (List.mem_append_right front (.head back))
    exact False.elim (matching_control ctrl eq (fun h => (outcome h).1))
  | publish => cases label; exact ⟨rfl,rfl⟩
  | _ => cases label

theorem executable_local_stage {x y : X} (step : Executable.Step p bound x (.writer a none done) y) :
    ∃ front back old next, x.writers = front ++ (a,old)::back ∧ y.writers = front ++ (a,next)::back ∧
      WriterStep x.machine.store.root bound old false next ∧ p.Staged a y.calls y.machine next y.misses := by
  cases step with
  | localWork m n book actor front back ctrl =>
    exact ⟨front,back,_,_,rfl,rfl,ctrl,by assumption⟩

private theorem miss_step {x y : X} (step : Executable.Step p bound x act y)
    (seen : (actor,i) ∈ y.misses) : (actor,i) ∈ x.misses ∨
      ((x.machine.store.cells i).owner ≠ some actor ∧ ∃ base, x.machine.Obstructed base i) := by
  cases step with
  | invoke | publish => exact .inl (List.mem_filter.mp seen).1
  | localWork m n book a front back ctrl phys windows access keep claims scan =>
    cases scan with
    | reset => exact .inl (List.mem_filter.mp seen).1
    | miss j _ _ unclaimed observed =>
      rcases List.mem_cons.mp seen with eq | prior
      · cases eq; exact .inr ⟨unclaimed _,_,observed⟩
      · exact .inl prior
  | _ => exact .inl seen

-- A frame that stayed free or was claimed by this writer cannot appear as a
-- failed observation. Other lanes and other frames may change throughout.
theorem executable_stable_spare {x y : X} (run : Executable.Run p bound x acts y)
    (clean : (a,i) ∉ x.misses)
    (free : ∀ pre s post, acts = pre ++ post → Executable.Run p bound x pre s →
      (s.machine.store.cells i).mark = .free ∨ (s.machine.store.cells i).owner = some a) :
    (a,i) ∉ y.misses := by
  induction run with
  | refl => exact clean
  | @next x act mid acts last step rest ih =>
    apply ih
    · intro seen
      rcases miss_step step seen with old | ⟨unclaimed,base,blocked⟩
      · exact clean old
      · rcases free [] x _ rfl (.refl _) with initial | held
        · simp [Machine.Obstructed,initial] at blocked
        · exact unclaimed held
    · intro pre s post cut trace
      exact free (act::pre) s post (by simp [cut]) (.next step trace)

private def Based (a : Owner) (root : Nat) (pool : List (Owner × Writer)) :=
  ∀ w, (a,w) ∈ pool → w.phase ≠ .returned → w.expected = root

private theorem based_replace (prior : Based a root (front ++ (actor,old)::back))
    (selected : a = actor → next.phase ≠ .returned → next.expected = root) :
    Based a root (front ++ (actor,next)::back) := by
  intro w member pending
  rcases List.mem_append.mp member with pre | suffix
  · exact prior w (List.mem_append_left _ pre) pending
  rcases List.mem_cons.mp suffix with eq | tail
  · obtain ⟨same,rfl⟩ := Prod.mk.inj eq
    exact selected same pending
  · exact prior w (List.mem_append_right _ (.tail _ tail)) pending

private theorem based_step {x y : X} (step : Executable.Step p bound x act y)
    (fixed : x.machine.store.root = y.machine.store.root) (prior : Based a x.machine.store.root x.writers) :
    Based a y.machine.store.root y.writers := by
  rw [←fixed]
  cases step with
  | invoke => exact based_replace prior (fun _ _ => rfl)
  | localWork m n book actor front back ctrl =>
    apply based_replace prior
    rintro rfl _
    have expected := prior _ (List.mem_append_right front (.head back)) (by cases ctrl <;> simp_all)
    cases ctrl <;> simp_all
  | publish => exact based_replace prior (fun _ pending => False.elim (pending rfl))
  | _ => exact prior

private theorem based_run {x y : X} (run : Executable.Run p bound x acts y)
    (fixed : x.machine.store.root = y.machine.store.root) (prior : Based a x.machine.store.root x.writers) :
    Based a y.machine.store.root y.writers := by
  induction run with
  | refl => exact prior
  | @next x act mid acts y step rest ih =>
    have first := (executable_past (.next step (.refl _)) (Nat.le_refl _)).1
    have last := (executable_past rest (Nat.le_refl _)).1
    exact ih (by omega) (based_step step (by omega) prior)

theorem executable_call_base {x entry y : X} (inv : Executable.Step p bound x (.invoke a c) entry)
    (run : Executable.Run p bound entry acts y) (fixed : entry.machine.store.root = y.machine.store.root) :
    ∀ w, (a,w) ∈ y.writers → w.phase ≠ .returned → w.expected = y.machine.store.root := by
  apply based_run run fixed
  cases inv with
  | invoke m book calls actor front back old req lane available =>
    apply based_replace (old := ⟨old,.returned⟩)
    · exact fun w member pending => False.elim (available ⟨w,member,pending⟩)
    · exact fun _ _ => rfl

theorem executable_fresh_scan {x y : X} (inv : Executable.Step p bound x (.invoke a c) y) (i : Slot) :
    (a,i) ∉ y.misses := by
  cases inv with | invoke => simp [clearMisses]

end

section
variable {Slot Owner Reader Watch Shape : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {l : Layout Slot Owner Watch} {lease : Owner → Option Watch} {hit : Shape → Shape → Bool}
variable {place : Placement EntityID Watch Shape}
variable {g : Geometry Shape}
local notation "P" => spatialProgram l lease hit place g
local notation "X" => Executable Slot Owner Reader Watch (Indexed EntityID Watch Shape)
  (SpatialOp EntityID Watch Shape) (Event EntityID)

-- Construct the successor CAS, including the visit emitted for each watch.
-- The ready phase supplies the address, payload and original insert arguments.
theorem executable_insert_cas (x : X) (actor : Owner) (front back : List (Owner × Writer))
    (lane : lease actor = none) (call : x.calls actor = (SpatialCall.insert shape).request)
    (pool : x.writers = front ++ (actor,⟨x.machine.store.root,.publish⟩)::back)
    (ready : (P).Staged actor x.calls x.machine ⟨x.machine.store.root,.publish⟩ x.misses)
    (safe : x.machine.Safe (indexedApply place)) :
    ∃ e y, Executable.Step P bound x (.writer actor (some (.entity e (some shape))) true) y := by
  obtain ⟨i,d,draft,matched,intent,charge,address,req,legal,guard⟩ := ready
  have eligible := guard rfl
  rw [matched] at req legal
  have accepted := req
  rw [call] at accepted
  obtain ⟨e,_,input⟩ := accepted
  have tag : (P).cut d.input = .keep := by rw [input]; rfl
  have own : d.owner = actor := by simpa [tag,Rights.Publishes] using charge
  let visits := fun w => [transition e (x.machine.observe.state.member hit w)
    ((spatialApply x.machine.observe.state d.input).member hit w)]
  have issued : ∀ w, (visits w).filterMap id = (P).rows w x.machine.observe d.input := by
    intro w
    change (visits w).filterMap id = spatialRows hit w x.machine.observe d.input
    simp only [visits,input,spatialRows,spatialCandidates,changes,List.filterMap_cons,List.filterMap_nil,id_eq]
  have cas := executable_commit (p := P) (bound := bound) (misses := x.misses)
    x.machine x.cursors actor front back i d safe draft eligible.openHead matched eligible.finalized
    eligible.enabled lane intent charge (fun other => False.elim (other own)) visits issued req legal
    eligible.reserve address eligible.version
    (fun w => ⟨by rw [tag]; exact Nat.le_refl 1,fun _ => by simp [visits]⟩)
    (fun w _ => by simp [visits,input,spatialProgram,spatialVisits])
  rw [input,←pool] at cas
  exact ⟨e,_,cas⟩

omit [DecidableEq Slot] [DecidableEq Owner] in
theorem insert_enabled (f : Indexed EntityID Watch Shape) (shape : Shape) (v : Nat) :
    (∃ op, (SpatialCall.insert shape : SpatialCall Watch Shape).request.accepts f op ∧ (P).admit v f op) ↔
      ∃ slot, slot < l.entities ∧ ∀ e : EntityID, e.1 = slot → f.state.entities e = none := by
  constructor
  · rintro ⟨op,⟨e,empty,rfl⟩,legal,fit⟩
    exact ⟨e.1,fit,(by simpa [SpatialOp.Admitted,empty] using legal :
      e.2 = v ∧ ∀ k, k.1 = e.1 → f.state.entities k = none).2⟩
  · rintro ⟨slot,fit,vacant⟩
    have empty := vacant (slot,v) rfl
    exact ⟨.entity (slot,v) (some shape),⟨_,empty,rfl⟩,by
      simp only [SpatialOp.Admitted,empty]
      exact ⟨trivial,vacant⟩,fit⟩

theorem executable_insert_return {x y : X} (step : Executable.Step P bound x (.writer a op true) y)
    (call : x.calls a = (SpatialCall.insert shape).request)
    (fixed : ∀ w, (a,w) ∈ x.writers → w.phase ≠ .returned → w.expected = x.machine.store.root)
    (openNow : x.machine.sealed = false) (room : x.machine.store.root+1 ≤ l.versionLimit (.keep : Cut Watch))
    (vacant : ∃ slot, slot < l.entities ∧ ∀ e : EntityID, e.1 = slot → x.machine.observe.state.entities e = none)
    (spare : l.sealLane i = none) (clear : (a,i) ∉ x.misses)
    (available : ¬x.machine.Obstructed x.machine.store.root i ∨ (x.machine.store.cells i).owner = some a) :
    ∃ e, op = some (.entity e (some shape)) := by
  cases op with
  | some op =>
    have accepted := (executable_admitted step).1
    rw [call] at accepted
    obtain ⟨e,_,rfl⟩ := accepted
    exact ⟨e,rfl⟩
  | none =>
    obtain ⟨old,member,pending,_,why⟩ := executable_return_cause step
    rw [call,fixed old member pending] at why
    exfalso
    cases why with
    | sealed h => simp_all
    | disabled h => exact h trivial
    | version h => exact (Nat.not_lt_of_ge room) h
    | request h => exact h ((insert_enabled (lease := lease) (hit := hit) (place := place) _ _ _).2 vacant)
    | capacity _ empty blocked =>
      exact available.elim (fun free => (blocked i spare).elim clear free) (empty i)

-- Carry the original spatial request and a stable spare through the call.
-- Any return of that call must be the publication of the requested shape.
theorem executable_quiet_insert {x entry y z : X}
    (inv : Executable.Step P bound x (.invoke a .keep) entry)
    (requested : entry.calls a = (SpatialCall.insert shape).request)
    (run : Executable.Run P bound entry acts y) (within : ∀ c, Action.invoke a c ∉ acts)
    (fixed : entry.machine.store.root = y.machine.store.root)
    (openNow : y.machine.sealed = false) (room : entry.machine.store.root+1 ≤ l.versionLimit (.keep : Cut Watch))
    (vacant : ∃ slot, slot < l.entities ∧ ∀ e : EntityID, e.1 = slot → entry.machine.observe.state.entities e = none)
    (ordinary : l.sealLane i = none)
    (usable : ∀ pre s post, acts = pre ++ post → Executable.Run P bound entry pre s →
      (s.machine.store.cells i).mark = .free ∨ (s.machine.store.cells i).owner = some a)
    (response : Executable.Step P bound y (.writer a op true) z) :
    ∃ e, op = some (.entity e (some shape)) := by
  have value := (executable_past run (Nat.le_refl _)).2.2
  have same : y.machine.observe = entry.machine.observe := by
    unfold Machine.observe; rw [←fixed]; exact value
  apply executable_insert_return response ((executable_request_interval run within).trans requested)
    (executable_call_base inv run fixed) openNow (fixed ▸ room) (same ▸ vacant) ordinary
    (executable_stable_spare run (executable_fresh_scan inv i) usable)
  rcases usable acts y [] (by simp) run with free | held
  · exact .inl (by simp [Machine.Obstructed,free])
  · exact .inr held

end
end Locus
