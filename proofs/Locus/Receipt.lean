import Locus.Identity

namespace Locus
section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "X" => Executable Slot Owner Reader Watch Value Op Row

theorem Executable.Step.backed {x y : X} (step : Executable.Step p bound x act y)
    (prior : Backed (p.rights x.calls) x.toProtocol) : Backed (p.rights y.calls) y.toProtocol := by
  cases step with
  | invoke m book calls actor front back old req lane available =>
    intro i o held
    have was := prior i o held
    have transport {a} (live : Pending (front ++ (actor,⟨old,.returned⟩)::back) a) :
        a ≠ actor ∧ Pending (front ++ (actor,⟨m.store.root,.acquire⟩)::back) a := by
      have other : a ≠ actor := fun eq => available (eq ▸ live)
      exact ⟨other,pending_other other front back live⟩
    cases tag : p.lease o with
    | none =>
      change (match p.lease o with | none => _ | some _ => _) at was ⊢
      simp only [tag] at was ⊢
      exact (transport was).2
    | some w =>
      change (match p.lease o with | none => _ | some _ => _) at was ⊢
      simp only [tag] at was ⊢
      rcases was with registered | ⟨a,live,intent⟩
      · exact Or.inl registered
      · exact Or.inr ⟨a,(transport live).2,by simpa [Program.rights,Locus.set,(transport live).1] using intent⟩
  | localWork m n _ actor front back _ _ windows access =>
    apply writer_preserves_backing (p.rights _) actor m n front back access prior
    simp [Registered,windows]
  | publish m _ actor front back i d _ _ _ _ _ _ _ access =>
    apply writer_preserves_backing (p.rights _) actor m _ front back access prior
    intro w old
    exact registered_cut _ _ old
  | passive m n _ _ _ windows owners =>
    apply backing_environment (p.rights _) prior
    · intro i o held; exact (owners i).symm.trans held
    · intro i o w held tag; simp [Registered,windows]
  | read => exact prior
  | advance x w win =>
    refine backing_environment (p.rights _) prior ?_ ?_
    · exact fun _ _ h => h
    · intro i o who held tag h
      by_cases same : who = w
      · subst who; exact ⟨{win with lower := win.lower+1},by simp [Locus.set]⟩
      · exact ⟨_,by simpa [Locus.set,same] using h.choose_spec⟩
  | giveBack x w win found closed i o lease held =>
    refine backing_environment (p.rights _) prior ?_ ?_
    · intro j other owned
      by_cases same : j = i <;> simp_all [Machine.reuse,Store.reuse,Locus.set]
    · exact fun _ _ _ _ _ h => h
  | release x w win cut how found closed terminal clear =>
    refine backing_environment (p.rights _) prior ?_ ?_
    · exact fun _ _ h => h
    · intro i o who held tag h
      have diff : who ≠ w := by rintro rfl; exact clear i o tag held
      exact ⟨_,by simpa [Locus.set,diff] using h.choose_spec⟩

theorem executable_backing {x y : X} (run : Executable.Run p bound x acts y)
    (prior : Backed (p.rights x.calls) x.toProtocol) : Backed (p.rights y.calls) y.toProtocol := by
  induction run with
  | refl => exact prior
  | next step _ ih => exact ih (step.backed prior)

theorem ordinary_candidate_live {x y : X} (run : Executable.Run p bound x acts y)
    (prior : Backed (p.rights x.calls) x.toProtocol) (ordinary : p.lease o = none)
    (held : (y.machine.store.cells i).owner = some o) : Pending y.writers o := by
  simpa only [Program.rights,ordinary] using executable_backing run prior i o held

theorem executable_return_clear {x y : X} (step : Executable.Step p bound x (.writer o op true) y) :
    ∀ i, (y.machine.store.cells i).owner ≠ some o := by
  generalize label : Action.writer o op true = act at step
  cases step with
  | localWork _ _ _ actor _ _ _ _ _ access =>
    obtain ⟨same,_,done⟩ := Action.writer.inj label
    rw [same]
    apply access.returned
    exact (show ∀ q : Phase, true = q.done → q = .returned by
      intro q; cases q <;> simp [Phase.done]) _ done
  | publish _ _ _ _ _ _ _ _ _ _ _ _ _ _ access =>
    cases label; exact access.returned rfl
  | _ => cases label

theorem executable_publication_returns {x y : X} (safe : x.machine.Safe p.apply)
    (step : Executable.Step p bound x (.writer actor (some op) done) y) :
    done = true ∧ ∃ charge front back,
      (p.rights x.calls).Publishes actor charge (p.cut op) ∧
      (x.machine.store.cells (y.machine.store.location y.machine.store.root)).owner = some charge ∧
      x.writers = front ++ (actor,⟨x.machine.store.root,.publish⟩)::back ∧
      y.writers = front ++ (actor,⟨x.machine.store.root,.returned⟩)::back := by
  cases step with
  | publish m _ _ front back i d draft _ _ _ _ _ charge =>
    exact ⟨rfl,d.owner,front,back,charge,by
      simpa [Machine.cut,Machine.commit,Store.commit,Locus.set] using (safe.prepared i d draft).1,rfl,rfl⟩

theorem executable_advance_empty {x y : X} (step : Executable.Step p bound x (.advance w v) y) :
    (x.cursors w v).remaining = [] ∧ (x.cursors w v).returned = (x.cursors w v).rows := by
  cases step with
  | advance _ _ _ _ _ _ finished => exact ⟨finished,by simp [Cursor.rows,finished]⟩

-- Cancel keeps the rows already returned and releases this watch's entire
-- unread interval, even when its current version is only partly consumed.
theorem executable_cancel {x y : X} (step : Executable.Step p bound x (.release w cut .cancel) y) :
    y.cursors = x.cursors ∧ y.machine.shared.watches w = none ∧
    ∀ who v, y.machine.shared.Owes who v ↔ who ≠ w ∧ x.machine.shared.Owes who v := by
  cases step with
  | release =>
    refine ⟨rfl, by simp [set], ?_⟩
    intro who v
    by_cases same : who = w <;> simp [Shared.Owes, set, same]

theorem executable_issued {x y : X} (step : Executable.Step p bound x (.writer actor (some op) done) y) (w : Watch) :
    y.machine.store.root = x.machine.store.root+1 ∧
    (y.cursors w y.machine.store.root).returned = [] ∧
    (y.cursors w y.machine.store.root).rows = p.rows w x.machine.observe op := by
  cases step with
  | publish m book _ _ _ _ _ _ _ _ _ _ _ _ _ visits issued =>
    exact ⟨rfl,by simp [issue,Cursor.start,Machine.cut,Machine.commit,Store.commit],
      by simpa [issue,Cursor.start,Cursor.rows,Machine.cut,Machine.commit,Store.commit] using issued w⟩

-- At an already published address, a read is the only action that adds rows.
-- A concurrent publication initializes a fresh version, even when the watch
-- slot will later name a different activation.
theorem executable_receipt_step {x y : X} (step : Executable.Step p bound x act y)
    (past : v ≤ x.machine.store.root) (w : Watch) :
    v ≤ y.machine.store.root ∧ (y.cursors w v).rows = (x.cursors w v).rows ∧
    (y.cursors w v).returned = (x.cursors w v).returned ++ act.output w v := by
  cases step with
  | invoke => exact ⟨past,rfl,by simp [Action.output]⟩
  | localWork m n _ _ _ _ _ physical =>
    have same : m.store.root = n.store.root := by cases physical <;> rfl
    exact ⟨same ▸ past,rfl,by simp [Action.output]⟩
  | publish m book _ _ _ i d =>
    have fresh : v ≠ m.store.root+1 := by change v ≤ m.store.root at past; omega
    refine ⟨Nat.le_trans past (Nat.le_succ _),?_,?_⟩ <;> simp [issue,fresh,Action.output]
  | passive m n _ _ physical =>
    have same : m.store.root = n.store.root := by cases physical <;> rfl
    exact ⟨same ▸ past,rfl,by simp [Action.output]⟩
  | read x who win found needed nonterminal visits tail work split =>
    refine ⟨past,?_,?_⟩
    · by_cases same : w = who <;> by_cases version : v = win.lower <;>
        simp_all [consume,Locus.set,cursor_partition]
    · by_cases same : w = who <;> by_cases version : v = win.lower <;>
        simp_all [consume,Locus.set,Cursor.consume,Action.output,eq_comm]
  | advance | giveBack | release => exact ⟨past,rfl,by simp [Action.output]⟩

theorem executable_receipt_run {x y : X} (run : Executable.Run p bound x acts y)
    (past : v ≤ x.machine.store.root) (w : Watch) :
    v ≤ y.machine.store.root ∧ (y.cursors w v).rows = (x.cursors w v).rows ∧
    (y.cursors w v).returned = (x.cursors w v).returned ++ acts.flatMap (Action.output w v) := by
  induction run with
  | refl => exact ⟨past,rfl,by simp⟩
  | next step _ ih =>
    obtain ⟨middle,inventory,output⟩ := executable_receipt_step step past w
    obtain ⟨last,inventory',output'⟩ := ih middle
    exact ⟨last,inventory'.trans inventory,by rw [output',output]; simp [List.append_assoc]⟩

-- The left side lists the rows that reads actually returned. Once the watch
-- marks this version complete, no visits remain for it.
theorem executable_complete_rows {x y z last : X}
    (published : Executable.Step p bound x (.writer actor (some op) done) y)
    (run : Executable.Run p bound y acts z)
    (advanced : Executable.Step p bound z (.advance w y.machine.store.root) last) :
    acts.flatMap (Action.output w y.machine.store.root) = p.rows w x.machine.observe op := by
  obtain ⟨_,empty,issued⟩ := executable_issued published w
  obtain ⟨_,inventory,returned⟩ := executable_receipt_run run (Nat.le_refl _) w
  rw [empty,List.nil_append] at returned
  exact returned.symm.trans ((executable_advance_empty advanced).2.trans (inventory.trans issued))

-- Which operation can move the first-unread version of a live generation?
omit [DecidableEq Reader] in
private theorem cut_keeps_lower (s : Shared Reader Watch) (cut : Cut Watch) (enabled : cut.Enabled s)
    (old : s.watches w = some win) (current : (cut.apply s).watches w = some new) :
    new.lower = win.lower := by
  cases cut with
  | keep | region =>
    exact congrArg Window.lower (Option.some.inj (current.symm.trans old))
  | activate who =>
    by_cases same : w = who
    · subst who; change s.watches w = none at enabled; simp_all
    · have h : win = new := by simpa [Cut.apply,Locus.set,same,old] using current
      exact congrArg Window.lower h.symm
  | close who =>
    by_cases same : w = who <;> simp_all [Cut.apply,Locus.set]
    subst new; rfl
  | «seal» =>
    simp [Cut.apply,old] at current
    subst new; cases h : win.closed <;> simp [Window.closeAt,h]

theorem executable_frontier_origin {x y : X} (step : Executable.Step p bound x act y)
    (old : x.machine.shared.watches w = some win) (current : y.machine.shared.watches w = some new)
    (moved : win.lower ≠ new.lower) :
    act = .advance w win.lower ∧ new.lower = win.lower+1 ∧ (x.cursors w win.lower).remaining = [] := by
  cases step with
  | localWork m n _ _ _ _ _ _ windows =>
    change m.shared.watches w = some win at old
    change n.shared.watches w = some new at current
    rw [windows,old] at current; cases current; exact False.elim (moved rfl)
  | publish m book actor front back i d draft openHead matched final enabled =>
    have ok := (cut_enabled_commit (apply := p.apply) (sealing := (p.cut d.input).seals)
      (p.cut d.input) m i d).mpr enabled
    exact False.elim (moved (cut_keeps_lower _ _ ok old current).symm)
  | passive m n pool book phys windows =>
    change m.shared.watches w = some win at old
    change n.shared.watches w = some new at current
    rw [windows,old] at current; cases current; exact False.elim (moved rfl)
  | invoke | read | giveBack =>
    cases Option.some.inj (old.symm.trans current); exact False.elim (moved rfl)
  | advance x who active found needed nonterminal finished =>
    by_cases same : w = who
    · subst who; cases Option.some.inj (old.symm.trans found)
      have eq : {win with lower := win.lower+1} = new := by simpa [Locus.set] using current
      subst new; exact ⟨rfl,rfl,finished⟩
    · have h : x.machine.shared.watches w = some new := by simpa [Locus.set,same] using current
      cases Option.some.inj (old.symm.trans h); exact False.elim (moved rfl)
  | release x who =>
    by_cases same : w = who
    · subst who; simp [Locus.set] at current
    · have h : x.machine.shared.watches w = some new := by simpa [Locus.set,same] using current
      cases Option.some.inj (old.symm.trans h); exact False.elim (moved rfl)

theorem executable_read_version {x y : X} (step : Executable.Step p bound x (.read w v rows used budget room) y) :
    ∃ win, x.machine.shared.watches w = some win ∧ win.lower = v ∧ win.Needs x.machine.shared.root v := by
  cases step with | read _ _ win found needed => exact ⟨win,found,rfl,needed⟩

theorem Executable.Run.append {x y z : X} (a : Executable.Run p bound x xs y)
    (b : Executable.Run p bound y ys z) : Executable.Run p bound x (xs ++ ys) z := by
  induction a with
  | refl => exact b
  | next step _ ih => exact .next step (ih b)

theorem Executable.Run.split {x y : X} (run : Executable.Run p bound x acts y) (found : a ∈ acts) :
    ∃ pre post middle after, acts = pre ++ a::post ∧ Executable.Run p bound x pre middle ∧
      Executable.Step p bound middle a after ∧ Executable.Run p bound after post y := by
  induction run with
  | refl => cases found
  | @next x label m tail z step rest ih =>
    rcases List.mem_cons.mp found with eq | later
    · subst a; exact ⟨[],tail,x,m,rfl,.refl _,step,rest⟩
    · obtain ⟨pre,post,mid,n,eq,h,s,t⟩ := ih later
      exact ⟨label::pre,post,mid,n,by simp [eq],.next step h,s,t⟩

private theorem advance_at {x y : X} (safe : x.machine.Safe p.apply)
    (step : Executable.Step p bound x (.advance w v) y) : v ≤ x.machine.store.root := by
  cases step with | advance _ _ _ _ needed => exact safe.root ▸ needed.2.1

-- A receipt at completion is permanent even if the watch is returned and its
-- slot is reused. Inventory is conserved, and subsequent responses only append.
theorem archived_rows {x y z : X} (issued : Executable.Step p bound x (.writer actor (some op) done) y)
    (run : Executable.Run p bound y acts z) (certified : .advance w y.machine.store.root ∈ acts) :
    (z.cursors w y.machine.store.root).returned = p.rows w x.machine.observe op := by
  obtain ⟨pre,post,mid,n,_,prefixRun,finish,suffixRun⟩ := run.split certified
  have past := (executable_receipt_run prefixRun (Nat.le_refl _) w).1
  obtain ⟨_,empty,origin⟩ := executable_issued issued w
  have atMid := (executable_receipt_run prefixRun (Nat.le_refl _) w).2.1
  have complete := (executable_advance_empty finish).2
  obtain ⟨_,inventory,output⟩ := executable_receipt_run (.next finish suffixRun) past w
  have unchanged := (complete.trans atMid).trans origin
  rw [unchanged] at output
  have count := congrArg List.length ((inventory.trans atMid).trans origin)
  simp only [Cursor.rows,List.length_append,output] at count
  have noMore : ((Action.advance w y.machine.store.root :: post).flatMap (Action.output w y.machine.store.root)).length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp noMore] using output

-- A version published within the observed run starts with an empty receipt.
-- Reading an older root cannot produce rows for that future version.
theorem executable_received {x y : X} (safe : x.machine.Safe p.apply)
    (run : Executable.Run p bound x acts y) (fresh : x.machine.store.root < v)
    (published : v ≤ y.machine.store.root) (w : Watch) :
    (y.cursors w v).returned = acts.flatMap (Action.output w v) := by
  induction run with
  | refl => omega
  | @next x act m acts y step rest ih =>
    have nextSafe := (executable_refines safe step).1
    have root := executable_root_change step
    have silent : act.output w v = [] := by
      cases act with
      | read who version rows used budget room =>
        obtain ⟨win,_,_,needed⟩ := executable_read_version step
        have seen : version ≤ x.machine.store.root := safe.root ▸ needed.2.1
        have diff : version ≠ v := by omega
        simp [Action.output,diff]
      | _ => rfl
    simp only [List.flatMap_cons,silent,List.nil_append]
    by_cases later : m.machine.store.root < v
    · exact ih nextSafe later published
    have atRoot : v = m.machine.store.root := by split at root <;> omega
    subst v
    cases pub : act.publication with
    | none => simp [pub] at root; omega
    | some op =>
      obtain ⟨actor,done,label⟩ : ∃ a b, act = .writer a (some op) b := by
        cases act <;> simp_all [Action.publication]
      subst act
      have empty := (executable_issued step w).2.1
      simpa [empty] using (executable_receipt_run rest (Nat.le_refl _) w).2.2

end

section
variable {Slot Owner Reader Watch Shape : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {layout : Layout Slot Owner Watch} {r : Owner → Option Watch} {hit : Shape → Shape → Bool} {place : Placement EntityID Watch Shape}
local notation "X" => Executable Slot Owner Reader Watch (Indexed EntityID Watch Shape)
  (SpatialOp EntityID Watch Shape) (Event EntityID)

theorem executable_region_open {x y : X}
    (step : Executable.Step (spatialProgram layout r hit place g) bound x (.writer a (some (.region w q)) done) y) :
    ∃ win, x.machine.shared.watches w = some win ∧ win.closed = none := protocol_region_open (step.project rfl)

theorem executable_initial_membership {x y z last : X}
    (published : Executable.Step (spatialProgram layout r hit place g) bound x (.writer a (some (.activate w q)) done) y)
    (run : Executable.Run (spatialProgram layout r hit place g) bound y acts z)
    (advanced : Executable.Step (spatialProgram layout r hit place g) bound z (.advance w y.machine.store.root) last) :
    acts.flatMap (Action.output w y.machine.store.root) =
      (x.machine.observe.rows.filter ((spatialApply x.machine.observe.state (.activate w q)).member hit w)).map (⟨·,true⟩) :=
  (executable_complete_rows published run advanced).trans (spatial_initial_rows ..)

theorem executable_membership {x y z last : X} (valid : x.machine.observe.Valid)
    (published : Executable.Step (spatialProgram layout r hit place g) bound x (.writer a (some op) done) y)
    (run : Executable.Run (spatialProgram layout r hit place g) bound y acts z)
    (advanced : Executable.Step (spatialProgram layout r hit place g) bound z (.advance w y.machine.store.root) last)
    (later : ∀ q, op ≠ .activate w q) :
    deliver (x.machine.observe.state.member hit w) (acts.flatMap (Action.output w y.machine.store.root)) =
      (spatialApply x.machine.observe.state op).member hit w := by
  rw [executable_complete_rows published run advanced]
  exact spatial_rows_reconstruct hit w x.machine.observe op valid later

-- The caller starts from membership at x. Every publication through y has a
-- real completion label in this same history, possibly in the later drain.
-- Reading the archived responses in version order reconstructs y.
private theorem archived_prefix_membership {x y z : X}
    (safe : x.machine.Safe (indexedApply place)) (valid : x.machine.observe.Valid)
    (history : Executable.Run (spatialProgram layout r hit place g) bound x pubs y)
    (drain : Executable.Run (spatialProgram layout r hit place g) bound y tail z)
    (continuous : ∀ act ∈ pubs, ∀ q, act.publication ≠ some (.activate w q))
    (certified : ∀ v, x.machine.store.root < v → v ≤ y.machine.store.root →
      Action.advance w v ∈ pubs ++ tail) :
    deliver (x.machine.observe.state.member hit w)
      ((List.range' (x.machine.store.root+1) (y.machine.store.root-x.machine.store.root)).flatMap
        (fun v => (z.cursors w v).returned)) = y.machine.observe.state.member hit w := by
  induction history with
  | refl => simp [deliver]
  | @next x act m acts y step rest ih =>
    have nextSafe := (executable_refines safe step).1
    have obs := (executable_refines safe step).2.1
    have root := executable_root_change step
    have mono : x.machine.store.root ≤ m.machine.store.root := by omega
    have forward := (executable_receipt_run rest (Nat.le_refl _) w).1
    have subsequent : ∀ v, m.machine.store.root < v → v ≤ y.machine.store.root →
        Action.advance w v ∈ acts ++ tail := by
      intro v newer limit
      rcases List.mem_cons.mp (certified v (Nat.lt_of_le_of_lt mono newer) limit) with eq | after
      · subst act; have early := advance_at safe step; omega
      · exact after
    have continuing : ∀ act ∈ acts, ∀ q, act.publication ≠ some (.activate w q) :=
      fun a member => continuous a (.tail _ member)
    cases pub : act.publication with
    | none =>
      have same : m.machine.store.root = x.machine.store.root := by simpa [pub] using root
      have frame : m.machine.observe = x.machine.observe := by simpa [pub,applyOutput] using obs
      simpa only [same,frame] using ih nextSafe (frame ▸ valid) drain continuing subsequent
    | some op =>
      obtain ⟨actor,done,label⟩ : ∃ a b, act = .writer a (some op) b := by
        cases act <;> simp_all [Action.publication]
      subst act
      have published := (executable_issued step w).1
      have frame : m.machine.observe = indexedApply place x.machine.observe op := obs
      have valid' : m.machine.observe.Valid := frame ▸ indexed_apply_valid place _ _ valid
      have suffix := ih nextSafe valid' drain continuing subsequent
      have seen : Action.advance w m.machine.store.root ∈ acts ++ tail := by
        have h := certified m.machine.store.root (by omega) forward
        exact (List.mem_cons.mp h).resolve_left (by intro impossible; cases impossible)
      have rows := archived_rows step (rest.append drain) seen
      have later : ∀ q, op ≠ .activate w q := by
        intro q same; exact continuous _ (.head _) q (congrArg some same)
      have membership := spatial_rows_reconstruct hit w x.machine.observe op valid later
      have length : y.machine.store.root-x.machine.store.root = (y.machine.store.root-m.machine.store.root)+1 := by omega
      rw [length,List.range'_succ,List.flatMap_cons,deliver_append,←published,rows]
      change deliver (deliver _ (spatialRows hit w x.machine.observe op)) _ = _
      rw [membership,←indexed_apply_state place x.machine.observe op,←frame]
      exact suffix

-- Reconstruct the final membership from the read responses in this run.
theorem executable_prefix_membership {x y z : X}
    (safe : x.machine.Safe (indexedApply place)) (valid : x.machine.observe.Valid)
    (history : Executable.Run (spatialProgram layout r hit place g) bound x pubs y)
    (drain : Executable.Run (spatialProgram layout r hit place g) bound y tail z)
    (continuous : ∀ act ∈ pubs, ∀ q, act.publication ≠ some (.activate w q))
    (certified : ∀ v, x.machine.store.root < v → v ≤ y.machine.store.root →
      Action.advance w v ∈ pubs ++ tail) :
    deliver (x.machine.observe.state.member hit w)
      ((List.range' (x.machine.store.root+1) (y.machine.store.root-x.machine.store.root)).flatMap
        (fun v => (pubs ++ tail).flatMap (Action.output w v))) = y.machine.observe.state.member hit w := by
  have archive := archived_prefix_membership safe valid history drain continuous certified
  have runs := history.append drain
  have reaches := (executable_receipt_run drain (Nat.le_refl _) w).1
  apply Eq.trans _ archive
  apply congrArg (deliver (x.machine.observe.state.member hit w))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v member
  have bounds := List.mem_range'_1.mp member
  exact (executable_received safe runs (by omega) (by omega) w).symm

end
end Locus
