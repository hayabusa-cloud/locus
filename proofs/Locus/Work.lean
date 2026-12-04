import Locus.Receipt
import Locus.Rows
import Locus.Demand

namespace Locus

-- One version of one watch can be visited by successive Initial or Read calls.
def Action.work [DecidableEq Watch] (w : Watch) (v : Nat) : Action Owner Watch Op Row → Nat
  | .read who version _ used _ _ => if who = w ∧ version = v then used else 0
  | _ => 0

theorem heap_visit_limit (l : Layout Slot Owner Watch) (leaf : Nat → Option Entity)
    (trace : WalkTrace bounds hit q [heapTree leaf l.height node] visits [])
    (tag : Entity → Row) : (tagVisits tag visits).length ≤ l.nodes := by
  have work := (walk_run_exact trace.run).2
  simp only [pendingNodes,List.map_nil,List.sum_nil,Nat.add_zero,List.map_cons,List.sum_cons] at work
  have nodes := heap_node_bound leaf l.height node
  simp only [tagVisits,List.length_map,Layout.nodes]
  omega

-- The spatial program supplies the publication's cost and nonempty-work
-- obligations for every operation on every configured heap.
theorem spatial_visit_cost [DecidableEq E] [DecidableEq W] (layout : Layout Slot Owner W)
    (g : Geometry S) (hit : S → S → Bool) (shared : Shared Reader W) (w : W)
    (f : Indexed E W S) (op : SpatialOp E W S) :
    let visits := spatialVisits g layout.height hit w f op
    visits.length ≤ layout.visits w op.cut ∧ (op.cut.Decoded shared w → visits ≠ []) := by
  have tree (viable : BoxCover g.dimensions → Bool) (row : E × S → Option (Event E)) :
      let visits := (f.tree layout.height).visits (fun e => g.bounds e.2) viable row
      visits.length ≤ layout.nodes ∧ visits ≠ [] := by
    have bounds := indexed_visits_bounded f layout.height (fun e => g.bounds e.2) viable row
    exact ⟨bounds.2,List.ne_nil_of_length_pos bounds.1⟩
  cases op with
  | entity => simp [spatialVisits,SpatialOp.cut,Layout.visits]
  | «seal» => simp [spatialVisits,SpatialOp.cut,Layout.visits,Cut.Decoded]
  | close who =>
    by_cases same : who = w
    · subst who; simp [spatialVisits,SpatialOp.cut,Layout.visits,Cut.Decoded]
    · simp [spatialVisits,SpatialOp.cut,Layout.visits,same,Ne.symm same]
  | activate who q | region who q =>
    by_cases same : who = w
    · subst who
      simp only [spatialVisits,SpatialOp.cut,Layout.visits]
      exact ⟨(tree _ _).1,fun _ => (tree _ _).2⟩
    · simp [spatialVisits,SpatialOp.cut,Layout.visits,same,Ne.symm same]

-- The visits chosen by the spatial program satisfy the publication rule for every watch.
theorem spatial_publication_visits [DecidableEq W] (positive : 0 < d) (layout : Layout Slot Owner W)
    (lease : Owner → Option W) (place : Placement EntityID W (ClosedShape d)) (shared : Shared Reader W)
    (f : Indexed EntityID W (ClosedShape d)) (op : SpatialOp EntityID W (ClosedShape d))
    (capacity : f.rows.length ≤ layout.entities) (w : W) :
    let p := spatialProgram layout lease ClosedShape.intersects place (ClosedShape.geometry d)
    let visits := p.visits w f op
    visits.filterMap id = p.rows w f op ∧ visits.length ≤ p.layout.visits w (p.cut op) ∧
      ((p.cut op).Decoded shared w → visits ≠ []) := by
  have leaves : layout.entities ≤ 2^layout.height := heap_height_le.mp (Nat.le_refl _)
  exact ⟨spatial_visit_rows positive w f op (Nat.le_trans capacity leaves),
    spatial_visit_cost layout _ _ shared w f op⟩

section
variable {Slot Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
variable {p : Program Slot Owner Watch Value Op Row}
local notation "X" => Executable Slot Owner Reader Watch Value Op Row

theorem executable_read_limits {x y : X}
    (step : Executable.Step p bound x (.read w v rows used budget room) y) :
    0 < used ∧ used ≤ budget ∧ 0 < room ∧ rows.length ≤ room ∧
      ((y.cursors w v).remaining ≠ [] → used = budget ∨ rows.length = room) := by
  cases step with
  | read x w win found needed nonterminal visits tail work split budget room charged buffer stop =>
    exact ⟨List.length_pos_iff.mpr work,charged,buffer.1,buffer.2,by
      simpa [consume,Cursor.consume] using stop⟩

theorem executable_issued_work {x y : X}
    (pub : Executable.Step p bound x (.writer a (some op) done) y) (w : Watch) :
    (y.cursors w y.machine.store.root).remaining.length ≤ p.layout.visits w (p.cut op) := by
  cases pub with
  | publish m book actor front back i d draft openHead matched final enabled intent charge access visits
      issued req legal reserve address version cost =>
    simpa [issue,Cursor.start,Machine.cut,Machine.commit,Store.commit] using (cost w).1

-- Decoded commits install the source visits, including silent branches.
theorem executable_issued_visits {x y : X}
    (pub : Executable.Step p bound x (.writer a (some op) done) y)
    (decoded : (p.cut op).Decoded x.machine.shared w) :
    (y.cursors w y.machine.store.root).remaining = p.visits w x.machine.observe op := by
  cases pub with
  | publish m book actor front back i d draft openHead matched final enabled intent charge access visits
      issued req legal reserve address version cost walk =>
    simpa [issue,Cursor.start,Machine.cut,Machine.commit,Store.commit] using walk w decoded

theorem executable_read_prefix {x y : X}
    (step : Executable.Step p bound x (.read w v rows used budget room) y) :
    rows = ((x.cursors w v).remaining.take used).filterMap id ∧
      (y.cursors w v).remaining = (x.cursors w v).remaining.drop used := by
  cases step with
  | read x w win found needed nonterminal visits tail work split =>
    simp [split,consume,Cursor.consume]

private theorem work_step {x y : X} (step : Executable.Step p bound x act y)
    (past : v ≤ x.machine.store.root) (w : Watch) :
    act.work w v + (y.cursors w v).remaining.length = (x.cursors w v).remaining.length := by
  cases step with
  | publish m book actor front back i d =>
    have earlier : v ≠ m.store.root+1 := by change v ≤ m.store.root at past; omega
    simp [Action.work,issue,earlier]
  | read x who win found needed nonterminal visits tail work split =>
    by_cases whoEq : who = w <;> by_cases version : win.lower = v
    · subst who; subst v
      simp [Action.work,consume,Cursor.consume,split]
    all_goals simp_all [Action.work,consume,Locus.set,eq_comm]
  | _ => simp [Action.work]

theorem executable_work_conserved {x y : X} (run : Executable.Run p bound x acts y)
    (past : v ≤ x.machine.store.root) (w : Watch) :
    (acts.map (Action.work w v)).sum + (y.cursors w v).remaining.length =
      (x.cursors w v).remaining.length := by
  induction run with
  | refl => simp
  | next step _ ih =>
    have first := work_step step past w
    have rest := ih (executable_receipt_step step past w).1
    simp only [List.map_cons,List.sum_cons]; omega

-- Includes silent visits and arbitrary intervening actions on other versions.
theorem executable_version_work {x y z : X}
    (pub : Executable.Step p bound x (.writer a (some op) done) y)
    (run : Executable.Run p bound y acts z) (w : Watch) :
    (acts.map (Action.work w y.machine.store.root)).sum +
      (z.cursors w y.machine.store.root).remaining.length ≤ p.layout.visits w (p.cut op) := by
  rw [executable_work_conserved run (Nat.le_refl _) w]
  exact executable_issued_work pub w

def Action.charge (w : Watch) : Action Owner Watch Op Row → Option (Nat × Nat)
  | .read who _ rows used _ _ => if who = w then some (used,rows.length) else none
  | _ => none

-- Results at the end of a valid Read with positive budget and output room.
inductive ReadResult where
  | caughtUp (through : Nat)
  | more (through : Nat)
  | closed (cut : Nat)
  deriving DecidableEq

def ReadResult.through : ReadResult → Nat
  | .caughtUp v | .more v => v
  | .closed cut => cut-1

def Cut.targets (w : Watch) : Cut Watch → Prop
  | .activate who | .region who | .close who => who = w
  | .keep | .seal => False

-- Only activity independent of this subscription's owner may interleave.
def Action.Other (x : X) (w : Watch) : Action Owner Watch Op Row → Prop
  | .invoke _ cut => ¬cut.targets w
  | .writer actor _ _ => ¬(x.calls actor).cut.targets w
  | .read who .. | .advance who _ | .giveBack who | .release who .. => who ≠ w
  | .passive => True

omit [DecidableEq Slot] [DecidableEq Owner] [DecidableEq Reader] in
private theorem other_uncharged (x : X) {act : Action Owner Watch Op Row} (h : act.Other x w) : act.charge w = none := by
  cases act <;> simp_all [Action.Other,Action.charge]

-- The lease's activation and the head observed before the first visit stay
-- fixed for the whole call. Advances publish a completely consumed group.
inductive ReadLoop (p : Program Slot Owner Watch Value Op Row) (bound : Nat) (w : Watch)
    (activation limit : Nat) :
    X → Nat → Nat → List (Action Owner Watch Op Row) → X → Nat → Nat → ReadResult → Prop
  | caughtUp (win : Window) (live : x.machine.shared.watches w = some win) (lease : win.first = activation)
      (caught : win.lower = limit+1) :
      ReadLoop p bound w activation limit x budget room [] x budget room (.caughtUp limit)
  | more (win : Window) (live : x.machine.shared.watches w = some win) (lease : win.first = activation)
      (pending : activation < win.lower ∧ win.lower ≤ limit) (spent : budget = 0 ∨ room = 0)
      (unfinished : win.Needs x.machine.shared.root win.lower ∧ win.closed ≠ some win.lower ∧
        (x.cursors w win.lower).remaining ≠ []) :
      ReadLoop p bound w activation limit x budget room [] x budget room (.more (win.lower-1))
  | read (step : Executable.Step p bound x (.read w v rows used budget room) y)
      (within : activation < v ∧ v ≤ limit)
      (rest : ReadLoop p bound w activation limit y (budget-used) (room-rows.length) acts z left space result) :
      ReadLoop p bound w activation limit x budget room (.read w v rows used budget room::acts) z left space result
  | advance (step : Executable.Step p bound x (.advance w v) y) (within : activation < v ∧ v ≤ limit)
      (rest : ReadLoop p bound w activation limit y budget room acts z left space result) :
      ReadLoop p bound w activation limit x budget room (.advance w v::acts) z left space result
  | interleave (step : Executable.Step p bound x act y) (other : act.Other x w)
      (rest : ReadLoop p bound w activation limit y budget room acts z left space result) :
      ReadLoop p bound w activation limit x budget room (act::acts) z left space result
  | giveBack (step : Executable.Step p bound x (.giveBack w) y) (win : Window)
      (live : x.machine.shared.watches w = some win) (atCut : win.closed = some win.lower)
      (within : win.lower ≤ limit)
      (rest : ReadLoop p bound w activation limit y budget room acts z left space (.closed win.lower)) :
      ReadLoop p bound w activation limit x budget room (.giveBack w::acts) z left space (.closed win.lower)
  | terminal (step : Executable.Step p bound x (.release w cut .drain) y)
      (within : activation < cut ∧ cut ≤ limit) :
      ReadLoop p bound w activation limit x budget room [.release w cut .drain] y budget room (.closed cut)

structure ReadCall (p : Program Slot Owner Watch Value Op Row) (bound : Nat) (w : Watch)
    (x : X) (budget room : Nat) (acts : List (Action Owner Watch Op Row)) (y : X)
    (left space : Nat) (result : ReadResult) : Prop where
  start : ∃ win, x.machine.shared.watches w = some win ∧ win.first < win.lower ∧
    0 < budget ∧ 0 < room ∧ ReadLoop p bound w win.first x.machine.store.root x budget room acts y left space result

private theorem ReadLoop.run {x y : X} (call : ReadLoop p bound w a h x budget room acts y left space result) :
    Executable.Run p bound x acts y := by
  induction call with
  | caughtUp | more => exact .refl _
  | read step _ _ ih | advance step _ _ ih | interleave step _ _ ih => exact .next step ih
  | giveBack step _ _ _ _ _ ih => exact .next step ih
  | terminal step => exact .next step (.refl _)

theorem ReadCall.run {x y : X} (call : ReadCall p bound w x budget room acts y left space result) :
    Executable.Run p bound x acts y := by
  obtain ⟨_,_,_,_,_,loop⟩ := call.start
  exact loop.run

-- Once the closing version is next and lies inside the sample, every completed
-- suffix releases that lease without spending a visit or an output slot.
theorem ReadLoop.at_cut {x y : X} (loop : ReadLoop p bound w a h x budget room acts y left space result)
    (live : x.machine.shared.watches w = some win) (closed : win.closed = some win.lower)
    (sampled : win.lower ≤ h) : result = .closed win.lower ∧ left = budget ∧ space = room := by
  induction loop generalizing win with
  | caughtUp _ found _ caught =>
    cases Option.some.inj (found.symm.trans live)
    omega
  | more _ found _ _ _ unfinished =>
    cases Option.some.inj (found.symm.trans live)
    exact (unfinished.2.1 closed).elim
  | read step _ _ _ =>
    cases step with
    | read _ _ _ found _ nonterminal =>
      cases Option.some.inj (found.symm.trans live)
      exact (nonterminal closed).elim
  | advance step _ _ _ =>
    cases step with
    | advance _ _ _ found _ nonterminal =>
      cases Option.some.inj (found.symm.trans live)
      exact (nonterminal closed).elim
  | interleave step other _ ih =>
    obtain ⟨next,found,marked⟩ := executable_live_cut (.next step (.refl _)) live closed (by
      intro cut how member
      cases List.mem_singleton.mp member
      exact other rfl)
    have same : win.lower = next.lower := by
      apply Decidable.byContradiction
      intro moved
      obtain ⟨label,_,_⟩ := executable_frontier_origin step live found moved
      cases label
      exact other rfl
    simpa only [←same] using ih found (same ▸ marked) (same ▸ sampled)
  | giveBack step _ _ _ _ _ ih =>
    cases step
    exact ih live closed sampled
  | terminal step _ =>
    cases step with
    | release _ _ _ _ _ found marked =>
      cases Option.some.inj (found.symm.trans live)
      exact ⟨congrArg ReadResult.closed (Option.some.inj (marked.symm.trans closed)),rfl,rfl⟩

private theorem ReadLoop.budgeted {x y : X} (loop : ReadLoop p bound w a h x budget room acts y left space result) :
    ((acts.filterMap (Action.charge w)).map Prod.fst).sum + left = budget ∧
    ((acts.filterMap (Action.charge w)).map Prod.snd).sum + space = room := by
  induction loop with
  | caughtUp | more => simp
  | terminal => simp [List.filterMap_cons,Action.charge]
  | read step _ _ ih =>
    obtain ⟨_,within,_,fits,_⟩ := executable_read_limits step
    simp [Action.charge]
    omega
  | advance _ _ _ ih | giveBack _ _ _ _ _ _ ih => simpa [List.filterMap_cons,Action.charge] using ih
  | interleave _ other _ ih => simpa [List.filterMap_cons,other_uncharged _ other] using ih

theorem executable_call_budget {x y : X} (call : ReadCall p bound w x budget room acts y left space result) :
    ((acts.filterMap (Action.charge w)).map Prod.fst).sum + left = budget ∧
    ((acts.filterMap (Action.charge w)).map Prod.snd).sum + space = room := by
  obtain ⟨_,_,_,_,_,loop⟩ := call.start
  exact loop.budgeted

omit [DecidableEq Owner] in
private theorem version_charge (acts : List (Action Owner Watch Op Row)) (w : Watch) (v : Nat) :
    (acts.map (Action.work w v)).sum ≤ ((acts.filterMap (Action.charge w)).map Prod.fst).sum := by
  induction acts with
  | nil => simp
  | cons a tail ih =>
    cases a with
    | read who version rows used b r =>
      by_cases who = w <;> by_cases version = v <;> simp_all [Action.work,Action.charge] <;> omega
    | _ => simpa [List.filterMap_cons,Action.work,Action.charge] using ih

theorem executable_advance_cost {x y : X} (call : ReadCall p bound w x budget room acts y left space result)
    (past : v ≤ x.machine.store.root) (advanced : Action.advance w v ∈ acts) :
    (x.cursors w v).remaining.length ≤ budget := by
  obtain ⟨pre,post,m,n,labels,ran,finish,_⟩ := call.run.split advanced
  have consumed := executable_work_conserved ran past w
  rw [(executable_advance_empty finish).1] at consumed
  have paid := version_charge pre w v
  have funds := (executable_call_budget call).1
  rw [labels] at funds
  simp only [List.filterMap_append,List.map_append,List.sum_append] at funds
  simp only [List.length_nil,Nat.add_zero] at consumed
  omega

private theorem stays_registered {x y : X} (step : Executable.Step p bound x act y)
    (live : Registered x.machine.shared w) (held : ∀ cut how, act ≠ .release w cut how) :
    Registered y.machine.shared w := by
  obtain ⟨win,found⟩ := live
  cases step with
  | invoke | read | giveBack => exact ⟨win,found⟩
  | localWork _ _ _ _ _ _ _ _ same | passive _ _ _ _ _ same => exact ⟨win,(congrFun same w).trans found⟩
  | publish m book a front back i d =>
    exact registered_cut _ _ ⟨win,found⟩
  | advance x who old present =>
    by_cases eq : w = who
    · subst who; exact ⟨{old with lower := old.lower+1},by simp⟩
    · exact ⟨win,by simpa [Locus.set,eq] using found⟩
  | release x who win cut how =>
    have diff : w ≠ who := by rintro rfl; exact held cut how rfl
    exact ⟨_,by simpa [Locus.set,diff] using found⟩

private theorem crossing {x y : X} (run : Executable.Run p bound x acts y)
    (old : x.machine.shared.watches w = some win) (last : y.machine.shared.watches w = some final)
    (low : win.lower ≤ v) (high : v < final.lower) (held : ∀ cut how, Action.release w cut how ∉ acts) :
    Action.advance w v ∈ acts := by
  induction run generalizing win with
  | refl => cases Option.some.inj (old.symm.trans last); omega
  | next step _ ih =>
    obtain ⟨next,found⟩ := stays_registered step ⟨win,old⟩ (fun cut how h => held cut how (h ▸ .head _))
    by_cases below : next.lower ≤ v
    · exact .tail _ (ih found last below (fun cut how h => held cut how (.tail _ h)))
    · have moved : win.lower ≠ next.lower := by omega
      obtain ⟨label,one,_⟩ := executable_frontier_origin step old found moved
      have equal : win.lower = v := by omega
      rw [label,equal]; exact .head _

private theorem ReadLoop.window {x y : X} (loop : ReadLoop p bound w a h x budget room acts y left space result)
    (atVersion : Action.read w v rows used b r ∈ acts) : a < v ∧ v ≤ h := by
  induction loop with
  | caughtUp | more => cases atVersion
  | terminal => simp at atVersion
  | read _ within _ ih =>
    rcases List.mem_cons.mp atVersion with same | later
    · cases same; exact within
    · exact ih later
  | advance _ _ _ ih | giveBack _ _ _ _ _ _ ih => exact ih ((List.mem_cons.mp atVersion).resolve_left (by simp))
  | interleave _ other _ ih =>
    rcases List.mem_cons.mp atVersion with same | later
    · subst_vars; exact False.elim (other rfl)
    · exact ih later

-- Changes in one call fall in the lease interval observed at entry, even
-- when other writers publish between two visits.
theorem executable_call_window {x y : X} (call : ReadCall p bound w x budget room acts y left space result)
    (live : x.machine.shared.watches w = some win)
    (atVersion : Action.read w v rows used b r ∈ acts) : win.first < v ∧ v ≤ x.machine.store.root := by
  obtain ⟨old,found,_,_,_,loop⟩ := call.start
  cases Option.some.inj (found.symm.trans live)
  exact loop.window atVersion

private theorem last_cons_of_mem {v : α} {tail : List α} (head : α) (mem : v ∈ tail) :
    (head::tail).getLast? = tail.getLast? := by cases tail with | nil => cases mem | cons => rfl

private theorem ReadLoop.release {x y : X} (loop : ReadLoop p bound w a h x budget room acts y left space result)
    (release : Action.release w cut how ∈ acts) :
    how = .drain ∧ result = .closed cut ∧ acts.getLast? = some (.release w cut how) := by
  induction loop with
  | caughtUp | more => cases release
  | terminal => cases List.mem_singleton.mp release; exact ⟨rfl,rfl,rfl⟩
  | read _ _ _ ih | advance _ _ _ ih | giveBack _ _ _ _ _ _ ih =>
    have mem := (List.mem_cons.mp release).resolve_left (by simp)
    obtain ⟨drain,closed,last⟩ := ih mem
    exact ⟨drain,closed,(last_cons_of_mem _ mem).trans last⟩
  | interleave _ other _ ih =>
    rcases List.mem_cons.mp release with same | mem
    · subst_vars; exact False.elim (other rfl)
    · obtain ⟨drain,closed,last⟩ := ih mem
      exact ⟨drain,closed,(last_cons_of_mem _ mem).trans last⟩

-- The owner's only release in a Read is the final drain with its stated cut.
theorem executable_call_release {x y : X} (call : ReadCall p bound w x budget room acts y left space result)
    (release : Action.release w cut how ∈ acts) :
    how = .drain ∧ result = .closed cut ∧ acts.getLast? = some (.release w cut how) := by
  obtain ⟨_,_,_,_,_,loop⟩ := call.start
  exact loop.release release

private theorem ReadLoop.drain {x y : X} (loop : ReadLoop p bound w a h x b r acts y left space result)
    (closed : result = .closed cut) :
    ∃ pre z win, acts = pre ++ [.release w cut .drain] ∧ Executable.Run p bound x pre z ∧
      Executable.Step p bound z (.release w cut .drain) y ∧
      z.machine.shared.watches w = some win ∧ win.closed = some cut ∧ win.lower = cut := by
  induction loop with
  | caughtUp | more => cases closed
  | terminal step =>
    cases closed
    cases step with
    | release x who win cut how found marked atCut clear =>
      exact ⟨[],_,win,rfl,.refl _,.release _ _ _ _ _ found marked atCut clear,found,marked,atCut rfl⟩
  | read step _ _ ih | advance step _ _ ih | interleave step _ _ ih | giveBack step _ _ _ _ _ ih =>
    obtain ⟨pre,z,win,word,r,release,found,marked,atCut⟩ := ih closed
    exact ⟨_::pre,z,win,by rw [word]; rfl,.next step r,release,found,marked,atCut⟩

-- The returned Through is the last complete version just before terminal
-- release, including when earlier rows were copied in this call.
theorem executable_terminal_frontier {x y : X} (call : ReadCall p bound w x budget room acts y left space (.closed cut)) :
    ∃ pre z win, acts = pre ++ [.release w cut .drain] ∧ Executable.Run p bound x pre z ∧
      Executable.Step p bound z (.release w cut .drain) y ∧ z.machine.shared.watches w = some win ∧
      win.closed = some cut ∧ win.lower = cut ∧ (ReadResult.closed cut).through = win.lower-1 := by
  obtain ⟨_,_,_,_,_,loop⟩ := call.start
  obtain ⟨pre,z,win,word,r,release,live,marked,atCut⟩ := loop.drain rfl
  exact ⟨pre,z,win,word,r,release,live,marked,atCut,by rw [atCut]; rfl⟩

theorem executable_terminal_release {x y : X} (call : ReadCall p bound w x budget room acts y left space (.closed cut)) :
    acts.getLast? = some (.release w cut .drain) := by
  obtain ⟨_,_,_,word,_⟩ := executable_terminal_frontier call
  simp [word]

def ReadResult.Holds (y : X) (w : Watch) (activation limit left space : Nat) : ReadResult → Prop
  | .caughtUp through => through = limit ∧ ∃ win, y.machine.shared.watches w = some win ∧
      win.first = activation ∧ win.lower = through+1
  | .more through => ∃ win, y.machine.shared.watches w = some win ∧ win.first = activation ∧
      through = win.lower-1 ∧ (activation < win.lower ∧ win.lower ≤ limit) ∧ (left = 0 ∨ space = 0) ∧
      win.Needs y.machine.shared.root win.lower ∧ win.closed ≠ some win.lower ∧
      (y.cursors w win.lower).remaining ≠ []
  | .closed cut => activation < cut ∧ cut ≤ limit ∧ y.machine.shared.watches w = none

private theorem ReadLoop.result {x y : X} {outcome : ReadResult} (loop : ReadLoop p bound w a h x budget room acts y left space outcome) :
    outcome.Holds y w a h left space := by
  induction loop with
  | caughtUp win live lease caught => exact ⟨rfl,win,live,lease,caught⟩
  | more win live lease pending spent unfinished => exact ⟨win,live,lease,rfl,pending,spent,unfinished⟩
  | terminal step within => exact ⟨within.1,within.2,by cases step; simp [set]⟩
  | read _ _ _ ih | advance _ _ _ ih | interleave _ _ _ ih | giveBack _ _ _ _ _ _ ih => exact ih

theorem executable_call_result {x y : X} (call : ReadCall p bound w x budget room acts y left space result)
    (live : x.machine.shared.watches w = some win) :
    result.Holds y w win.first x.machine.store.root left space := by
  obtain ⟨old,found,_,_,_,loop⟩ := call.start
  cases Option.some.inj (found.symm.trans live)
  exact loop.result

-- Catching up through an originally outstanding group requires paying for
-- its full remaining traversal, even across unrelated concurrent actions.
theorem executable_caught_up_cost {x y : X} (call : ReadCall p bound w x budget room acts y left space (.caughtUp h))
    (live : x.machine.shared.watches w = some win) (outstanding : win.lower ≤ v ∧ v ≤ h) :
    (x.cursors w v).remaining.length ≤ budget := by
  obtain ⟨head,final,found,_,lower⟩ := executable_call_result call live
  apply executable_advance_cost call (by omega)
  apply crossing call.run live found outstanding.1 (by omega)
  intro cut how released
  cases (executable_call_release call released).2.1

end
end Locus
