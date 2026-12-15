import Locus.Refinement

namespace Locus.Closing

abbrev Slot := Fin 65536
abbrev Cuts := Slot → Nat

structure Ticket where
  version : Nat
  slot : Slot

theorem ticket_word (t : Ticket) (bound : t.version < 2^47) :
    let word := rootWord t.version t.slot.val
    word / 65536 = t.version ∧ rootSlot word = t.slot.val ∧ word < 2^63 := by
  have fit := word_fits bound t.slot.isLt
  have ver := word_version_exact bound t.slot.isLt
  simpa [rootVersion, Nat.mod_eq_of_lt fit] using
    And.intro ver (And.intro (word_slot_exact (version := t.version) t.slot.isLt) fit)

def record (cuts : Cuts) (t : Ticket) : Cuts := fun w =>
  if w = t.slot then max (cuts w) t.version else cuts w

private theorem record_comm (cuts : Cuts) (a b : Ticket) :
    record (record cuts a) b = record (record cuts b) a := by
  funext w
  unfold record
  grind

private theorem recorded (cuts : Cuts) (t : Ticket) (known : t.version ≤ cuts t.slot) :
    record cuts t = cuts := by
  funext w
  by_cases h : w = t.slot <;> simp [record, h, Nat.max_eq_left known]

structure State where
  head : Nat
  individual : Bool
  ticket : Ticket
  cached : Cuts
  actual : Cuts  -- Latest published individual close of each slot in the logical history.

def State.resolve (s : State) : Cuts :=
  if s.individual = true ∧ s.ticket.version = s.head then record s.cached s.ticket else s.cached

structure Valid (s : State) : Prop where
  bound : s.ticket.version ≤ s.head + 1
  published : ∀ w, s.actual w ≤ s.head
  marker : s.individual = true → s.head ≤ s.ticket.version
  owner : s.individual = true → s.ticket.version = s.head → s.actual s.ticket.slot = s.head
  exact : s.resolve = s.actual

-- A successful head CAS comes from a protected base. A late announcement can
-- still win its own CAS after the head moved. A late helper may name any real cut.
inductive Step : State → State → Prop where
  | announce (s : State) (t : Ticket) (newer : s.ticket.version < t.version)
      (bound : t.version ≤ s.head + 1) (protectedBase : s.head < t.version → s.cached = s.actual) :
      Step s {s with ticket := t}
  | help (s : State) (t : Ticket) (real : t.version ≤ s.actual t.slot) :
      Step s {s with cached := record s.cached t}
  | ordinary (s : State) (protectedBase : s.cached = s.actual) :
      Step s {s with head := s.head + 1, individual := false}
  | close (s : State) (protectedBase : s.cached = s.actual) (named : s.ticket.version = s.head + 1) :
      Step s {s with head := s.head + 1, individual := true, actual := record s.actual s.ticket}

theorem initial : Valid ⟨1, false, ⟨0, 0⟩, fun _ => 0, fun _ => 0⟩ := by
  constructor <;> simp [State.resolve]

theorem preserves {s u : State} (ok : Valid s) (step : Step s u) : Valid u := by
  cases step with
  | announce t newer bound ready =>
    have passed (h : s.individual = true) : s.head < t.version :=
      Nat.lt_of_le_of_lt (ok.marker h) newer
    refine ⟨bound, ok.published, fun h => Nat.le_of_lt (passed h),
      fun h eq => ((Nat.ne_of_gt (passed h)) eq).elim, ?_⟩
    by_cases h : s.individual = true
    · have ne := Nat.ne_of_gt (passed h)
      simpa [State.resolve, ne] using ready (passed h)
    · simpa [State.resolve, h] using ok.exact
  | help t real =>
    refine ⟨ok.bound, ok.published, ok.marker, ok.owner, ?_⟩
    have eq : ({s with cached := record s.cached t}).resolve = record s.resolve t := by
      by_cases h : s.individual = true ∧ s.ticket.version = s.head <;>
        simp [State.resolve, h, record_comm]
    rw [eq, ok.exact, recorded _ _ real]
  | ordinary ready =>
    exact ⟨Nat.le_succ_of_le ok.bound, fun w => Nat.le_succ_of_le (ok.published w),
      by simp, by simp, by simpa [State.resolve] using ready⟩
  | close ready named =>
    refine ⟨by simp [named], ?_, by simp [named], ?_, ?_⟩
    · intro w
      have old := ok.published w
      simp [record, named]
      split <;> omega
    · have old := ok.published s.ticket.slot
      simp [record, named, Nat.max_eq_right (Nat.le_succ_of_le old)]
    · simp [State.resolve, named, ready]

inductive Run : State → State → Prop where
  | refl (s : State) : Run s s
  | next (step : Step s t) (rest : Run t u) : Run s u

theorem run_valid {s u : State} (ok : Valid s) (run : Run s u) : Valid u := by
  induction run with
  | refl => exact ok
  | next step _ ih => exact ih (preserves ok step)

-- A helper can pause after witnessing a published cut and record it after
-- arbitrarily many publications, even after the slot has changed hands.
theorem late_help {s u : State} (run : Run s u) (t : Ticket) (real : t.version ≤ s.actual t.slot) :
    Step u {u with cached := record u.cached t} := by
  apply Step.help
  induction run with
  | refl => exact real
  | next step _ ih =>
    apply ih
    cases step with
    | announce | help | ordinary => exact real
    | close => simp only [record]; split <;> omega

private theorem head_forward (step : Step s u) : s.head ≤ u.head := by
  cases step <;> simp

private theorem run_forward (run : Run s u) : s.head ≤ u.head := by
  induction run with
  | refl => exact Nat.le_refl _
  | next step _ ih => exact Nat.le_trans (head_forward step) ih

-- Between protection and a matching head CAS other callers may announce or
-- finish a cut. Once this head is ready, they cannot make it unready.
theorem protected_head {s u : State} (run : Run s u) (same : u.head = s.head)
    (ready : s.cached = s.actual) : u.cached = u.actual := by
  induction run with
  | refl => exact ready
  | next step rest ih =>
    have forward := head_forward step
    have later := run_forward rest
    apply ih (by omega)
    cases step with
    | announce => exact ready
    | help t real => simpa [ready] using recorded _ t real
    | ordinary | close => simp_all <;> omega

-- Protecting a marker can finish all accounting in one step, whatever the
-- publishing caller does next. The head, ticket and logical cuts stay fixed.
theorem protect (ok : Valid s) :
    ∃ u, (s = u ∨ Step s u) ∧ u.cached = s.actual ∧
      u.head = s.head ∧ u.ticket = s.ticket ∧ u.actual = s.actual := by
  by_cases h : s.individual = true ∧ s.ticket.version = s.head
  · have real : s.ticket.version ≤ s.actual s.ticket.slot := by simp [ok.owner h.1 h.2, h.2]
    exact ⟨_, Or.inr (.help s s.ticket real), by simpa [State.resolve, h] using ok.exact,
      rfl, rfl, rfl⟩
  · exact ⟨s, Or.inl rfl, by simpa [State.resolve, h] using ok.exact, rfl, rfl, rfl⟩

-- On an open, protected head, a contender can publish the existing ticket
-- or install its own and publish it. Neither path needs a free spatial frame.
theorem close_available (ok : Valid s) (ready : s.cached = s.actual) (mine : Slot) :
    ∃ p u, (s = p ∨ Step s p) ∧ Step p u ∧ u.head = s.head + 1 ∧
      u.actual p.ticket.slot = u.head ∧
      p.ticket.slot = (if s.ticket.version = s.head + 1 then s.ticket.slot else mine) := by
  by_cases h : s.ticket.version = s.head + 1
  · refine ⟨s, _, Or.inl rfl, .close s ready h, rfl, ?_, by simp [h]⟩
    simp [record, h, Nat.max_eq_right (Nat.le_succ_of_le (ok.published _))]
  · let t : Ticket := ⟨s.head + 1, mine⟩
    let p := {s with ticket := t}
    have before : s.ticket.version < t.version := Nat.lt_of_le_of_ne ok.bound h
    refine ⟨p, _, Or.inr (.announce s t before (Nat.le_refl _) (fun _ => ready)),
      .close p ready rfl, rfl, ?_, by simp [p, t, h]⟩
    simp [p, t, record, Nat.max_eq_right (Nat.le_succ_of_le (ok.published _))]

private theorem cut_after (run : Run s u) (w : Slot) :
    u.actual w = s.actual w ∨ s.head < u.actual w := by
  induction run with
  | refl => exact .inl rfl
  | next step _ ih =>
    rcases ih with same | later
    · rw [same]
      cases step with
      | announce | help | ordinary => exact .inl rfl
      | close ready named => simp only [record]; split <;> omega
    · exact .inr (Nat.lt_of_le_of_lt (head_forward step) later)

-- The registration was open when its frame was published. A cut newer
-- than that frame excludes every later edit from this watch's window.
theorem contact_open {base head sample : State} (ok : Valid base)
    (since : Run base head) (scan : Run head sample) (same : sample.head = head.head)
    (ready : head.cached = head.actual) (prior : base.actual w < start)
    (active : start ≤ base.head) (future : head.head < v) :
    sample.cached w ≤ base.head ↔ sample.actual w < start ∨ v < sample.actual w := by
  rw [protected_head scan same ready]
  have bound := (run_valid (run_valid ok since) scan).published w
  have cuts := cut_after scan w
  have earlier := cut_after since w
  omega

-- An earlier lease closed before activation. A live lease can reach its own
-- closing version but cannot advance beyond it.
theorem retained_interval {start next cut v : Nat} (started : start ≤ next)
    (lease : cut < start ∨ (start < cut ∧ next ≤ cut)) :
    (next ≤ v ∧ (cut < next ∨ v < cut)) ↔ (next ≤ v ∧ (cut ≤ start ∨ v < cut)) := by
  omega

end Locus.Closing
