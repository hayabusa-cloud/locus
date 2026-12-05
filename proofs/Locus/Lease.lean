import Locus.Scan

namespace Locus

-- Natural numbers model the uint64 words only while the explicit bound holds.
structure Lease where
  word : Nat
  lower : Nat
  deriving DecidableEq

inductive Lease.Step : Lease → Lease → Prop
  | claim (s : Lease) (idle : s.word % 4 = 0) (room : s.word < 2^64-4) :
      Step s {s with word := s.word+1}
  | advance (s : Lease) (next : Nat) (forward : s.lower ≤ next) :
      Step s {s with lower := next}
  | release (s : Lease) (active : s.word % 4 = 1) :
      Step s {s with word := s.word+1}
  | finish (s : Lease) (returning : s.word % 4 = 2) :
      Step s {s with word := s.word+2}
  | abandon (s : Lease) (active : s.word % 4 = 1) :
      Step s {s with word := s.word+3}

def Lease.Safe (s : Lease) : Prop :=
  s.word ≤ 2^64-4 ∧ s.word % 4 ≠ 3

theorem lease_step_safe {a b : Lease} (safe : a.Safe) (step : Lease.Step a b) :
    b.Safe := by
  cases step <;> simp_all [Lease.Safe] <;> omega

theorem lease_step_monotone {a b : Lease} (step : Lease.Step a b) :
    a.word ≤ b.word ∧ a.lower ≤ b.lower := by
  cases step <;> simp_all

inductive Lease.Run : Lease → Lease → Prop
  | refl (s : Lease) : Run s s
  | next (step : Step a b) (rest : Run b c) : Run a c

theorem lease_run_monotone {a b : Lease} (run : Lease.Run a b) :
    a.word ≤ b.word ∧ a.lower ≤ b.lower := by
  induction run with
  | refl => omega
  | next step rest ih => have := lease_step_monotone step; omega

theorem lease_run_safe {a b : Lease} (safe : a.Safe) (run : Lease.Run a b) : b.Safe := by
  induction run with
  | refl => exact safe
  | next step rest ih => exact ih (lease_step_safe safe step)

-- Double sampling cannot hide a return/reuse cycle. Even an unsuccessful
-- acquisition consumes its generation; the word never wraps.
theorem stable_lease_samples {a b c : Lease}
    (first : Lease.Run a b) (second : Lease.Run b c) (same : a.word = c.word) :
    b.word = a.word := by
  have := lease_run_monotone first
  have := lease_run_monotone second
  omega

theorem stale_release_isolated {a b : Lease} (returned : lease < a.word)
    (run : Lease.Run a b) : b.word ≠ lease := by
  have := lease_run_monotone run
  omega

structure Registration where
  lease : Nat
  first : Nat
  closed : Option Nat

def beforeCut (cut : Option Nat) (v : Nat) : Prop :=
  match cut with | none => True | some c => v ≤ c

def Registration.Owes (r : Registration) (raw : Lease) (root v : Nat) : Prop :=
  r.lease ≠ 0 ∧ raw.word = r.lease ∧ raw.word % 4 = 1 ∧
  max r.first raw.lower ≤ v ∧ v ≤ root ∧ beforeCut r.closed v

def Registration.window (r : Registration) (raw : Lease) : Option Window :=
  if r.lease ≠ 0 ∧ raw.word = r.lease ∧ raw.word % 4 = 1 then
    some ⟨r.first, raw.lower, r.closed⟩ else none

theorem raw_window_exact (r : Registration) (raw : Lease) :
    r.Owes raw root v ↔ ∃ w, r.window raw = some w ∧ w.Needs root v := by
  by_cases active : r.lease ≠ 0 ∧ raw.word = r.lease ∧ raw.word % 4 = 1
  · have window : r.window raw = some ⟨r.first,raw.lower,r.closed⟩ := by
      unfold Registration.window
      split
      · rfl
      · contradiction
    rw [window]
    constructor
    · intro h
      exact ⟨_,rfl,h.2.2.2⟩
    · rintro ⟨w,equal,needed⟩
      cases equal
      exact ⟨active.1,active.2.1,active.2.2,needed⟩
  · have window : r.window raw = none := by
      unfold Registration.window
      split
      · contradiction
      · rfl
    rw [window]
    constructor
    · intro h; exact False.elim (active ⟨h.1,h.2.1,h.2.2.1⟩)
    · rintro ⟨w,h,_⟩; cases h

-- A protected frame fixes the registration at base. Later commits either
-- preserve that generation and tighten its cut, or activate strictly later.
def Registration.Extends (base : Nat) (frozen current : Registration) : Prop :=
  (current.lease = frozen.lease ∧ current.first = frozen.first ∧
    ∀ v, beforeCut current.closed v → beforeCut frozen.closed v) ∨
  base < current.first

theorem registration_reflexive (base : Nat) (r : Registration) : r.Extends base r :=
  Or.inl ⟨rfl,rfl,fun _ h => h⟩

theorem registration_close {frozen current : Registration}
    (extension : frozen.Extends base current) (openCut : current.closed = none) :
    frozen.Extends base {current with closed := some cut} := by
  rcases extension with ⟨same,first,tighter⟩ | fresh
  · exact Or.inl ⟨same,first,by intro v needed; apply tighter; simp [openCut, beforeCut]⟩
  · exact Or.inr fresh

theorem registration_fresh (frozen next : Registration) (fresh : base < next.first) :
    frozen.Extends base next := Or.inr fresh

theorem old_obligation_uses_frozen {frozen current : Registration} {raw : Lease}
    (extension : frozen.Extends base current) (old : v < base)
    (owed : current.Owes raw root v) :
    frozen.lease ≠ 0 ∧ raw.word = frozen.lease ∧
    frozen.first ≤ v ∧ raw.lower ≤ v ∧ beforeCut frozen.closed v := by
  rcases extension with ⟨same,first,tighter⟩ | fresh
  · have low := owed.2.2.2.1
    exact ⟨by simpa [same] using owed.1, owed.2.1.trans same,
      by omega, by omega, tighter v owed.2.2.2.2.2⟩
  · have low := owed.2.2.2.1
    omega

-- The interval bounds can be read between two states of the raw slot.
def scanSkips (frozen : Registration) (first middle last : Lease) (v : Nat) : Prop :=
  frozen.lease = 0 ∨ ¬beforeCut frozen.closed v ∨ first.word ≠ frozen.lease ∨
    last.word ≠ first.word ∨ v < max frozen.first middle.lower

-- Publication already bounds the generation at the start of the scan.
-- Only the last word needs to be read to validate the interval.
theorem scanSkips_one_sample {frozen : Registration} {first middle last : Lease} {v : Nat}
    (captured : frozen.lease ≤ first.word)
    (toBounds : Lease.Run first middle) (toCheck : Lease.Run middle last) :
    scanSkips frozen first middle last v ↔
      frozen.lease = 0 ∨ ¬beforeCut frozen.closed v ∨ last.word ≠ frozen.lease ∨
        v < max frozen.first middle.lower := by
  by_cases same : first.word = frozen.lease
  · simp [scanSkips, same]
  · have lo := (lease_run_monotone toBounds).1
    have hi := (lease_run_monotone toCheck).1
    have later : last.word ≠ frozen.lease := by omega
    simp [scanSkips, same, later]

theorem frozen_scan_sound {frozen current : Registration}
    {first middle last now : Lease}
    (extension : frozen.Extends base current) (old : v < base)
    (generation : frozen.lease ≤ first.word)
    (firstRead : Lease.Run first middle) (secondRead : Lease.Run middle last)
    (later : Lease.Run last now) (skip : scanSkips frozen first middle last v) :
    ¬current.Owes now root v := by
  intro owed
  have h := old_obligation_uses_frozen extension old owed
  have m1 := lease_run_monotone firstRead
  have m2 := lease_run_monotone secondRead
  have m3 := lease_run_monotone later
  rcases (scanSkips_one_sample generation firstRead secondRead).mp skip with
    absent | closed | different | advanced
  · exact h.1 absent
  · exact closed h.2.2.2.2
  · apply different; omega
  · have lower := h.2.2.1
    have lower := h.2.2.2.1
    omega

-- At capture, a published registration is no newer than the raw lease.
-- Monotone generations preserve that ordering throughout the scan.
theorem frozen_generation_bound {frozen : Registration} {first next : Lease}
    (captured : frozen.lease ≤ first.word) (run : Lease.Run first next) :
    frozen.lease ≤ next.word := by
  have := lease_run_monotone run
  omega

theorem history_scan_from_raw [DecidableEq Watch]
    {s : Shared Reader Watch} (scan : HistoryScan Watch) (valid : scan.Valid s)
    {frozen current : Registration} {first middle last now : Lease}
    (window : s.watches w = current.window now)
    (extension : frozen.Extends scan.base current)
    (generation : frozen.lease ≤ first.word)
    (firstRead : Lease.Run first middle) (secondRead : Lease.Run middle last)
    (later : Lease.Run last now) (skip : scanSkips frozen first middle last scan.retired) :
    (scan.observe w).Valid s := by
  apply history_scan_observe scan valid
  intro owed
  have raw : current.Owes now s.root scan.retired := by
    apply (raw_window_exact current now).mpr
    simpa [Shared.Owes,window] using owed
  exact frozen_scan_sound extension valid.1 generation firstRead secondRead later skip raw

structure WatchCell where
  raw : Lease
  record : Registration

def WatchCell.Safe (s : WatchCell) : Prop :=
  s.raw.Safe ∧ s.record.lease ≤ s.raw.word

inductive WindowStep (root : Nat) : Option Window → Option Window → Prop
  | idle (window) : WindowStep root window window
  | activate : WindowStep root none (some ⟨root,root,none⟩)
  | advance (w : Window) (next : Nat) (forward : w.lower ≤ next) :
      WindowStep root (some w) (some {w with lower := next})
  | close (w : Window) (openCut : w.closed = none) :
      WindowStep root (some w) (some {w with closed := some root})
  | cancel (w) : WindowStep root w none

inductive WatchCell.Step (root : Nat) : WatchCell → WatchCell → Prop
  | lease (s : WatchCell) (next : Lease) (step : Lease.Step s.raw next) :
      Step root s {s with raw := next}
  | activate (s : WatchCell) (fresh : s.record.lease < s.raw.word)
      (active : s.raw.word % 4 = 1) (lower : s.raw.lower = root) :
      Step root s {s with record := ⟨s.raw.word,root,none⟩}
  | close (s : WatchCell) (openCut : s.record.closed = none) :
      Step root s {s with record := {s.record with closed := some root}}

theorem watch_cell_safe {a b : WatchCell} (safe : a.Safe) (step : WatchCell.Step root a b) :
    b.Safe := by
  cases step with
  | lease next step =>
      exact ⟨lease_step_safe safe.1 step,Nat.le_trans safe.2 (lease_step_monotone step).1⟩
  | activate => exact ⟨safe.1,Nat.le_refl _⟩
  | close => exact safe

theorem inactive_window (record : Registration) (raw : Lease) (inactive : raw.word % 4 ≠ 1) :
    record.window raw = none := by
  simp [Registration.window,inactive]

theorem unmatched_window (record : Registration) (raw : Lease) (different : raw.word ≠ record.lease) :
    record.window raw = none := by
  simp [Registration.window,different]

theorem active_window (record : Registration) (raw : Lease)
    (active : record.lease ≠ 0 ∧ raw.word = record.lease ∧ raw.word % 4 = 1) :
    record.window raw = some ⟨record.first,raw.lower,record.closed⟩ := by
  unfold Registration.window
  split
  · rfl
  · contradiction

theorem absent_window (record : Registration) (raw : Lease)
    (inactive : ¬(record.lease ≠ 0 ∧ raw.word = record.lease ∧ raw.word % 4 = 1)) :
    record.window raw = none := by
  unfold Registration.window
  split
  · contradiction
  · rfl

theorem watch_step_projects {a b : WatchCell}
    (safe : a.Safe) (step : WatchCell.Step root a b) :
    WindowStep root (a.record.window a.raw) (b.record.window b.raw) := by
  cases step with
  | lease next step =>
      cases step with
      | claim idle room =>
          have different : a.raw.word+1 ≠ a.record.lease := by have := safe.2; omega
          rw [unmatched_window a.record {a.raw with word := a.raw.word+1} different]
          exact .cancel _
      | advance next forward =>
          by_cases active : a.record.lease ≠ 0 ∧ a.raw.word = a.record.lease ∧ a.raw.word % 4 = 1
          · have one := active_window a.record a.raw active
            have two := active_window a.record {a.raw with lower := next} active
            rw [one,two]
            exact .advance _ _ forward
          · have one := absent_window a.record a.raw active
            have two := absent_window a.record {a.raw with lower := next} active
            rw [one,two]; exact .idle _
      | release active =>
          have different : a.raw.word+1 ≠ a.record.lease := by have := safe.2; omega
          rw [unmatched_window a.record {a.raw with word := a.raw.word+1} different]
          exact .cancel _
      | finish returning =>
          have different : a.raw.word+2 ≠ a.record.lease := by have := safe.2; omega
          rw [unmatched_window a.record {a.raw with word := a.raw.word+2} different]
          exact .cancel _
      | abandon active =>
          have different : a.raw.word+3 ≠ a.record.lease := by have := safe.2; omega
          rw [unmatched_window a.record {a.raw with word := a.raw.word+3} different]
          exact .cancel _
  | activate fresh active lower =>
      have different : a.raw.word ≠ a.record.lease := by omega
      rw [unmatched_window _ _ different]
      have positive : a.raw.word ≠ 0 := by omega
      have newWindow : (Registration.mk a.raw.word root none).window a.raw = some ⟨root,root,none⟩ := by
        simp [Registration.window,positive,active,lower]
      rw [newWindow]
      exact .activate
  | close openCut =>
      by_cases active : a.record.lease ≠ 0 ∧ a.raw.word = a.record.lease ∧ a.raw.word % 4 = 1
      · have one := active_window a.record a.raw active
        have two := active_window {a.record with closed := some root} a.raw active
        rw [one,two]
        exact .close _ openCut
      · have one := absent_window a.record a.raw active
        have two := absent_window {a.record with closed := some root} a.raw active
        rw [one,two]; exact .idle _

theorem window_step_shared [DecidableEq Watch]
    (s : Shared Reader Watch) (safe : s.Safe) (found : s.watches w = old)
    (step : WindowStep s.root old next) :
    ({s with watches := set s.watches w next}).Safe := by
  cases step with
  | idle =>
      have unchanged : set s.watches w old = s.watches := by
        funext q
        by_cases same : q = w <;> simp [set,same,found]
      simpa [unchanged] using safe
  | activate => exact watch_cut s safe w
  | advance window next forward => exact history_advance s safe found forward
  | close window openCut => exact history_close s safe found openCut
  | cancel window => exact history_cancel s safe w

theorem watch_record_extension {a b : WatchCell} {frozen : Registration}
    (extension : frozen.Extends base a.record) (later : base < root)
    (step : WatchCell.Step root a b) : frozen.Extends base b.record := by
  cases step with
  | lease => exact extension
  | activate => exact Or.inr later
  | close openCut => exact registration_close extension openCut

theorem window_step_run [DecidableEq Reader] [DecidableEq Watch]
    (s : Shared Reader Watch) (found : s.watches w = old)
    (step : WindowStep s.root old next) :
    Shared.Run s {s with watches := set s.watches w next} := by
  cases step with
  | idle =>
      have unchanged : set s.watches w old = s.watches := by
        funext q
        by_cases same : q = w <;> simp [set,same,found]
      simpa [unchanged] using Shared.Run.refl s
  | activate => exact .next (.activate s w found) (.refl _)
  | advance window next forward => exact .next (.advance s w window next found forward) (.refl _)
  | close window openCut => exact .next (.close s w window found openCut) (.refl _)
  | cancel window => exact .next (.cancel s w) (.refl _)

theorem watch_raw_run {a b : WatchCell} (step : WatchCell.Step root a b) :
    Lease.Run a.raw b.raw := by
  cases step with
  | lease next step => exact .next step (.refl _)
  | activate => exact .refl _
  | close => exact .refl _

end Locus
