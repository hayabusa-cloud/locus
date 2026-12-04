import Locus.Retention

namespace Locus

theorem root_monotone [DecidableEq Reader] {a b : Memory Reader}
    (step : Memory.Step a b) : a.root ≤ b.root := by
  cases step <;> simp_all <;> omega

-- A reader that was checked cannot validate the old token later, even if it
-- announces that token after the scan passed its hazard slot.
theorem checked_reader_stays_clear [DecidableEq Reader]
    {a b : Memory Reader}
    (step : Memory.Step a b) (older : v < a.root) (clear : a.view r ≠ some v) :
    b.view r ≠ some v := by
  cases step with
  | forget who =>
      by_cases same : r = who
      · subst r; simp [set]
      · simpa [set, same] using clear
  | announce => exact clear
  | validate who hazard =>
      by_cases same : r = who
      · subst r
        simp only [set_same, ne_eq, Option.some.injEq]
        omega
      · simpa [set, same] using clear
  | release who =>
      by_cases same : r = who
      · subst r; simp [set]
      · simpa [set, same] using clear
  | publish => exact clear
  | reclaim => exact clear

structure HazardScan (Reader : Type) where
  base : Nat
  retired : Nat
  checked : Reader → Bool

def HazardScan.Valid (scan : HazardScan Reader) (m : Memory Reader) : Prop :=
  scan.retired < scan.base ∧ scan.base ≤ m.root ∧
    ∀ r, scan.checked r = true → m.view r ≠ some scan.retired

def HazardScan.start (base retired : Nat) : HazardScan Reader :=
  ⟨base, retired, fun _ => false⟩

theorem scan_start (m : Memory Reader) (older : retired < m.root) :
    (HazardScan.start m.root retired).Valid m := by
  exact ⟨older, Nat.le_refl _, by intro r h; cases h⟩

theorem scan_transport [DecidableEq Reader] (scan : HazardScan Reader)
    (valid : scan.Valid a) (step : Memory.Step a b) : scan.Valid b := by
  refine ⟨valid.1, Nat.le_trans valid.2.1 (root_monotone step), ?_⟩
  intro r checked
  exact checked_reader_stays_clear step (by have := valid.1; have := valid.2.1; omega)
    (valid.2.2 r checked)

def HazardScan.observe [DecidableEq Reader] (scan : HazardScan Reader) (r : Reader) : HazardScan Reader :=
  {scan with checked := set scan.checked r true}

theorem scan_observe [DecidableEq Reader] (scan : HazardScan Reader)
    (valid : scan.Valid m) (safe : m.Safe) (clear : m.hazard r ≠ some scan.retired) :
    (scan.observe r).Valid m := by
  refine ⟨valid.1, valid.2.1, ?_⟩
  intro q checked
  by_cases same : q = r
  · subst q
    intro view
    exact clear (safe.2 r scan.retired view).1
  · exact valid.2.2 q (by simpa [HazardScan.observe, set, same] using checked)

theorem scan_complete (scan : HazardScan Reader) (valid : scan.Valid m)
    (complete : ∀ r, scan.checked r = true) : ∀ r, m.view r ≠ some scan.retired :=
  fun r => valid.2.2 r (complete r)

-- This execution is legal: a reader may announce the retired token after its
-- hazard was checked. Safety concerns validated reads, not raw announcements.
theorem late_announcement_safe [DecidableEq Reader] (scan : HazardScan Reader)
    (valid : scan.Valid m) (empty : m.view r = none) :
    scan.Valid {m with hazard := set m.hazard r (some scan.retired)} :=
  scan_transport scan valid (.announce m r scan.retired empty)

inductive Shared.Step [DecidableEq Reader] [DecidableEq Watch] :
    Shared Reader Watch → Shared Reader Watch → Prop
  | memory (s : Shared Reader Watch) (m : Memory Reader)
      (step : Memory.Step s.toMemory m)
      (unchanged : m.live = s.live) (root : m.root = s.root) :
      Step s {s with toMemory := m}
  | publish (s : Shared Reader Watch) :
      Step s {s with root := s.root+1, live := set s.live (s.root+1) true}
  | activate (s : Shared Reader Watch) (w : Watch) (empty : s.watches w = none) :
      Step s {s with watches := set s.watches w (some ⟨s.root,s.root,none⟩)}
  | advance (s : Shared Reader Watch) (w : Watch) (window : Window) (next : Nat)
      (found : s.watches w = some window) (forward : window.lower ≤ next) :
      Step s {s with watches := set s.watches w (some {window with lower := next})}
  | close (s : Shared Reader Watch) (w : Watch) (window : Window)
      (found : s.watches w = some window) (openWindow : window.closed = none) :
      Step s {s with watches := set s.watches w (some {window with closed := some s.root})}
  | cancel (s : Shared Reader Watch) (w : Watch) :
      Step s {s with watches := set s.watches w none}
  | reclaim (s : Shared Reader Watch) (v : Nat) (older : v < s.root)
      (readers : ∀ r, s.view r ≠ some v)
      (history : ∀ w window, s.watches w = some window → ¬window.Needs s.root v) :
      Step s {s with live := set s.live v false}

theorem shared_step_safe [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch}
    (safe : a.Safe) (step : Shared.Step a b) : b.Safe := by
  cases step with
  | memory m step unchanged root =>
      exact ⟨machine_invariant safe.1 step, by
        simpa [Shared.HistorySafe, unchanged, root] using safe.2⟩
  | publish => exact joint_publish a safe
  | activate w empty => exact watch_cut a safe w
  | advance w window next found forward => exact history_advance a safe found forward
  | close w window found openWindow => exact history_close a safe found openWindow
  | cancel w => exact history_cancel a safe w
  | reclaim v older readers history => exact joint_reclaim a safe older readers history

def Shared.Owes (s : Shared Reader Watch) (w : Watch) (v : Nat) : Prop :=
  ∃ window, s.watches w = some window ∧ window.Needs s.root v

theorem old_history_not_created [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch}
    (step : Shared.Step a b) (older : v < a.root) (clear : ¬a.Owes w v) : ¬b.Owes w v := by
  intro owed
  obtain ⟨window, found, needed⟩ := owed
  cases step with
  | memory m step unchanged root =>
      exact clear ⟨window, found, by simpa [root] using needed⟩
  | publish =>
      exact clear ⟨window, found, needed.1, by omega, needed.2.2⟩
  | activate who empty =>
      by_cases same : w = who
      · subst w
        have eq : window = ⟨a.root,a.root,none⟩ := by simpa [set] using found.symm
        subst window
        have low : max a.root a.root ≤ v := needed.1
        omega
      · exact clear ⟨window, by simpa [set, same] using found, needed⟩
  | advance who old next registered forward =>
      by_cases same : w = who
      · subst w
        have eq : window = {old with lower := next} := by simpa [set] using found.symm
        subst window
        exact clear ⟨old, registered, frontier_monotone forward needed⟩
      · exact clear ⟨window, by simpa [set, same] using found, needed⟩
  | close who old registered openWindow =>
      by_cases same : w = who
      · subst w
        have eq : window = {old with closed := some a.root} := by simpa [set] using found.symm
        subst window
        exact clear ⟨old, registered, needed.1, needed.2.1, by simp [openWindow]⟩
      · exact clear ⟨window, by simpa [set, same] using found, needed⟩
  | cancel who =>
      by_cases same : w = who
      · subst w; simp [set] at found
      · exact clear ⟨window, by simpa [set, same] using found, needed⟩
  | reclaim t old readers history => exact clear ⟨window, found, needed⟩

structure HistoryScan (Watch : Type) where
  base : Nat
  retired : Nat
  checked : Watch → Bool

def HistoryScan.Valid (scan : HistoryScan Watch) (s : Shared Reader Watch) : Prop :=
  scan.retired < scan.base ∧ scan.base ≤ s.root ∧
    ∀ w, scan.checked w = true → ¬s.Owes w scan.retired

theorem shared_root_monotone [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch}
    (step : Shared.Step a b) : a.root ≤ b.root := by
  cases step <;> simp_all

theorem history_scan_transport [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch}
    (scan : HistoryScan Watch) (valid : scan.Valid a) (step : Shared.Step a b) : scan.Valid b := by
  refine ⟨valid.1, Nat.le_trans valid.2.1 (shared_root_monotone step), ?_⟩
  intro w checked
  exact old_history_not_created step (by have := valid.1; have := valid.2.1; omega)
    (valid.2.2 w checked)

theorem history_scan_complete (scan : HistoryScan Watch) (valid : scan.Valid s)
    (complete : ∀ w, scan.checked w = true) :
    ∀ w window, s.watches w = some window → ¬window.Needs s.root scan.retired := by
  intro w window found needed
  exact valid.2.2 w (complete w) ⟨window, found, needed⟩

def HistoryScan.observe [DecidableEq Watch] (scan : HistoryScan Watch) (w : Watch) : HistoryScan Watch :=
  {scan with checked := set scan.checked w true}

theorem history_scan_observe [DecidableEq Watch] (scan : HistoryScan Watch)
    (valid : scan.Valid s) (clear : ¬s.Owes w scan.retired) : (scan.observe w).Valid s := by
  refine ⟨valid.1,valid.2.1,?_⟩
  intro q checked
  by_cases same : q = w
  · subst q; exact clear
  · exact valid.2.2 q (by simpa [HistoryScan.observe,set,same] using checked)

theorem shared_hazard_transport [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch} {scan : HazardScan Reader} (valid : scan.Valid a.toMemory)
    (step : Shared.Step a b) : scan.Valid b.toMemory := by
  cases step with
  | memory m step unchanged root => exact scan_transport scan valid step
  | publish => exact scan_transport scan valid (.publish a.toMemory (a.root+1) (by omega))
  | activate => exact valid
  | advance => exact valid
  | close => exact valid
  | cancel => exact valid
  | reclaim v older readers history =>
      exact scan_transport scan valid (.reclaim a.toMemory v older readers)

inductive Shared.Run [DecidableEq Reader] [DecidableEq Watch] :
    Shared Reader Watch → Shared Reader Watch → Prop
  | refl (s) : Run s s
  | next (step : Step a b) (rest : Run b c) : Run a c

theorem shared_scans_transport [DecidableEq Reader] [DecidableEq Watch]
    {a b : Shared Reader Watch} {hs : HazardScan Reader} {ws : HistoryScan Watch}
    (hvalid : hs.Valid a.toMemory) (wvalid : ws.Valid a)
    (run : Shared.Run a b) : hs.Valid b.toMemory ∧ ws.Valid b := by
  induction run with
  | refl => exact ⟨hvalid,wvalid⟩
  | next step rest ih =>
      exact ih (shared_hazard_transport hvalid step) (history_scan_transport ws wvalid step)

end Locus
