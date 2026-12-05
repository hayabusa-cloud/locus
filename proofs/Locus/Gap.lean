import Locus.Frames
import Locus.Source

namespace Locus.Gap

-- Zero represents a free address, a reservation or a tag for another reader.
def age (tag : Mark) (wanted : Bool) : Nat :=
  match tag with
  | .committed v => if wanted then v else 0
  | _ => 0

private theorem age_eq (positive : 0 < v) (tag : Mark) (wanted : Bool) :
    age tag wanted = v ↔ tag = .committed v ∧ wanted = true := by
  cases tag <;> cases wanted <;> simp [age] <;> omega

-- Each address may be sampled after a different execution prefix. The
-- recipient condition applies only when the sampled tag names this version.
section
variable {Owner Reader Watch Value Op Row : Type}
variable [DecidableEq Owner] [DecidableEq Reader] [DecidableEq Watch]
local notation "S" => Source Frames.Address Owner Reader Watch Value Op Row

theorem observed {p : Program Frames.Address Owner Watch Value Op Row} {x : S}
    {events : Frames.Address → List (CallEvent Owner Reader Watch Op Row)}
    (sample : Frames.Address → S) (wanted : Frames.Address → Bool)
    (runs : ∀ i, Source.Run p slots bound x (events i) (sample i))
    (safe : x.core.machine.Safe p.apply) (positive : 0 < v) (past : v < x.core.machine.store.root)
    (held : owed = true → ∀ i, (sample i).core.machine.shared.Owes w v)
    (recipient : ∀ i, ((sample i).core.machine.store.cells i).mark = .committed v → wanted i = owed) :
    v ∈ List.ofFn (fun i => age ((sample i).core.machine.store.cells i).mark (wanted i)) ↔
      owed = true := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, found⟩
    obtain ⟨tag, yes⟩ := (age_eq positive _ _).mp found
    exact (recipient i tag).symm.trans yes
  · intro yes
    let i := x.core.machine.store.location v
    have tag := (Source.read_older_mark (runs i) safe past (held yes i) i).mpr rfl
    exact ⟨i, (age_eq positive _ _).mpr ⟨tag, (recipient i tag).trans yes⟩⟩

-- A historical version can name only one address. After an initial tag match,
-- the crossing bit and a second tag sample decide whether its payload is owed.
theorem single_address {p : Program Frames.Address Owner Watch Value Op Row} {x y z : S}
    (probe : Source.Run p slots bound x events y) (check : Source.Run p slots bound y more z)
    (safe : x.core.machine.Safe p.apply) (positive : 0 < v) (past : v < x.core.machine.store.root)
    (found : (y.core.machine.store.cells i).mark = .committed v)
    (held : owed = true → z.core.machine.shared.Owes w v)
    (recipient : (z.core.machine.store.cells i).mark = .committed v → wanted = owed) :
    i = x.core.machine.store.location v ∧
      (age (z.core.machine.store.cells i).mark wanted = v ↔ owed = true) := by
  have after := (executable_trace_refines safe probe.project).1
  have place := (after.physical.committed i v found).2.symm.trans
    (executable_past probe.project (Nat.le_of_lt past)).2.1
  refine ⟨place, ?_⟩
  rw [age_eq positive]
  constructor
  · rintro ⟨tag, yes⟩
    exact (recipient tag).symm.trans yes
  · intro due
    have tag := (Source.read_older_mark (probe.append check) safe past (held due) i).mpr place
    exact ⟨tag, (recipient tag).trans due⟩

-- A saved address can be dereferenced later in the call while this watch
-- still owes v, even after it has released other versions from the same scan.
theorem cached_payload {p : Program Frames.Address Owner Watch Value Op Row} {x y z : S}
    (scan : Source.Run p slots bound x events y) (later : Source.Run p slots bound y more z)
    (safe : x.core.machine.Safe p.apply) (positive : 0 < v) (past : v < x.core.machine.store.root)
    (found : age (y.core.machine.store.cells i).mark wanted = v) (owed : z.core.machine.shared.Owes w v) :
    (z.core.machine.store.cells i).payload = some (v, x.core.machine.store.value v) ∧
      (z.core.machine.store.cells i).owner = none := by
  have atScan := (executable_trace_refines safe scan.project).1
  have atUse := (executable_trace_refines atScan later.project).1
  have tag := (age_eq positive _ _).mp found
  have place := (atScan.physical.committed i v tag.1).2
  obtain ⟨_, _, val⟩ := executable_past scan.project (Nat.le_of_lt past)
  have old := atScan.physical.past v (atScan.physical.committed i v tag.1).1
  obtain ⟨_, addr, value⟩ := executable_past later.project old
  have payload := authorized_payload atUse (.inr ⟨w, owed⟩)
  simpa only [addr, place, value, val] using payload
end

-- Read stops before the sampled head, whose tag may still be a reservation.
def stop (first limit : Nat) (tags : List Nat) : Nat :=
  tags.foldl (fun best tag => if first ≤ tag then min best tag else best) limit

theorem le_stop {first last limit : Nat} {tags : List Nat} : last ≤ stop first limit tags ↔
    last ≤ limit ∧ ∀ v ∈ tags, first ≤ v → last ≤ v := by
  induction tags generalizing limit with
  | nil => simp [stop]
  | cons t ts ih =>
    change last ≤ stop first (if first ≤ t then min limit t else limit) ts ↔ _
    rw [ih]
    by_cases within : first ≤ t <;> simp [within, Nat.le_min] <;> grind

theorem clamp (first limit cap : Nat) (tags : List Nat) :
    min (stop first limit tags) cap = stop first (min limit cap) tags := by
  apply Nat.le_antisymm
  · apply le_stop.mpr
    have bounds := le_stop.mp (Nat.le_refl (stop first limit tags))
    constructor
    · omega
    · intro v mem ge
      have := bounds.2 v mem ge
      omega
  · have bounds := le_stop.mp (Nat.le_refl (stop first (min limit cap) tags))
    exact Nat.le_min.mpr ⟨le_stop.mpr ⟨by omega, bounds.2⟩, by omega⟩

-- The scan gives the greatest endpoint before which the watch owes no frame.
-- Its limit can include the remaining budget and the individual closing cut.
theorem maximal {first last limit : Nat} {tags : List Nat} {owed : Nat → Prop}
    (observed : ∀ v, first ≤ v → v < limit → (v ∈ tags ↔ owed v))
    (within : last ≤ limit) :
    last ≤ stop first limit tags ↔ ∀ v, first ≤ v → v < last → ¬ owed v := by
  rw [le_stop]
  constructor
  · rintro ⟨_, bounds⟩ v ge lt needed
    have member := (observed v ge (by omega)).mpr needed
    exact (Nat.not_le_of_lt lt) (bounds v member ge)
  · intro quiet
    refine ⟨within, ?_⟩
    intro v member ge
    by_cases lt : v < last
    · exact (quiet v ge lt ((observed v ge (by omega)).mp member)).elim
    · omega

theorem boundary {first cap : Nat} {tags : List Nat} {owed : Nat → Prop}
    (within : first ≤ cap) (seen : ∀ v, first ≤ v → v < cap → (v ∈ tags ↔ owed v)) :
    let next := stop first cap tags
    first ≤ next ∧ next ≤ cap ∧ (∀ v, first ≤ v → v < next → ¬ owed v) ∧
      (next < cap → owed next) := by
  let next := stop first cap tags
  have lower : first ≤ next := le_stop.mpr ⟨within, fun _ _ ge => ge⟩
  have upper : next ≤ cap := (le_stop.mp (Nat.le_refl next)).1
  have clear := (maximal seen upper).mp (Nat.le_refl next)
  refine ⟨lower, upper, clear, ?_⟩
  intro below
  by_cases due : owed next
  · exact due
  · have longer : next + 1 ≤ next := (maximal seen (by omega : next + 1 ≤ cap)).mpr (by
      intro v ge lt
      by_cases eq : v = next
      · simpa [eq] using due
      · exact clear v ge (by omega))
    omega

-- Expanding the jump into the original per-version decoder charges one empty
-- visit at each successive version, preserving every intermediate Through.
theorem visits (work : Nat → List (Option R))
    (quiet : ∀ v, first ≤ v → v < first + count → work v = [none]) :
    (List.range' first count).flatMap (fun v => (work v).map (v, ·)) =
      (List.range' first count).map (fun v => (v, none)) := by
  induction count generalizing first with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ]
    simp only [List.flatMap_cons, List.map_cons]
    rw [quiet first (by omega) (by omega)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
      true_and]
    exact ih fun v ge lt => quiet v (by omega) (by omega)

-- Go returns one past a quiet sampled head. Otherwise the older-frame scan
-- stops before the head. A zero closing word leaves either endpoint open.
def afterMiss (first head budget cut : Nat) (tags : List Nat) : Nat :=
  let bound := if first = head then head + 1 else stop first head tags
  let next := min bound (first + budget)
  if cut = 0 then next else min next cut

-- The cursor and ceiling are unsigned. Go charges their difference against
-- a signed 64-bit visit budget after clamping it to the remaining visits.
theorem word_budget (first next budget : UInt64) (version : first.toNat < 2^47)
    (funds : budget.toNat < 2^63) (forward : first ≤ next)
    (fits : next.toNat ≤ first.toNat + budget.toNat) :
    (first + budget).toNat = first.toNat + budget.toNat ∧
      (next - first).toInt64.toInt = ((next.toNat - first.toNat : Nat) : Int) ∧
      (budget.toInt64 - (next - first).toInt64).toInt =
        ((budget.toNat - (next.toNat - first.toNat) : Nat) : Int) := by
  have signed (x : UInt64) (small : x.toNat < 2^63) : x.toInt64.toInt = (x.toNat : Int) := by
    apply BitVec.toInt_eq_toNat_of_lt (x := x.toBitVec)
    change 2 * x.toNat < 2^64
    omega
  have paid := UInt64.toNat_sub_of_le next first forward
  have affordable : next - first ≤ budget := by change (next - first).toNat ≤ budget.toNat; omega
  have left := UInt64.toNat_sub_of_le budget (next - first) affordable
  refine ⟨by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)], ?_, ?_⟩
  · rw [signed _ (by omega), paid]
  · rw [← UInt64.toInt64_sub, signed _ (by omega), left, paid]

private theorem empty_interval {first head budget cut : Nat} {tags : List Nat} {owed : Nat → Bool}
    (past : first ≤ head) (funds : 0 < budget) (openAt : cut = 0 ∨ first < cut)
    (miss : owed first = false)
    (seen : ∀ v, first ≤ v → v < head → (cut = 0 ∨ v < cut) → (v ∈ tags ↔ owed v = true)) :
    let next := afterMiss first head budget cut tags
    first < next ∧ next ≤ first + budget ∧ next ≤ head + 1 ∧ (cut = 0 ∨ next ≤ cut) ∧
      ∀ v, first ≤ v → v < next → owed v = false := by
  by_cases current : first = head
  · subst first
    have unit : afterMiss head head budget cut tags = head + 1 := by
      by_cases openWord : cut = 0 <;> simp [afterMiss, openWord] <;> omega
    rw [unit]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro v ge lt
    have eq : v = head := by omega
    simpa only [eq] using miss
  · let cap := if cut = 0 then min head (first + budget) else min (min head (first + budget)) cut
    have capBounds : first < cap ∧ cap ≤ head ∧ cap ≤ first + budget ∧ (cut = 0 ∨ cap ≤ cut) := by
      dsimp [cap]
      split <;> omega
    have eq : afterMiss first head budget cut tags = stop first cap tags := by
      by_cases openWord : cut = 0 <;> simp [afterMiss, current, cap, openWord, clamp]
    rw [eq]
    obtain ⟨ge, le, clear, edge⟩ := boundary (owed := fun v => owed v = true)
      (Nat.le_of_lt capBounds.1) (fun v lo hi => seen v lo (by omega) (by omega))
    have advance : first < stop first cap tags := by
      by_cases same : stop first cap tags = first
      · have due := edge (by omega)
        simp [same, miss] at due
      · omega
    refine ⟨advance, by omega, by omega, by omega, ?_⟩
    intro v lo hi
    simpa using clear v lo hi

-- With one visit, the next owed version cannot affect the distance of a miss.
theorem single_visit {first head cut : Nat} {tags : List Nat} {owed : Nat → Bool}
    (past : first ≤ head) (openAt : cut = 0 ∨ first < cut) (miss : owed first = false)
    (seen : ∀ v, first ≤ v → v < head → (cut = 0 ∨ v < cut) → (v ∈ tags ↔ owed v = true)) :
    afterMiss first head 1 cut tags = first + 1 := by
  obtain ⟨advance, fits, _⟩ := empty_interval (budget := 1) past (by decide) openAt miss seen
  omega

-- The reference loop decodes one quiet version at a time. On an owed frame,
-- resume supplies the remaining read, including its rows. Quiet visits leave
-- the remaining output space unchanged.
def read (head cut room : Nat) (owed : Nat → Bool) (resume : Nat → Nat → List R × ReadResult)
    (first budget : Nat) : List R × ReadResult :=
  if head < first then ([], .caughtUp (first - 1))
  else if first = cut then ([], .closed cut)
  else if room = 0 then ([], .more (first - 1))
  else match budget with
  | 0 => ([], .more (first - 1))
  | left + 1 =>
    if owed first then resume first (left + 1) else read head cut room owed resume (first + 1) left

-- Once inside the loop, spending the last visit or output slot still permits
-- the read to report the sampled head or release the watch at its cut.
theorem exhausted (resume : Nat → Nat → List R × ReadResult) (spent : budget = 0 ∨ room = 0) :
    read head cut room owed resume first budget =
      ([], if head < first then .caughtUp (first - 1) else if first = cut then .closed cut
           else .more (first - 1)) := by
  rcases spent with rfl | rfl <;> rw [read.eq_def] <;> grind

private theorem read_prefix (resume : Nat → Nat → List R × ReadResult) (space : 0 < room)
    (fits : count ≤ budget)
    (quiet : ∀ v, first ≤ v → v < first + count → v ≤ head ∧ v ≠ cut ∧ owed v = false) :
    read head cut room owed resume first budget =
      read head cut room owed resume (first + count) (budget - count) := by
  induction count generalizing first budget with
  | zero => simp
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ left =>
      obtain ⟨past, openAt, miss⟩ := quiet first (by omega) (by omega)
      rw [read]
      simp only [Nat.not_lt_of_ge past, openAt, Nat.ne_of_gt space, ite_false, miss, Bool.false_eq_true,
        Nat.succ_sub_succ_eq_sub]
      have sum : first + 1 + n = first + (n + 1) := by omega
      simpa only [sum] using
        ih (first := first + 1) (budget := left) (by omega) (fun v ge lt => quiet v (by omega) (by omega))

-- One Go advance and the per-version decoder leave the same budget for the
-- first owed frame and return the same rows, Through and closing control.
theorem replay {first head budget cut room : Nat} {tags : List Nat} {owed : Nat → Bool}
    (positive : 0 < first) (past : first ≤ head) (funds : 0 < budget) (space : 0 < room)
    (openAt : cut = 0 ∨ first < cut) (miss : owed first = false)
    (seen : ∀ v, first ≤ v → v < head → (cut = 0 ∨ v < cut) → (v ∈ tags ↔ owed v = true))
    (work : Nat → List (Option R))
    (absent : ∀ v, first ≤ v → v ≤ head → (cut = 0 ∨ v < cut) → owed v = false → work v = [none])
    (resume : Nat → Nat → List R × ReadResult) :
    let next := afterMiss first head budget cut tags
    let count := next - first
    first < next ∧ first + count = next ∧ count ≤ budget ∧
      (List.range' first count).flatMap (fun v => (work v).map (v, ·)) =
        (List.range' first count).map (fun v => (v, none)) ∧
      read head cut room owed resume first budget = read head cut room owed resume next (budget - count) := by
  dsimp only
  obtain ⟨advance, fits, covered, openTo, clear⟩ := empty_interval past funds openAt miss seen
  let count := afterMiss first head budget cut tags - first
  have endAt : first + count = afterMiss first head budget cut tags := by dsimp [count]; omega
  refine ⟨advance, endAt, by omega, visits work ?_, ?_⟩
  · intro v ge lt
    exact absent v ge (by omega) (by omega) (clear v ge (by omega))
  · have skip := read_prefix (head := head) (cut := cut) (first := first) (count := count) (budget := budget)
      resume space (by omega) (fun v ge lt => ⟨by omega, by omega, clear v ge (by omega)⟩)
    simpa only [endAt] using skip

end Locus.Gap
