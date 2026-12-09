import Locus.Enclosure
import Init.Data.Nat.Sqrt.Lemmas

namespace Locus

-- A normalized interval is either empty or has two ordered, inclusive endpoints.
abbrev Span := Option (Int × Int)

private def clippedSpan (b : Interval) (lo hi : Int) : Span :=
  let left := max b.lo lo
  let right := min b.hi hi
  if left ≤ right then some (left,right) else none

def Span.Has (s : Span) (x : Int) : Prop := ∃ a, s = some a ∧ a.1 ≤ x ∧ x ≤ a.2

private theorem clipped_has (b : Interval) (lo hi x : Int) :
    (clippedSpan b lo hi).Has x ↔ b.contains x ∧ lo ≤ x ∧ x ≤ hi := by
  dsimp only [clippedSpan]
  split <;> simp_all [Span.Has,Interval.contains] <;> omega

def Along (b : BoxCover d) (i : Fin d) : Prop := ∀ j, j ≠ i → (b j).lo = (b j).hi

private def parallelTo (b : BoxCover d) (i : Fin d) : Bool :=
  (List.finRange d).all fun j => decide (j = i ∨ (b j).lo = (b j).hi)

private theorem parallel_exact (b : BoxCover d) (i : Fin d) : parallelTo b i = true ↔ Along b i := by
  simp only [parallelTo,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Along]
  constructor
  · intro h j different; exact (h j).resolve_left different
  · intro h j; by_cases eq : j = i
    · exact Or.inl eq
    · exact Or.inr (h j eq)

def segmentAxis (b : BoxCover d) : Option (Fin d) :=
  if 2 ≤ d then (List.finRange d).find? (parallelTo b) else none

theorem segment_axis_sound {b : BoxCover d} (found : segmentAxis b = some i) :
    Along b i ∧ ∃ j, (b j).lo = (b j).hi := by
  unfold segmentAxis at found
  split at found
  · rename_i dim
    have along := (parallel_exact b i).mp (List.find?_some found)
    refine ⟨along,?_⟩
    by_cases z : i.val = 0
    · exact ⟨⟨1,by omega⟩,along _ (fun eq => by have := congrArg Fin.val eq; simp_all)⟩
    · exact ⟨⟨0,by omega⟩,along _ (fun eq => by have := congrArg Fin.val eq; simp_all)⟩
  · contradiction

theorem segment_axis_complete (dims : 2 ≤ d) (b : BoxCover d) :
    (∃ i, segmentAxis b = some i) ↔ ∃ i, Along b i := by
  constructor
  · rintro ⟨i,found⟩; exact ⟨i,(segment_axis_sound found).1⟩
  · rintro ⟨i,along⟩
    cases found : segmentAxis b with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have absent : (List.finRange d).find? (parallelTo b) = none := by
        simpa [segmentAxis,dims] using found
      exact False.elim ((List.find?_eq_none.mp absent i (List.mem_finRange i)) ((parallel_exact b i).mpr along))

private def linePoint (b : BoxCover d) (i : Fin d) (x : Int) (j : Fin d) : Int :=
  if j = i then x else (b j).lo

private theorem line_point {b : BoxCover d} (along : Along b i) (inside : b.Contains p) :
    linePoint b i (p i) = p := by
  funext j
  by_cases h : j = i
  · simp [linePoint,h]
  · have bounds := inside j
    have fixed := along j h
    simp only [linePoint,ite_eq_right h]
    exact Int.le_antisymm bounds.1 (fixed ▸ bounds.2)

private theorem other_axes (i j : Fin d) : j ∈ (List.finRange d).erase i ↔ j ≠ i := by
  simp [(List.nodup_finRange d).mem_erase_iff]

private theorem line_square (b : BoxCover d) (i : Fin d) (c : Fin d → Int) (x : Int) :
    squaredDistance (List.finRange d) c (linePoint b i x) =
      square (c i-x).natAbs + squaredDistance ((List.finRange d).erase i) c (fun j => (b j).lo) := by
  let f := fun j => square (c j - linePoint b i x j).natAbs
  have perm := ((List.perm_cons_erase (List.mem_finRange i)).map f).sum_nat
  have tail : ((List.finRange d).erase i).map f =
      ((List.finRange d).erase i).map (fun j => square (c j - (b j).lo).natAbs) := by
    apply List.map_congr_left; intro j mem; simp [f,linePoint,(other_axes i j).mp mem]
  change ((List.finRange d).map f).sum = _
  rw [perm,List.map_cons,List.sum_cons,tail]
  simp [f,linePoint,squaredDistance]

theorem floorRoot_exact (r n : Nat) : r ≤ n.sqrt ↔ square r ≤ n := by
  constructor
  · intro h; exact Nat.le_trans (square_mono h) (Nat.sqrt_le n)
  · intro h; apply Classical.byContradiction; intro larger
    have sq := square_mono (show n.sqrt+1 ≤ r by omega)
    exact (Nat.not_lt_of_ge (Nat.le_trans sq h)) (Nat.lt_succ_sqrt n)

private theorem axis_radius (c x : Int) (r : Nat) :
    (c-x).natAbs ≤ r ↔ c-r ≤ x ∧ x ≤ c+r := by
  rcases Int.le_total 0 (c-x) with pos | neg
  · have a := Int.natAbs_of_nonneg pos; omega
  · have a := Int.ofNat_natAbs_of_nonpos neg; omega

def lineSlice (isBox : Bool) (q b : BoxCover d) (i : Fin d) : Span :=
  let rest := (List.finRange d).erase i
  if isBox then
    if rest.all (fun j => decide ((q j).lo ≤ (b j).lo ∧ (b j).lo ≤ (q j).hi)) then
      clippedSpan (b i) (q i).lo (q i).hi else none
  else
    let c := centerOf q
    let radius := square (extentRadius q)
    let off := squaredDistance rest c (fun j => (b j).lo)
    if off ≤ radius then
      let h : Int := (radius-off).sqrt
      clippedSpan (b i) (c i-h) (c i+h)
    else none

private theorem box_line (q b : BoxCover d) (i : Fin d) (x : Int) :
    q.Contains (linePoint b i x) ↔ (q i).contains x ∧ ∀ j, j ≠ i → (q j).contains (b j).lo := by
  constructor
  · intro h
    exact ⟨by simpa [linePoint] using h i,fun j n => by simpa [linePoint,n] using h j⟩
  · rintro ⟨axis,rest⟩ j
    by_cases same : j = i
    · simpa [linePoint,same] using axis
    · simpa [linePoint,same] using rest j same

theorem line_slice_exact (tag : Bool) (q b : BoxCover d) (i : Fin d) (x : Int) :
    (lineSlice tag q b i).Has x ↔ (b i).contains x ∧ regionContains tag q (linePoint b i x) := by
  cases tag with
  | true =>
    simp only [lineSlice,regionContains,↓reduceIte,box_line]
    have others : ((List.finRange d).erase i).all (fun j => decide ((q j).lo ≤ (b j).lo ∧ (b j).lo ≤ (q j).hi)) = true ↔
        ∀ j, j ≠ i → (q j).contains (b j).lo := by simp [other_axes,Interval.contains]
    split
    · rename_i yes
      rw [clipped_has]
      exact ⟨fun h => ⟨h.1,h.2,others.mp yes⟩,fun h => ⟨h.1,h.2.1⟩⟩
    · rename_i no
      constructor
      · rintro ⟨_,eq,_⟩; contradiction
      · intro h; exact False.elim (no (others.mpr h.2.2))
  | false =>
    simp only [lineSlice,regionContains,Bool.false_eq_true,ite_false,line_square]
    split
    · rename_i fits
      rw [clipped_has]
      apply and_congr_right; intro _
      rw [← axis_radius, floorRoot_exact]
      omega
    · rename_i outside
      simp [Span.Has]
      omega

theorem line_slice_point {b : BoxCover d} (along : Along b i) (inside : b.Contains p) (tag : Bool) (q : BoxCover d) :
    (lineSlice tag q b i).Has (p i) ↔ regionContains tag q p := by
  rw [line_slice_exact,line_point along inside]
  exact and_iff_right (inside i)

private def Span.Ordered (s : Span) := ∀ a, s = some a → a.1 ≤ a.2

private theorem slice_ordered (tag : Bool) (q b : BoxCover d) (i : Fin d) : (lineSlice tag q b i).Ordered := by
  intro a found
  dsimp only [lineSlice] at found
  split at found <;> split at found <;> try contradiction
  all_goals
    dsimp only [clippedSpan] at found
    split at found <;> cases found <;> assumption

private theorem span_ext {s t : Span} (hs : s.Ordered) (ht : t.Ordered)
    (agree : ∀ x, s.Has x ↔ t.Has x) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some q =>
      have h := (agree q.1).mpr ⟨q,rfl,Int.le_refl _,ht q rfl⟩
      simp [Span.Has] at h
  | some a =>
    obtain ⟨z,rfl,lo,_⟩ := (agree a.1).mp ⟨a,rfl,Int.le_refl _,hs a rfl⟩
    have hi := (agree a.2).mp ⟨a,rfl,hs a rfl,Int.le_refl _⟩
    have left := (agree z.1).mpr ⟨z,rfl,Int.le_refl _,ht z rfl⟩
    have right := (agree z.2).mpr ⟨z,rfl,ht z rfl,Int.le_refl _⟩
    simp only [Span.Has,Option.some.injEq,exists_eq_left'] at hi left right
    exact congrArg some (Prod.ext (Int.le_antisymm left.1 lo) (Int.le_antisymm hi.2 right.2))

theorem line_slice_equal {b : BoxCover d} (ordered : b.Ordered) (along : Along b i)
    (oldTag newTag : Bool) (old new : BoxCover d) :
    lineSlice oldTag old b i = lineSlice newTag new b i ↔
      ∀ p, b.Contains p → (regionContains oldTag old p ↔ regionContains newTag new p) := by
  constructor
  · intro same p pt
    rw [← line_slice_point along pt,← line_slice_point along pt,same]
  · intro same
    apply span_ext (slice_ordered oldTag old b i) (slice_ordered newTag new b i)
    intro x; rw [line_slice_exact,line_slice_exact]
    apply and_congr_right; intro atAxis
    apply same
    intro j; by_cases eq : j = i
    · simpa [linePoint,eq] using atAxis
    · simpa [linePoint,eq,Interval.contains] using ordered j

theorem line_slice_bounds {b q : BoxCover d} (found : lineSlice tag q b i = some (lo,hi)) :
    (b i).lo ≤ lo ∧ lo ≤ hi ∧ hi ≤ (b i).hi := by
  have order := slice_ordered tag q b i (lo,hi) found
  have left := (line_slice_exact tag q b i lo).mp ⟨_,found,Int.le_refl _,order⟩
  have right := (line_slice_exact tag q b i hi).mp ⟨_,found,order,Int.le_refl _⟩
  exact ⟨left.1.1,order,right.1.2⟩

-- Restrict the chosen coordinate and leave every other coordinate of the box intact.
def BoxCover.onAxis (b : BoxCover d) (i : Fin d) (a : Interval) : BoxCover d :=
  fun j => if j = i then a else b j

theorem line_slice_interval (b : BoxCover d) (ordered : b.Ordered) (i : Fin d)
    (lower : (b i).lo ≤ lo) (valid : lo ≤ hi) (upper : hi ≤ (b i).hi) :
    lineSlice true (b.onAxis i ⟨lo,hi⟩) b i = some (lo,hi) := by
  have fixed : ((List.finRange d).erase i).all
      (fun j => decide (((b.onAxis i ⟨lo,hi⟩) j).lo ≤ (b j).lo ∧ (b j).lo ≤ ((b.onAxis i ⟨lo,hi⟩) j).hi)) = true := by
    apply List.all_eq_true.mpr
    intro j mem
    simp [BoxCover.onAxis,(other_axes i j).mp mem,ordered j]
  simp only [lineSlice,ite_true,fixed]
  simp [clippedSpan,BoxCover.onAxis,Int.max_eq_right lower,Int.min_eq_right upper,valid]

theorem line_slice_misses {b q : BoxCover d} {i j : Fin d} (other : j ≠ i)
    (miss : ¬ (q j).contains (b j).lo) : lineSlice true q b i = none := by
  have absent : ¬ ((List.finRange d).erase i).all
      (fun k => decide ((q k).lo ≤ (b k).lo ∧ (b k).lo ≤ (q k).hi)) = true := by
    intro yes
    apply miss
    change (q j).lo ≤ (b j).lo ∧ (b j).lo ≤ (q j).hi
    exact of_decide_eq_true (List.all_eq_true.mp yes j ((other_axes i j).mpr other))
  simp only [lineSlice,ite_true,ite_eq_right absent]

-- Removing one unit of width turns a two-row strip or a four-row tube into a segment.
def rowAxis (b : BoxCover d) : Option (Fin d) :=
  segmentAxis fun j => ⟨min ((b j).lo + 1) (b j).hi, (b j).hi⟩

theorem row_axis_sound {b : BoxCover d} (found : rowAxis b = some i) :
    (∀ j, j ≠ i → (b j).hi ≤ (b j).lo + 1) ∧ ∃ j, (b j).hi ≤ (b j).lo + 1 := by
  obtain ⟨along,j,fixed⟩ := segment_axis_sound found
  have narrow (k : Fin d) (eq : min ((b k).lo + 1) (b k).hi = (b k).hi) :
      (b k).hi ≤ (b k).lo + 1 := by omega
  exact ⟨fun k ne => narrow k (along k ne),j,narrow j fixed⟩

private def allRows (test : BoxCover d → Bool) : List (Fin d) → BoxCover d → Bool
  | [], b => test b
  | j :: js, b =>
    allRows test js (b.onAxis j ⟨(b j).lo,(b j).lo⟩) &&
    allRows test js (b.onAxis j ⟨(b j).hi,(b j).hi⟩)

theorem face_contains {b : BoxCover d} (j : Fin d) (height : (b j).contains y) :
    (b.onAxis j ⟨y,y⟩).Contains p ↔ b.Contains p ∧ p j = y := by
  constructor
  · intro face
    have pair : y ≤ p j ∧ p j ≤ y := by simpa [BoxCover.onAxis,Interval.contains] using face j
    have eq := Int.le_antisymm pair.2 pair.1
    refine ⟨fun k => ?_,eq⟩
    by_cases same : k = j
    · simpa [same,eq] using height
    · simpa [BoxCover.onAxis,same] using face k
  · rintro ⟨inside,eq⟩ k
    by_cases same : k = j
    · simp [BoxCover.onAxis,same,eq,Interval.contains]
    · simpa [BoxCover.onAxis,same] using inside k

private theorem all_rows_exact (P : (Fin d → Int) → Prop) (test : BoxCover d → Bool)
    (line : ∀ b, b.Ordered → Along b i → (test b = true ↔ ∀ p, b.Contains p → P p))
    (js : List (Fin d)) (b : BoxCover d) (ordered : b.Ordered)
    (narrow : ∀ j ∈ js, (b j).hi ≤ (b j).lo + 1)
    (fixed : ∀ j, j ≠ i → j ∉ js → (b j).lo = (b j).hi) :
    allRows test js b = true ↔ ∀ p, b.Contains p → P p := by
  induction js generalizing b with
  | nil => exact line b ordered (fun j other => fixed j other (by simp))
  | cons j rest ih =>
    have face (y : Int) := ih (b.onAxis j ⟨y,y⟩)
      (by intro k; by_cases h : k = j <;> simp [BoxCover.onAxis,h,ordered k])
      (by intro k hk; by_cases h : k = j
          · simp [BoxCover.onAxis,h]; omega
          · simpa [BoxCover.onAxis,h] using narrow k (by simp [hk]))
      (by intro k other outside; by_cases h : k = j
          · simp [BoxCover.onAxis,h]
          · simpa [BoxCover.onAxis,h] using fixed k other (by simp [h,outside]))
    have lo : (b j).contains (b j).lo := ⟨Int.le_refl _,ordered j⟩
    have hi : (b j).contains (b j).hi := ⟨ordered j,Int.le_refl _⟩
    simp only [allRows,Bool.and_eq_true,face,face_contains j lo,face_contains j hi]
    constructor
    · intro ⟨left,right⟩ p inside
      have bounds := inside j
      have width := narrow j (by simp)
      change (b j).lo ≤ p j ∧ p j ≤ (b j).hi at bounds
      rcases (show p j = (b j).lo ∨ p j = (b j).hi by omega) with h | h
      · exact left p ⟨inside,h⟩
      · exact right p ⟨inside,h⟩
    · intro h; exact ⟨fun p hp => h p hp.1,fun p hp => h p hp.1⟩

def sameRows (oldBox newBox : Bool) (b old new : BoxCover d) : Bool :=
  (rowAxis b).any fun i => allRows
    (fun row => decide (lineSlice oldBox old row i = lineSlice newBox new row i)) ((List.finRange d).erase i) b

theorem same_rows_exact {b : BoxCover d} (ordered : b.Ordered) (axis : rowAxis b = some i)
    (oldBox newBox : Bool) (old new : BoxCover d) :
    sameRows oldBox newBox b old new = true ↔
      ∀ p, b.Contains p → (regionContains oldBox old p ↔ regionContains newBox new p) := by
  simp only [sameRows,axis,Option.any_some]
  apply all_rows_exact (i := i)
  · intro row order along; simpa using line_slice_equal order along oldBox newBox old new
  · exact ordered
  · exact fun j mem => (row_axis_sound axis).1 j ((other_axes i j).mp mem)
  · intro j other absent; exact False.elim (absent ((other_axes i j).mpr other))

end Locus
