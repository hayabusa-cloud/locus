import Locus.Profile
import Locus.Slice

namespace Locus
namespace Span

-- Append exactly the intervals whose right endpoint is the newest position.
def choices (start : Int) : Nat → List Span
  | 0 => [none]
  | n+1 => choices start n ++ ((List.range (n+1)).map fun (k : Nat) => some (start+(k : Int),start+n))

private theorem empty_choice (start : Int) (n : Nat) : none ∈ choices start n := by
  induction n with
  | zero => simp [choices]
  | succ n ih => exact List.mem_append_left _ ih

private theorem interval_choice (start lo hi : Int) (n : Nat) :
    some (lo,hi) ∈ choices start n ↔ start ≤ lo ∧ lo ≤ hi ∧ hi < start+n := by
  induction n with
  | zero => simp [choices]; omega
  | succ n ih =>
    simp only [choices,List.mem_append,ih,List.mem_map,List.mem_range,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro (old | ⟨k,hk,rfl,rfl⟩) <;> omega
    · intro h
      by_cases old : hi < start+n
      · exact Or.inl ⟨h.1,h.2.1,old⟩
      · exact Or.inr ⟨(lo-start).toNat,by omega,by omega,by omega⟩

theorem choices_unique (start : Int) (n : Nat) : (choices start n).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih,(List.nodup_range).map _ ?_,?_⟩
    · intro x y diff eq
      have first := congrArg Prod.fst (Option.some.inj eq)
      simp only at first
      exact diff (by omega)
    · intro x hx y hy eq
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
      rw [eq] at hx
      have h := (interval_choice ..).mp hx
      omega

theorem choices_count (start : Int) (n : Nat) :
    (choices start n).length = 1 + n*(n+1)/2 := by
  suffices h : 2 * (choices start n).length = 2 + n*(n+1) by omega
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    simp only [choices,List.length_append,List.length_map,List.length_range,Nat.mul_add]
    rw [ih]
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

private theorem other_axis (i : Fin d) (dims : 2 ≤ d) : ∃ j, j ≠ i := by
  by_cases z : i.val = 0
  · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp_all⟩
  · exact ⟨⟨0,by omega⟩,fun h => by have := congrArg Fin.val h; simp_all⟩

-- Every finite choice occurs for an admitted query, including the empty answer at the limits.
theorem choices_exact {n : Nat} (dims : 2 ≤ d) (b : BoxCover d) (ordered : b.Ordered) (legal : b.Admitted)
    (i : Fin d) (width : (b i).hi + 1 = (b i).lo + n) (s : Span) :
    s ∈ choices (b i).lo n ↔ ∃ q : ClosedShape d, q.Admissible ∧ lineSlice q.isBox q.bounds b i = s := by
  constructor
  · intro mem
    cases s with
    | none =>
      obtain ⟨j,other⟩ := other_axis i dims
      let v : Int := if (b j).lo = 0 then 1 else 0
      let a : BoxCover d := fun _ => ⟨v,v⟩
      have bounds : -(limit : Int) ≤ v ∧ v ≤ limit := by
        dsimp only [v]; split <;> decide
      refine ⟨.box a (fun _ => Int.le_refl _),fun _ => bounds,line_slice_misses other ?_⟩
      change ¬ (v ≤ (b j).lo ∧ (b j).lo ≤ v)
      dsimp only [v]; split <;> omega
    | some endpoints =>
      obtain ⟨lo,hi⟩ := endpoints
      obtain ⟨lower,valid,upper⟩ := (interval_choice ..).mp mem
      let a := b.onAxis i ⟨lo,hi⟩
      have fits : hi ≤ (b i).hi := by omega
      have ok : a.Ordered := by
        intro j; by_cases h : j = i
        · simpa [a,BoxCover.onAxis,h] using valid
        · simpa [a,BoxCover.onAxis,h] using ordered j
      refine ⟨.box a ok,?_,line_slice_interval b ordered i lower valid fits⟩
      intro j; by_cases h : j = i
      · subst j; simpa [a,BoxCover.onAxis] using
          And.intro (Int.le_trans (legal i).1 lower) (Int.le_trans fits (legal i).2)
      · simpa [a,BoxCover.onAxis,h] using legal j
  · rintro ⟨q,_,found⟩
    cases s with
    | none => exact empty_choice ..
    | some endpoints =>
      obtain ⟨lo,hi⟩ := endpoints
      have h := line_slice_bounds found
      exact (interval_choice ..).mpr ⟨h.1,h.2.1,by omega⟩

-- A signature that safely identifies silent changes must separate every realizable interval.
theorem signature_bound {d n : Nat} {i : Fin d} (dims : 2 ≤ d) (b : BoxCover d) (ordered : b.Ordered)
    (legal : b.Admitted) (axis : segmentAxis b = some i) (width : (b i).hi + 1 = (b i).lo + n)
    (code : ClosedShape d → Key) (values : List Key)
    (available : ∀ q : ClosedShape d, q.Admissible → code q ∈ values)
    (safe : ∀ q z : ClosedShape d, q.Admissible → z.Admissible → code q = code z →
      ∀ e : ClosedShape d, e.Admissible → boxEncloses b e.bounds = true → e.intersects q = e.intersects z) :
    1 + n*(n+1)/2 ≤ values.length := by
  classical
  let spans := choices (b i).lo n
  have realize (s : Span) (h : s ∈ spans) := (choices_exact dims b ordered legal i width s).mp h
  let q (s : Span) : ClosedShape d := if h : s ∈ spans then (realize s h).choose else .ball (fun _ => 0) 0
  have actual (s : Span) (h : s ∈ spans) :
      (q s).Admissible ∧ lineSlice (q s).isBox (q s).bounds b i = s := by
    simpa only [q,dite_eq_left h] using (realize s h).choose_spec
  have unique : (spans.map (fun s => code (q s))).Nodup := List.pairwise_map.mpr <|
    (choices_unique (b i).lo n).imp_of_mem (by
      intro a z ha hz diff equal
      apply diff
      rw [← (actual a ha).2,← (actual z hz).2,line_slice_equal ordered (segment_axis_sound axis).1]
      intro p pt
      have admitted : ClosedShape.LegalCenter p := fun j =>
        ⟨Int.le_trans (legal j).1 (pt j).1,Int.le_trans (pt j).2 (legal j).2⟩
      have fits : boxEncloses b (ClosedShape.ball p 0).bounds = true := by
        simp [ClosedShape.bounds,ClosedShape.enclosure_sides,ballExtent]
        exact pt
      rw [ClosedShape.lattice_region (by omega : 0 < d),ClosedShape.lattice_region (by omega : 0 < d),
        ← ClosedShape.point_hits,← ClosedShape.point_hits]
      exact Bool.eq_iff_iff.mp (safe _ _ (actual a ha).1 (actual z hz).1 equal _ ⟨admitted,Nat.zero_le _⟩ fits))
  have bound := unique.length_le_of_subset (l₂ := values) (by
    intro x hx
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp hx
    exact available _ (actual s h).1)
  simpa only [List.length_map,spans,choices_count] using bound

end Span

end Locus
