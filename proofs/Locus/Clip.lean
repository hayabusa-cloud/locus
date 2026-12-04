import Locus.Traversal

namespace Locus

def BoxCover.Contains (b : BoxCover d) (p : Fin d → Int) : Prop :=
  ∀ i, (b i).contains (p i)

def BoxCover.Ordered (b : BoxCover d) : Prop := ∀ i, (b i).lo ≤ (b i).hi

def BoxCover.meet (b q : BoxCover d) : BoxCover d :=
  fun i => ⟨max (b i).lo (q i).lo, min (b i).hi (q i).hi⟩

open Classical in
noncomputable def BoxCover.clip (b q : BoxCover d) : Option (BoxCover d) :=
  if (b.meet q).Ordered then some (b.meet q) else none

private theorem meet_contains {b q : BoxCover d} :
    (b.meet q).Contains p ↔ b.Contains p ∧ q.Contains p := by
  constructor
  · intro h
    constructor <;> intro i <;> have hi := h i <;>
      simp only [BoxCover.meet,Interval.contains] at * <;> omega
  · rintro ⟨hb,hq⟩ i
    have := hb i
    have := hq i
    simp only [BoxCover.meet,Interval.contains] at *
    omega

private theorem ordered_of_contains {b : BoxCover d} (h : b.Contains p) : b.Ordered :=
  fun i => Int.le_trans (h i).1 (h i).2

private theorem lower_corner {b : BoxCover d} (h : b.Ordered) :
    b.Contains (fun i => (b i).lo) := fun i => ⟨Int.le_refl _,h i⟩

private theorem upper_corner {b : BoxCover d} (h : b.Ordered) :
    b.Contains (fun i => (b i).hi) := fun i => ⟨h i,Int.le_refl _⟩

private theorem interval_equal {a b : Interval} (lo : a.lo = b.lo) (hi : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all

private theorem boxes_equal {a b : BoxCover d} (ha : a.Ordered) (hb : b.Ordered)
    (same : ∀ p, a.Contains p ↔ b.Contains p) : a = b := by
  funext i
  have al := ((same _).mp (lower_corner ha) i).1
  have bl := ((same _).mpr (lower_corner hb) i).1
  have ah := ((same _).mp (upper_corner ha) i).2
  have bh := ((same _).mpr (upper_corner hb) i).2
  exact interval_equal (Int.le_antisymm bl al) (Int.le_antisymm ah bh)

private theorem clip_contains (b q : BoxCover d) (p : Fin d → Int) :
    (∃ c, b.clip q = some c ∧ c.Contains p) ↔ b.Contains p ∧ q.Contains p := by
  classical
  by_cases h : (b.meet q).Ordered
  · simp [BoxCover.clip,h,meet_contains]
  · have absent : ¬ (b.Contains p ∧ q.Contains p) :=
      fun pair => h (ordered_of_contains (meet_contains.mpr pair))
    simp [BoxCover.clip,h,absent]

-- Normalizing all empty intersections matters. Each nonempty integer box is
-- determined by its two integral corners, including a degenerate contact.
theorem box_clip_exact (b old new : BoxCover d) :
    b.clip old = b.clip new ↔ ∀ p, b.Contains p → (old.Contains p ↔ new.Contains p) := by
  classical
  constructor
  · intro eq p inBox
    have same : (b.Contains p ∧ old.Contains p) ↔ b.Contains p ∧ new.Contains p := by
      rw [←clip_contains b old p,←clip_contains b new p,eq]
    exact ⟨fun h => (same.mp ⟨inBox,h⟩).2, fun h => (same.mpr ⟨inBox,h⟩).2⟩
  · intro same
    have equiv : ∀ p, (b.meet old).Contains p ↔ (b.meet new).Contains p := by
      intro p
      rw [meet_contains,meet_contains]
      exact ⟨fun h => ⟨h.1,(same p h.1).mp h.2⟩,fun h => ⟨h.1,(same p h.1).mpr h.2⟩⟩
    by_cases left : (b.meet old).Ordered
    · have right := ordered_of_contains ((equiv _).mp (lower_corner left))
      simp [BoxCover.clip,right,boxes_equal left right equiv]
    · have right : ¬ (b.meet new).Ordered := fun h =>
        left (ordered_of_contains ((equiv _).mpr (lower_corner h)))
      simp [BoxCover.clip,left,right]

theorem box_clip_witness {b old new : BoxCover d} (different : b.clip old ≠ b.clip new) :
    ∃ p, b.Contains p ∧ ((old.Contains p ∧ ¬new.Contains p) ∨
      (new.Contains p ∧ ¬old.Contains p)) := by
  classical
  apply Classical.byContradiction
  intro absent
  apply different
  apply (box_clip_exact ..).mpr
  intro p confined
  constructor
  · intro h; apply Classical.byContradiction; intro outside
    exact absent ⟨p,confined,Or.inl ⟨h,outside⟩⟩
  · intro h; apply Classical.byContradiction; intro outside
    exact absent ⟨p,confined,Or.inr ⟨h,outside⟩⟩

def BoxCover.Hits (box : BoxCover d) (entity : (Fin d → Int) → Prop) : Prop :=
  ∃ p, entity p ∧ box.Contains p

theorem box_overlap_hits {q b : BoxCover d} (hq : q.Ordered) (hb : b.Ordered) :
    q.overlaps b ↔ q.Hits b.Contains := by
  constructor
  · intro contact
    have ordered : (q.meet b).Ordered := by
      intro i
      have h := contact i
      have := hq i
      have := hb i
      simp only [BoxCover.meet,Interval.overlaps] at *
      omega
    obtain ⟨inQ,inB⟩ := meet_contains.mp (lower_corner ordered)
    exact ⟨_,inB,inQ⟩
  · rintro ⟨p,inB,inQ⟩ i
    exact cover_complete (inQ i) (inB i)

def BoxCover.clamp (b : BoxCover d) (c : Fin d → Int) (i : Fin d) : Int :=
  min (max (c i) (b i).lo) (b i).hi

private theorem clamp_nearest_axis {lo hi c p : Int} (lower : lo ≤ p) (upper : p ≤ hi) :
    (c - min (max c lo) hi).natAbs ≤ (c-p).natAbs := by
  have pos := Int.le_natAbs (a := c-p)
  have neg := Int.le_natAbs (a := -(c-p))
  simp only [Int.natAbs_neg] at neg
  rcases Int.le_total 0 (c - min (max c lo) hi) with h | h
  · have := Int.natAbs_of_nonneg h; omega
  · have := Int.ofNat_natAbs_of_nonpos h; omega

def squaredDistance (axes : List (Fin d)) (c p : Fin d → Int) : Nat :=
  (axes.map (fun i => square (c i - p i).natAbs)).sum

private theorem clamp_nearest {b : BoxCover d} (c : Fin d → Int) (inBox : b.Contains p)
    (axes : List (Fin d)) : squaredDistance axes c (b.clamp c) ≤ squaredDistance axes c p := by
  induction axes with
  | nil => exact Nat.le_refl _
  | cons i tail ih =>
      exact Nat.add_le_add (square_mono (clamp_nearest_axis (inBox i).1 (inBox i).2)) ih

-- The Go ball/box predicate has an integral witness even for tangency.
theorem ball_box_hits {b : BoxCover d} (ordered : b.Ordered) (c : Fin d → Int) (r : Nat) :
    squaredDistance (List.finRange d) c (b.clamp c) ≤ square r ↔
      b.Hits (fun p => squaredDistance (List.finRange d) c p ≤ square r) := by
  constructor
  · intro hit
    exact ⟨b.clamp c,hit,fun i => clamp_within (ordered i)⟩
  · rintro ⟨p,hit,inBox⟩
    exact Nat.le_trans (clamp_nearest c inBox _) hit

def BoxCover.Admitted (b : BoxCover d) : Prop :=
  ∀ i, -(limit : Int) ≤ (b i).lo ∧ (b i).hi ≤ limit

theorem box_clip_legal_witness {b old new : BoxCover d} (oldOK : old.Admitted) (newOK : new.Admitted)
    (different : b.clip old ≠ b.clip new) :
    ∃ p : Fin d → Int, (∀ i, -(limit : Int) ≤ p i ∧ p i ≤ (limit : Int)) ∧ b.Contains p ∧
      ((old.Contains p ∧ ¬new.Contains p) ∨ (new.Contains p ∧ ¬old.Contains p)) := by
  obtain ⟨p,inside,distinguishes⟩ := box_clip_witness different
  refine ⟨p,?_,inside,distinguishes⟩
  intro i
  rcases distinguishes with ⟨oldHit,_⟩ | ⟨newHit,_⟩
  · exact ⟨Int.le_trans (oldOK i).1 (oldHit i).1,Int.le_trans (oldHit i).2 (oldOK i).2⟩
  · exact ⟨Int.le_trans (newOK i).1 (newHit i).1,Int.le_trans (newHit i).2 (newOK i).2⟩

theorem box_clip_hits {b old new : BoxCover d} (same : b.clip old = b.clip new)
    (confined : ∀ p, entity p → b.Contains p) : old.Hits entity ↔ new.Hits entity := by
  have eq := (box_clip_exact ..).mp same
  constructor <;> rintro ⟨p,h,hq⟩
  · exact ⟨p,h,(eq p (confined p h)).mp hq⟩
  · exact ⟨p,h,(eq p (confined p h)).mpr hq⟩

theorem tree_encloses (bounds : Entity → BoxCover d) (node : Tree Entity)
    (cover : node.cover bounds = some b) (leaf : e ∈ node.leaves)
    (inside : (bounds e).Contains p) : b.Contains p := by
  let point : BoxCover d := fun i => ⟨p i,p i⟩
  have hit : (bounds e).overlaps point := fun i => inside i
  obtain ⟨summary,found,h⟩ := tree_cover_complete bounds node leaf hit
  have eq : b = summary := Option.some.inj (cover.symm.trans found)
  exact eq ▸ h

theorem clipped_walk_skip (bounds : Entity → BoxCover d) (changed : Entity → Bool)
    (b old new : BoxCover d) (node : Tree Entity) (rest : List (Tree Entity))
    (points : Entity → (Fin d → Int) → Prop) (same : b.clip old = b.clip new)
    (cover : node.cover bounds = some b) (confined : ∀ e p, points e p → (bounds e).Contains p)
    (change : ∀ e, changed e = true → ¬ (old.Hits (points e) ↔ new.Hits (points e))) :
    Walk bounds changed (old.hull new) (node::rest) [] rest := by
  classical
  have covered : ∀ e, changed e = true → (bounds e).overlaps (old.hull new) := by
    intro e different
    by_cases was : old.Hits (points e)
    · obtain ⟨p,atPoint,w⟩ := was
      exact fun i => cover_complete (confined e p atPoint i) (hull_contains_left (w i))
    · by_cases now : new.Hits (points e)
      · obtain ⟨p,atPoint,w⟩ := now
        exact fun i => cover_complete (confined e p atPoint i) (hull_contains_right (w i))
      · exact False.elim (change e different (by simp [was,now]))
  apply Walk.skip
  rw [query_exact bounds changed _ covered]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e h
  obtain ⟨leaf,hit⟩ := List.mem_filter.mp h
  exact change e hit (box_clip_hits same (fun p h => tree_encloses bounds node cover leaf (confined e p h)))

theorem clipped_walk_descend (bounds : Entity → BoxCover d) (changed : Entity → Bool)
    (b old new : BoxCover d) (left right : Tree Entity) (rest : List (Tree Entity))
    (cover : (Tree.branch left right).cover bounds = some b) (different : b.clip old ≠ b.clip new) :
    Walk bounds changed (old.hull new) (.branch left right::rest) [] (left::right::rest) := by
  obtain ⟨p,inside,h⟩ := box_clip_witness different
  apply Walk.descend
  refine ⟨b,cover,?_⟩
  rcases h with ⟨was,_⟩ | ⟨now,_⟩
  · exact fun i => cover_complete (inside i) (hull_contains_left (was i))
  · exact fun i => cover_complete (inside i) (hull_contains_right (now i))

end Locus
