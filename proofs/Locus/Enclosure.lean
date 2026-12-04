import Locus.Clip

namespace Locus

private def reach (a : Interval) (c : Int) : Int := max (c-a.lo) (a.hi-c)

private def farEnd (a : Interval) (c : Int) : Int :=
  if a.hi-c ≤ c-a.lo then a.lo else a.hi

private theorem reach_upper {a : Interval} (atPoint : a.contains p) (c : Int) :
    (c-p).natAbs ≤ (reach a c).toNat := by
  obtain ⟨lo,hi⟩ := atPoint
  have left := Int.le_max_left (c-a.lo) (a.hi-c)
  have right := Int.le_max_right (c-a.lo) (a.hi-c)
  unfold reach
  rcases Int.le_total 0 (c-p) with pos | neg
  · have h := Int.natAbs_of_nonneg pos
    omega
  · have h := Int.ofNat_natAbs_of_nonpos neg
    omega

private theorem far_attains (a : Interval) (ordered : a.lo ≤ a.hi) (c : Int) :
    a.contains (farEnd a c) ∧ (c-farEnd a c).natAbs = (reach a c).toNat := by
  by_cases left : a.hi-c ≤ c-a.lo
  · have pos : 0 ≤ c-a.lo := by omega
    have h := Int.natAbs_of_nonneg pos
    simp only [farEnd,ite_eq_left left,reach,Int.max_eq_left left,Interval.contains]
    exact ⟨⟨Int.le_refl _,ordered⟩,by omega⟩
  · have right : c-a.lo ≤ a.hi-c := by omega
    have neg : c-a.hi ≤ 0 := by omega
    have h := Int.ofNat_natAbs_of_nonpos neg
    simp only [farEnd,ite_eq_right left,reach,Int.max_eq_right right,Interval.contains]
    exact ⟨⟨ordered,Int.le_refl _⟩,by omega⟩

private def farSquared (axes : List (Fin d)) (b : BoxCover d) (c : Fin d → Int) : Nat :=
  (axes.map fun i => square (reach (b i) (c i)).toNat).sum

private theorem far_upper (axes : List (Fin d)) (inside : b.Contains p) (c : Fin d → Int) :
    squaredDistance axes c p ≤ farSquared axes b c := by
  induction axes with
  | nil => exact Nat.le_refl _
  | cons i tail ih => exact Nat.add_le_add (square_mono (reach_upper (inside i) (c i))) ih

def ballEncloses (c : Fin d → Int) (r : Nat) (b : BoxCover d) : Bool :=
  decide (farSquared (List.finRange d) b c ≤ square r)

theorem ball_encloses_exact (b : BoxCover d) (ordered : b.Ordered) (c : Fin d → Int) (r : Nat) :
    ballEncloses c r b = true ↔ ∀ p, b.Contains p → squaredDistance (List.finRange d) c p ≤ square r := by
  simp only [ballEncloses,decide_eq_true_eq]
  constructor
  · intro inside p given
    exact Nat.le_trans (far_upper _ given c) inside
  · intro allInside
    let corner := fun i => farEnd (b i) (c i)
    have atCorner := allInside corner (fun i => (far_attains (b i) (ordered i) (c i)).1)
    simpa only [corner,squaredDistance,farSquared,fun i => (far_attains (b i) (ordered i) (c i)).2] using atCorner

def boxEncloses (q b : BoxCover d) : Bool :=
  (List.finRange d).all fun i => decide ((q i).lo ≤ (b i).lo ∧ (b i).hi ≤ (q i).hi)

theorem box_encloses_exact (q b : BoxCover d) (ordered : b.Ordered) :
    boxEncloses q b = true ↔ ∀ p, b.Contains p → q.Contains p := by
  simp only [boxEncloses,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  constructor
  · intro sides p point i
    exact ⟨Int.le_trans (sides i).1 (point i).1,Int.le_trans (point i).2 (sides i).2⟩
  · intro points i
    have low := points (fun j => (b j).lo) (fun j => ⟨Int.le_refl _,ordered j⟩) i
    have high := points (fun j => (b j).hi) (fun j => ⟨ordered j,Int.le_refl _⟩) i
    exact ⟨low.1,high.2⟩

def ballExtent (c : Fin d → Int) (r : Nat) : BoxCover d :=
  fun i => ⟨c i-r,c i+r⟩

-- A ball has the same diameter on every axis, so its extent also encodes
-- the radius and center used directly by the Go shape.
def extentRadius : {d : Nat} → BoxCover d → Nat
  | 0, _ => 0
  | _+1, q => ((q 0).hi - (q 0).lo).toNat / 2

def encloses (isBox : Bool) (q b : BoxCover d) : Bool :=
  if isBox then boxEncloses q b else
    let r := extentRadius q
    ballEncloses (fun i => (q i).lo+r) r b

theorem extent_radius (positive : 0 < d) (c : Fin d → Int) (r : Nat) :
    extentRadius (ballExtent c r) = r := by
  cases d with
  | zero => omega
  | succ n => simp only [extentRadius,ballExtent]; omega

theorem extent_encloses_ball (positive : 0 < d) (c : Fin d → Int) (r : Nat) (b : BoxCover d) :
    encloses false (ballExtent c r) b = ballEncloses c r b := by
  simp [encloses,extent_radius positive,ballExtent]

-- A subtree extent can reach twice the coordinate limit on any axis.
theorem enclosure_axis_bound {lo hi c : Int} (ordered : lo ≤ hi)
    (low : -(2*(limit : Int)) ≤ lo) (high : hi ≤ 2*(limit : Int))
    (center : -(limit : Int) ≤ c ∧ c ≤ limit) :
    0 ≤ max (c-lo) (hi-c) ∧ max (c-lo) (hi-c) ≤ 3*(limit : Int) := by omega

theorem enclosure_int64 {x y z : Nat} (hx : x ≤ 3*limit) (hy : y ≤ 3*limit) (hz : z ≤ 3*limit) :
    (Int64.ofNat (square x + square y + square z)).toInt = (square x + square y + square z : Nat) := by
  apply Int64.toInt_ofNat_of_lt
  have a := square_mono hx
  have b := square_mono hy
  have c := square_mono hz
  simp [square,limit] at *
  omega

-- The signed gap is the distance to the clamped coordinate.
theorem nearest_axis_gap {a : Interval} (ordered : a.lo ≤ a.hi) (c : Int) :
    (max 0 (max (a.lo-c) (c-a.hi))).toNat = (c - min (max c a.lo) a.hi).natAbs := by
  by_cases left : c ≤ a.lo
  · have n := Int.ofNat_natAbs_of_nonpos (show c-min (max c a.lo) a.hi ≤ 0 by omega)
    omega
  · by_cases right : a.hi ≤ c
    · have n := Int.natAbs_of_nonneg (show 0 ≤ c-min (max c a.lo) a.hi by omega)
      omega
    · have x : c - min (max c a.lo) a.hi = 0 := by omega
      rw [x]
      simp only [Int.natAbs_zero]
      omega

def overlapsBox (a b : BoxCover d) : Bool :=
  (List.finRange d).all fun i => decide ((a i).lo ≤ (b i).hi ∧ (b i).lo ≤ (a i).hi)

theorem overlapsBox_exact (a b : BoxCover d) : overlapsBox a b = true ↔ a.overlaps b := by
  simp [overlapsBox,BoxCover.overlaps,Interval.overlaps]

def centerOf (q : BoxCover d) (i : Fin d) : Int := (q i).lo + extentRadius q

theorem extent_center (positive : 0 < d) (c : Fin d → Int) (r : Nat) :
    centerOf (ballExtent c r) = c := by
  funext i; simp [centerOf,extent_radius positive,ballExtent]

def regionContains (isBox : Bool) (q : BoxCover d) (p : Fin d → Int) : Prop :=
  if isBox then q.Contains p else squaredDistance (List.finRange d) (centerOf q) p ≤ square (extentRadius q)

def touches (isBox : Bool) (q b : BoxCover d) : Bool :=
  if isBox then overlapsBox q b else
    decide (squaredDistance (List.finRange d) (centerOf q) (b.clamp (centerOf q)) ≤ square (extentRadius q))

theorem touches_ball (positive : 0 < d) (c : Fin d → Int) (r : Nat) (b : BoxCover d) :
    touches false (ballExtent c r) b = decide (squaredDistance (List.finRange d) c (b.clamp c) ≤ square r) := by
  simp [touches,extent_radius positive,extent_center positive]

private theorem touches_exact (isBox : Bool) {q b : BoxCover d} (hq : q.Ordered) (hb : b.Ordered) :
    touches isBox q b = true ↔ ∃ p, b.Contains p ∧ regionContains isBox q p := by
  cases isBox with
  | true => simpa [touches,regionContains,BoxCover.Hits,overlapsBox_exact] using box_overlap_hits (q := q) hq hb
  | false =>
    simpa [touches,regionContains,BoxCover.Hits,and_comm] using ball_box_hits hb (centerOf q) (extentRadius q)

private theorem encloses_exact (isBox : Bool) {q b : BoxCover d} (hb : b.Ordered) :
    encloses isBox q b = true ↔ ∀ p, b.Contains p → regionContains isBox q p := by
  cases isBox with
  | true => exact box_encloses_exact q b hb
  | false => exact ball_encloses_exact b hb (centerOf q) (extentRadius q)

inductive Coverage where
  | outside | inside | mixed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def coverage (isBox : Bool) (q b : BoxCover d) : Coverage :=
  if !touches isBox q b then .outside else if encloses isBox q b then .inside else .mixed

theorem coverage_exact (isBox : Bool) {q b : BoxCover d} (hq : q.Ordered) (hb : b.Ordered) :
    let present := fun p => regionContains isBox q p
    (coverage isBox q b = .outside ↔ ∀ p, b.Contains p → ¬ present p) ∧
    (coverage isBox q b = .inside ↔ ∀ p, b.Contains p → present p) ∧
    (coverage isBox q b = .mixed ↔ (∃ p, b.Contains p ∧ present p) ∧ (∃ p, b.Contains p ∧ ¬ present p)) := by
  classical
  have near := touches_exact isBox hq hb
  have far := encloses_exact (q := q) isBox hb
  have corner : b.Contains (fun i => (b i).lo) := fun i => ⟨Int.le_refl _, hb i⟩
  cases h : touches isBox q b <;> cases f : encloses isBox q b <;>
    simp [coverage,h,f] at * <;> grind

-- p/k represents a point with a common positive denominator on every axis.
def scalePoint (k : Nat) (p : Fin d → Int) : Fin d → Int := fun i => k * p i

def scaleBox (k : Nat) (b : BoxCover d) : BoxCover d :=
  fun i => ⟨k * (b i).lo, k * (b i).hi⟩

private theorem scale_ordered (hb : b.Ordered) (k : Nat) : (scaleBox k b).Ordered :=
  fun i => Int.mul_le_mul_of_nonneg_left (hb i) (Int.natCast_nonneg k)

private theorem scaled_min (k : Nat) (a b : Int) : min (↑k*a) (↑k*b) = ↑k * min a b := by
  rcases Int.le_total a b with h | h <;> have hk := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)
  · rw [Int.min_eq_left hk,Int.min_eq_left h]
  · rw [Int.min_eq_right hk,Int.min_eq_right h]

private theorem scaled_max (k : Nat) (a b : Int) : max (↑k*a) (↑k*b) = ↑k * max a b := by
  rcases Int.le_total a b with h | h <;> have hk := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)
  · rw [Int.max_eq_right hk,Int.max_eq_right h]
  · rw [Int.max_eq_left hk,Int.max_eq_left h]

-- Positive scaling preserves the empty clip as well as both endpoints of a nonempty clip.
theorem scaled_clip (b q : BoxCover d) {k : Nat} (positive : 0 < k) :
    (scaleBox k b).clip (scaleBox k q) = (b.clip q).map (scaleBox k) := by
  have meet : (scaleBox k b).meet (scaleBox k q) = scaleBox k (b.meet q) := by
    funext i; simp only [BoxCover.meet,scaleBox,scaled_min,scaled_max]
  have ordered : (scaleBox k (b.meet q)).Ordered ↔ (b.meet q).Ordered :=
    ⟨fun h i => (Int.le_of_mul_le_mul_left (h i) (by omega : (0 : Int) < k)), fun h => scale_ordered h k⟩
  by_cases h : (b.meet q).Ordered <;> simp [BoxCover.clip,meet,ordered,h]

theorem square_mul (k n : Nat) : square (k*n) = square k * square n := by
  unfold square; ac_rfl

private theorem scale_sum (axes : List (Fin d)) (f : Fin d → Nat) (k : Nat) :
    (axes.map fun i => square (k * f i)).sum = square k * (axes.map fun i => square (f i)).sum := by
  induction axes with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    rw [square_mul]

theorem squared_distance_factor (axes : List (Fin d)) (a p c e : Fin d → Int) (k : Nat)
    (h : ∀ i, a i-p i = (k : Int)*(c i-e i)) :
    squaredDistance axes a p = square k * squaredDistance axes c e := by
  simp only [squaredDistance,h,Int.natAbs_mul,Int.natAbs_natCast,scale_sum]

theorem scaled_distance (axes : List (Fin d)) (k : Nat) (c p : Fin d → Int) :
    squaredDistance axes (scalePoint k c) (scalePoint k p) = square k * squaredDistance axes c p :=
  squared_distance_factor axes _ _ c p k (fun i => (Int.mul_sub (k : Int) (c i) (p i)).symm)

private theorem scaled_clamp (b : BoxCover d) (k : Nat) (c : Fin d → Int) :
    (scaleBox k b).clamp (scalePoint k c) = scalePoint k (b.clamp c) := by
  funext i; simp only [BoxCover.clamp,scalePoint,scaleBox,scaled_max,scaled_min]

private theorem scaled_far (axes : List (Fin d)) (b : BoxCover d) (hb : b.Ordered) (k : Nat) (c : Fin d → Int) :
    farSquared axes (scaleBox k b) (scalePoint k c) = square k * farSquared axes b c := by
  have axis (i : Fin d) : (reach ((scaleBox k b) i) (scalePoint k c i)).toNat = k*(reach (b i) (c i)).toNat := by
    have ord := hb i
    have pos : 0 ≤ reach (b i) (c i) := by unfold reach; omega
    simp only [reach,scaleBox,scalePoint,← Int.mul_sub,scaled_max]
    exact Int.toNat_mul (Int.natCast_nonneg k) pos
  simp only [farSquared,axis,scale_sum]

def regionAt (isBox : Bool) (q : BoxCover d) (k : Nat) (p : Fin d → Int) : Prop :=
  if isBox then (scaleBox k q).Contains p else
    squaredDistance (List.finRange d) (scalePoint k (centerOf q)) p ≤ square (k * extentRadius q)

theorem region_at_ball (positive : 0 < d) (c : Fin d → Int) (r k : Nat) (p : Fin d → Int) :
    regionAt false (ballExtent c r) k p ↔
      squaredDistance (List.finRange d) (scalePoint k c) p ≤ square (k*r) := by
  simp [regionAt,extent_radius positive,extent_center positive]

-- Both uniform answers hold at every rational point of the extent, including
-- contacts between two balls whose intersection has no integral point.
theorem coverage_at_scale (isBox : Bool) {q b : BoxCover d} (hq : q.Ordered) (hb : b.Ordered)
    (k : Nat) (positive : 0 < k) (p : Fin d → Int) (confined : (scaleBox k b).Contains p) :
    (coverage isBox q b = .outside → ¬ regionAt isBox q k p) ∧
    (coverage isBox q b = .inside → regionAt isBox q k p) := by
  have hk : (0:Int) < k := by omega
  have cert := coverage_exact isBox hq hb
  cases isBox with
  | true =>
    constructor
    · intro outside hit
      have overlap : q.overlaps b := by
        intro i
        obtain ⟨ql,qh⟩ := (show (scaleBox k q).Contains p from hit) i
        obtain ⟨bl,bh⟩ := confined i
        exact ⟨(Int.mul_le_mul_left hk).mp (Int.le_trans ql bh),(Int.mul_le_mul_left hk).mp (Int.le_trans bl qh)⟩
      obtain ⟨x,inB,inQ⟩ := (box_overlap_hits hq hb).mp overlap
      exact (cert.1.mp outside x inB) inQ
    · intro inside i
      have all := cert.2.1.mp inside
      have lo := (show q.Contains (fun j => (b j).lo) from all _ (fun j => ⟨Int.le_refl _,hb j⟩)) i
      have hi := (show q.Contains (fun j => (b j).hi) from all _ (fun j => ⟨hb j,Int.le_refl _⟩)) i
      exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left lo.1 (Int.natCast_nonneg k)) (confined i).1,
        Int.le_trans (confined i).2 (Int.mul_le_mul_of_nonneg_left hi.2 (Int.natCast_nonneg k))⟩
  | false =>
    let c := centerOf q
    let r := extentRadius q
    have kk : 0 < square k := Nat.mul_pos positive positive
    constructor
    · intro outside hit
      have h := (ball_box_hits (scale_ordered hb k) (scalePoint k c) (k*r)).mpr ⟨p,hit,confined⟩
      rw [scaled_clamp,scaled_distance,square_mul,Nat.mul_le_mul_left_iff kk] at h
      exact cert.1.mp outside _ (fun i => clamp_within (hb i)) h
    · intro inside
      have far := (ball_encloses_exact b hb c r).mpr (cert.2.1.mp inside)
      have h : farSquared (List.finRange d) b c ≤ square r := of_decide_eq_true far
      change squaredDistance _ (scalePoint k c) p ≤ square (k*r)
      rw [square_mul]
      have bound := far_upper (List.finRange d) confined (scalePoint k c)
      rw [scaled_far _ b hb] at bound
      exact Nat.le_trans bound (Nat.mul_le_mul_left _ h)

theorem region_box_hits (isBox : Bool) {q b : BoxCover d} (hq : q.Ordered) (hb : b.Ordered) :
    touches isBox q b = true ↔ ∃ k > 0, ∃ p, (scaleBox k b).Contains p ∧ regionAt isBox q k p := by
  constructor
  · intro hit
    obtain ⟨p,inB,inQ⟩ := (touches_exact isBox hq hb).mp hit
    have one (b : BoxCover d) : scaleBox 1 b = b := by funext i; cases h : b i; simp [scaleBox,h]
    have center : scalePoint 1 (centerOf q) = centerOf q := by funext i; simp [scalePoint]
    refine ⟨1,by decide,p,by simpa only [one] using inB,?_⟩
    simpa [regionAt,regionContains,one,center] using inQ
  · rintro ⟨k,pos,p,inB,inQ⟩
    cases ht : touches isBox q b with
    | true => rfl
    | false => exact False.elim ((coverage_at_scale isBox hq hb k pos p inB).1 (by simp [coverage,ht]) inQ)

-- An entity may use a different rational witness for each region.
theorem uniform_region_hits {oldBox newBox : Bool} {old new b : BoxCover d}
    (ho : old.Ordered) (hn : new.Ordered) (hb : b.Ordered)
    (same : coverage oldBox old b = coverage newBox new b) (uniform : coverage oldBox old b ≠ .mixed)
    (entity : Nat → (Fin d → Int) → Prop) (confined : ∀ k p, entity k p → (scaleBox k b).Contains p) :
    (∃ k > 0, ∃ p, entity k p ∧ regionAt oldBox old k p) ↔
    (∃ k > 0, ∃ p, entity k p ∧ regionAt newBox new k p) := by
  have agree (k : Nat) (pos : 0 < k) (p : Fin d → Int) (e : entity k p) :
      regionAt oldBox old k p ↔ regionAt newBox new k p := by
    have a := coverage_at_scale oldBox ho hb k pos p (confined k p e)
    have z := coverage_at_scale newBox hn hb k pos p (confined k p e)
    cases h : coverage oldBox old b <;> simp_all
  constructor <;> rintro ⟨k,pos,p,e,hit⟩
  · exact ⟨k,pos,p,e,(agree k pos p e).mp hit⟩
  · exact ⟨k,pos,p,e,(agree k pos p e).mpr hit⟩

theorem tree_cover_ordered (bounds : E → BoxCover d) (ordered : ∀ e, (bounds e).Ordered)
    (tree : Tree E) (cover : tree.cover bounds = some b) : b.Ordered := by
  induction tree generalizing b with
  | empty => simp [Tree.cover] at cover
  | leaf e => cases cover; exact ordered e
  | branch l r il ir =>
    cases left : l.cover bounds with
    | none => exact ir (by simpa [Tree.cover, mergeCover, left] using cover)
    | some a =>
      cases right : r.cover bounds with
      | none =>
        obtain rfl : a = b := by simpa [Tree.cover, mergeCover, left, right] using cover
        exact il left
      | some z =>
        obtain rfl : a.hull z = b := by simpa [Tree.cover, mergeCover, left, right] using cover
        intro i
        exact Int.le_trans (Int.min_le_left ..) (Int.le_trans (il left i) (Int.le_max_left ..))

theorem leaf_extent (bounds : E → BoxCover d) (tree : Tree E) (leaf : e ∈ tree.leaves)
    (ordered : (bounds e).Ordered) :
    ∃ b, tree.cover bounds = some b ∧ b.Ordered ∧
      ∀ k p, (scaleBox k (bounds e)).Contains p → (scaleBox k b).Contains p := by
  obtain ⟨b,cover,_⟩ := tree_cover_complete bounds tree leaf (q := bounds e) (fun i => ⟨ordered i,ordered i⟩)
  have low := tree_encloses bounds tree cover leaf (p := fun i => (bounds e i).lo) (fun i => ⟨Int.le_refl _,ordered i⟩)
  have high := tree_encloses bounds tree cover leaf (p := fun i => (bounds e i).hi) (fun i => ⟨ordered i,Int.le_refl _⟩)
  refine ⟨b,cover,fun i => Int.le_trans (low i).1 (low i).2,?_⟩
  intro k p inside i
  have pt := inside i
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left (low i).1 (Int.natCast_nonneg k)) pt.1,
    Int.le_trans pt.2 (Int.mul_le_mul_of_nonneg_left (high i).2 (Int.natCast_nonneg k))⟩

theorem subtree_contact_quiet (bounds : E → BoxCover d) (tree : Tree E) (e : E)
    (leaf : e ∈ tree.leaves) (cover : tree.cover bounds = some b) (ordered : (bounds e).Ordered)
    {oldBox newBox : Bool} {old new : BoxCover d} (ho : old.Ordered) (hn : new.Ordered) (hb : b.Ordered)
    (same : coverage oldBox old b = coverage newBox new b) (uniform : coverage oldBox old b ≠ .mixed)
    (entity : Nat → (Fin d → Int) → Prop) (confined : ∀ k p, entity k p → (scaleBox k (bounds e)).Contains p) :
    (∃ k > 0, ∃ p, entity k p ∧ regionAt oldBox old k p) ↔
    (∃ k > 0, ∃ p, entity k p ∧ regionAt newBox new k p) := by
  obtain ⟨_,found,_,inside⟩ := leaf_extent bounds tree leaf ordered
  obtain rfl := Option.some.inj (found.symm.trans cover)
  exact uniform_region_hits ho hn hb same uniform entity (fun k p h => inside k p (confined k p h))

-- A changed branch must also pass the broad test against the two region extents.
theorem coverage_branch_overlap {oldBox newBox : Bool} {old new b : BoxCover d}
    (ho : old.Ordered) (hn : new.Ordered) (hb : b.Ordered)
    (oldBound : ∀ p, regionContains oldBox old p → old.Contains p)
    (newBound : ∀ p, regionContains newBox new p → new.Contains p)
    (visit : coverage oldBox old b = .mixed ∨ coverage oldBox old b ≠ coverage newBox new b) :
    overlapsBox b old = true ∨ overlapsBox b new = true := by
  have miss (tag : Bool) (q : BoxCover d) (ordered : q.Ordered)
      (bound : ∀ p, regionContains tag q p → q.Contains p) (no : overlapsBox b q ≠ true) :
      coverage tag q b = .outside := by
    apply (coverage_exact tag ordered hb).1.mpr
    intro p pt hit
    exact no ((overlapsBox_exact ..).mpr (fun i => cover_complete (pt i) (bound p hit i)))
  by_cases a : overlapsBox b old = true
  · exact Or.inl a
  by_cases z : overlapsBox b new = true
  · exact Or.inr z
  simp [miss oldBox old ho oldBound a,miss newBox new hn newBound z] at visit

private def lineExtent (d : Nat) : BoxCover d := fun i => if i.val = 0 then ⟨-2,2⟩ else ⟨0,0⟩
private def tangentCenter (d : Nat) (x y : Int) : Fin d → Int :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else 0
private def radialRange (b : BoxCover d) (c : Fin d → Int) : Nat × Nat :=
  (squaredDistance (List.finRange d) c (b.clamp c), farSquared (List.finRange d) b c)

-- On one fixed segment, even both exact radial extrema lose which point is tangent.
theorem tangencies_same_range {d : Nat} (dim : d = 2 ∨ d = 3) :
    let b := lineExtent d
    let c := tangentCenter d 1 1
    let down := tangentCenter d 1 (-1)
    let left := tangentCenter d (-1) 1
    let dist := squaredDistance (List.finRange d)
    radialRange b c = (1,10) ∧ radialRange b down = (1,10) ∧ radialRange b left = (1,10) ∧
    (∀ p, b.Contains p → (dist c p ≤ 1 ↔ dist down p ≤ 1)) ∧
    (∃ p, b.Contains p ∧ dist c p ≤ 1 ∧ 1 < dist left p) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases dim with rfl | rfl <;> decide
  · rcases dim with rfl | rfl <;> decide
  · rcases dim with rfl | rfl <;> decide
  · intro p inside
    have axis (i : Fin d) : square (tangentCenter d 1 1 i - p i).natAbs = square (tangentCenter d 1 (-1) i - p i).natAbs := by
      by_cases h : i.val = 1
      · have h0 : i.val ≠ 0 := by omega
        have hp := inside i
        simp [lineExtent,h0,Interval.contains] at hp
        have atZero : p i = 0 := by omega
        simp [tangentCenter,h,atZero]
      · simp [tangentCenter,h]
    simp only [squaredDistance,axis]
  · refine ⟨tangentCenter d 1 0,?_,?_,?_⟩
    · intro i; by_cases h : i.val = 0 <;> simp [lineExtent,tangentCenter,h,Interval.contains]
    · rcases dim with rfl | rfl <;> decide
    · rcases dim with rfl | rfl <;> decide

end Locus
