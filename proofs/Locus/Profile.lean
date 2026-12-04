import Locus.Shape
import Init.Data.Nat.Sqrt.Lemmas

namespace Locus
namespace ClosedShape

-- Coordinates used by the Go constructors, before extending a ball by its radius.
def LegalCenter (c : Fin d → Int) : Prop :=
  ∀ i, -(limit : Int) ≤ c i ∧ c i ≤ limit

def Admissible : ClosedShape d → Prop
  | .box b _ => b.Admitted
  | .ball c r => LegalCenter c ∧ r ≤ limit

def Lattice : ClosedShape d → (Fin d → Int) → Prop
  | .box b _, p => b.Contains p
  | .ball c r, p => squaredDistance (List.finRange d) c p ≤ square r

theorem point_hits (p : Fin d → Int) (q : ClosedShape d) :
    (ball p 0).intersects q = true ↔ q.Lattice p := by
  cases q with
  | ball c r => simp only [intersects,Lattice,decide_eq_true_eq,Nat.zero_add,distance_symm _ p c]
  | box b hb =>
    rw [intersects,decide_eq_true_eq,ball_box_hits hb]
    constructor
    · rintro ⟨x,zero,inside⟩
      exact distance_zero zero ▸ inside
    · intro inside
      exact ⟨p,by simp [distance_self,square],inside⟩

theorem lattice_region (positive : 0 < d) (q : ClosedShape d) (p : Fin d → Int) :
    regionContains q.isBox q.bounds p ↔ q.Lattice p := by
  cases q with
  | box => rfl
  | ball => simp [isBox,bounds,Lattice,regionContains,extent_center positive,extent_radius positive]

-- Every box contact has an integer point in common, even when the region is a ball.
theorem box_hits_points (b : BoxCover d) (hb : b.Ordered) (q : ClosedShape d) :
    (box b hb).intersects q = true ↔ ∃ p, b.Contains p ∧ q.Lattice p := by
  cases q with
  | box a ha => simpa only [intersects,Lattice,overlapsBox_exact,BoxCover.Hits,and_comm] using
      box_overlap_hits (q := b) hb ha
  | ball c r => simpa only [intersects,Lattice,decide_eq_true_eq,BoxCover.Hits,and_comm] using
      ball_box_hits hb c r

-- On a legal extent, every successful branch test admits a legal point witness.
theorem query_point_witness (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered)
    (admitted : b.Admitted) (q : ClosedShape d) :
    touches q.isBox q.bounds b = true ↔
      ∃ p, LegalCenter p ∧ b.Contains p ∧ (ball p 0).intersects q = true := by
  have contact := (region_box_hits q.isBox (ordered q) hb).trans
    (intersects_exact positive (box b hb) q).symm
  rw [contact, box_hits_points]
  constructor
  · rintro ⟨p, inside, hit⟩
    refine ⟨p, fun i => ⟨Int.le_trans (admitted i).1 (inside i).1,
      Int.le_trans (inside i).2 (admitted i).2⟩, inside, (point_hits p q).mpr hit⟩
  · rintro ⟨p, _, inside, hit⟩
    exact ⟨p, inside, (point_hits p q).mp hit⟩

def coordinateBox (d : Nat) : ClosedShape d :=
  .box (fun _ => ⟨-(limit : Int), limit⟩)
    (fun _ => (by decide : -(limit : Int) ≤ limit))

/-- Every legal entity contacts the box of legal coordinates, even when its extent
    reaches beyond a face. A ball's center is a witness. -/
theorem population_box_hits (s : ClosedShape d) (admitted : s.Admissible) :
    s.intersects (coordinateBox d) = true := by
  cases s with
  | box b ordered =>
    apply (overlapsBox_exact ..).mpr
    intro i
    have bound := (show b.Admitted from admitted) i
    have order := ordered i
    change (b i).lo ≤ (limit : Int) ∧ -(limit : Int) ≤ (b i).hi
    omega
  | ball c r =>
    simp only [coordinateBox, intersects, decide_eq_true_eq]
    apply (ball_box_hits (fun _ => (by decide : -(limit : Int) ≤ limit)) c r).mpr
    exact ⟨c, by simp [distance_self], admitted.1⟩

def ceilRoot (n : Nat) : Nat :=
  let k := n.sqrt
  if n = square k then k else k+1

theorem ceilRoot_le (n r : Nat) : ceilRoot n ≤ r ↔ n ≤ square r := by
  have lower := Nat.sqrt_le n
  have upper := Nat.lt_succ_sqrt n
  dsimp only [ceilRoot]
  split
  · rename_i h
    exact Nat.mul_self_le_mul_self_iff.symm.trans (congrArg (· ≤ square r) h.symm).to_iff
  · rename_i h
    constructor
    · intro hr
      exact Nat.le_trans (Nat.le_of_lt upper) (square_mono hr)
    · intro hr
      apply Classical.byContradiction
      intro smaller
      have small := square_mono (show r ≤ n.sqrt by omega)
      unfold square at *
      omega

-- Smallest nonnegative integral radius of a ball at c that intersects q.
def firstRadius (q : ClosedShape d) (c : Fin d → Int) : Nat :=
  match q with
  | .box b _ => ceilRoot (squaredDistance (List.finRange d) c (b.clamp c))
  | .ball z r => ceilRoot (squaredDistance (List.finRange d) c z) - r

theorem firstRadius_exact (q : ClosedShape d) (c : Fin d → Int) (r : Nat) :
    (ball c r).intersects q = true ↔ q.firstRadius c ≤ r := by
  cases q with
  | box b _ => exact (decide_eq_true_iff ..).trans (ceilRoot_le _ _).symm
  | ball e s =>
    simp only [intersects,decide_eq_true_eq,firstRadius,← ceilRoot_le]
    omega

abbrev RadiusFits (b : BoxCover d) (c : Fin d → Int) (r : Nat) : Prop :=
  r ≤ limit ∧ boxEncloses b (ballExtent c r) = true

theorem enclosure_sides (b a : BoxCover d) :
    boxEncloses b a = true ↔ ∀ i, (b i).lo ≤ (a i).lo ∧ (a i).hi ≤ (b i).hi := by simp [boxEncloses]

private theorem fits_smaller {b : BoxCover d} {c : Fin d → Int}
    (fits : RadiusFits b c r) (less : s ≤ r) : RadiusFits b c s := by
  refine ⟨Nat.le_trans less fits.1,(enclosure_sides ..).mpr ?_⟩
  intro i
  have h := (enclosure_sides ..).mp fits.2 i
  simp only [ballExtent] at h ⊢
  omega

def profile (b : BoxCover d) (q : ClosedShape d) (c : Fin d → Int) : Option Nat :=
  let r := q.firstRadius c
  if RadiusFits b c r then some r else none

private theorem probe_reads_profile (b : BoxCover d) (q : ClosedShape d) (fits : RadiusFits b c r) :
    (ball c r).intersects q = true ↔ (profile b q c).any (fun t => decide (t ≤ r)) = true := by
  rw [firstRadius_exact]
  dsimp only [profile]
  split
  · simp
  · rename_i absent
    simp
    exact Nat.lt_of_not_ge (fun h => absent (fits_smaller fits h))

theorem profile_balls (b : BoxCover d) (old new : ClosedShape d) (c : Fin d → Int) :
    profile b old c = profile b new c ↔ ∀ r, RadiusFits b c r →
      (ball c r).intersects old = (ball c r).intersects new := by
  constructor
  · intro equal r fits
    apply Bool.eq_iff_iff.mpr
    rw [probe_reads_profile b old fits,probe_reads_profile b new fits,equal]
  · intro probes
    have transfer (a z : ClosedShape d)
        (agree : ∀ r, RadiusFits b c r → (ball c r).intersects a = (ball c r).intersects z)
        (fits : RadiusFits b c (a.firstRadius c)) :
        RadiusFits b c (z.firstRadius c) ∧ z.firstRadius c ≤ a.firstRadius c := by
      have hit := (firstRadius_exact a c _).mpr (Nat.le_refl _)
      rw [agree _ fits,firstRadius_exact] at hit
      exact ⟨fits_smaller fits hit,hit⟩
    have forward := transfer old new probes
    have back := transfer new old (fun r h => (probes r h).symm)
    by_cases a : RadiusFits b c (old.firstRadius c)
    · have z := forward a
      simp [profile,Nat.le_antisymm (back z.1).2 z.2]
    · have z : ¬ RadiusFits b c (new.firstRadius c) := fun h => a (back h).1
      simp [profile,a,z]

-- The smaller first-contact radius is the least separating probe at this center.
theorem first_difference {b : BoxCover d} {old new : ClosedShape d}
    (different : profile b old c ≠ profile b new c) :
    let r := min (old.firstRadius c) (new.firstRadius c)
    RadiusFits b c r ∧ (ball c r).intersects old ≠ (ball c r).intersects new ∧
      ∀ s < r, (ball c s).intersects old = false ∧ (ball c s).intersects new = false := by
  dsimp only
  have distinct : old.firstRadius c ≠ new.firstRadius c := by
    intro h; exact different (by simp [profile,h])
  have witness : ∃ s, RadiusFits b c s ∧ (ball c s).intersects old ≠ (ball c s).intersects new := by
    apply Classical.byContradiction
    intro none
    exact different ((profile_balls b old new c).mpr (fun s fits =>
      Classical.byContradiction (fun unequal => none ⟨s,fits,unequal⟩)))
  obtain ⟨s,fits,disagrees⟩ := witness
  have beyond : min (old.firstRadius c) (new.firstRadius c) ≤ s := by
    by_cases a : (ball c s).intersects old = true
    · exact Nat.le_trans (Nat.min_le_left ..) ((firstRadius_exact ..).mp a)
    · have z : (ball c s).intersects new = true := by
        cases h : (ball c s).intersects old <;> cases j : (ball c s).intersects new <;> simp_all
      exact Nat.le_trans (Nat.min_le_right ..) ((firstRadius_exact ..).mp z)
  refine ⟨fits_smaller fits beyond,?_,?_⟩
  · intro equal
    have h := Bool.eq_iff_iff.mp equal
    rw [firstRadius_exact,firstRadius_exact] at h
    omega
  · intro t smaller
    have miss (q : ClosedShape d) (less : t < q.firstRadius c) : (ball c t).intersects q = false := by
      cases h : (ball c t).intersects q with
      | false => rfl
      | true => exact False.elim (Nat.not_le_of_gt less ((firstRadius_exact ..).mp h))
    exact ⟨miss old (by omega),miss new (by omega)⟩

private theorem zero_fits {b : BoxCover d} (inside : b.Contains c) : RadiusFits b c 0 := by
  simp [RadiusFits,boxEncloses,ballExtent]
  exact inside

-- A difference visible to any allowed entity is visible to an allowed ball.
theorem profile_exact (b : BoxCover d) (old new : ClosedShape d) :
    (∀ c, LegalCenter c → profile b old c = profile b new c) ↔
    ∀ e : ClosedShape d, e.Admissible → boxEncloses b e.bounds = true →
      e.intersects old = e.intersects new := by
  constructor
  · intro equal e valid inside
    cases e with
    | ball c r => exact (profile_balls b old new c).mp (equal c valid.1) r ⟨valid.2,inside⟩
    | box a ha =>
      apply Bool.eq_iff_iff.mpr
      rw [box_hits_points,box_hits_points]
      apply exists_congr; intro p; apply and_congr_right; intro pt
      have legal : LegalCenter p := fun i => ⟨Int.le_trans (valid i).1 (pt i).1,Int.le_trans (pt i).2 (valid i).2⟩
      have localPoint := (box_encloses_exact b a ha).mp inside p pt
      rw [← point_hits,← point_hits]
      exact Bool.eq_iff_iff.mp ((profile_balls b old new p).mp (equal p legal) 0 (zero_fits localPoint))
  · intro equal c legal
    exact (profile_balls b old new c).mpr (fun r fits => equal (.ball c r) ⟨legal,fits.1⟩ fits.2)

-- The filler box preserves the exact root extent while the first leaf changes membership.
theorem separating_pair {b : BoxCover d} (ordered : b.Ordered) (admitted : b.Admitted)
    (legal : LegalCenter c) {old new : ClosedShape d} (different : profile b old c ≠ profile b new c) :
    ∃ e : ClosedShape d, e.Admissible ∧ (box b ordered).Admissible ∧
      (Tree.branch (.leaf e) (.leaf (.box b ordered))).cover bounds = some b ∧ e.intersects old ≠ e.intersects new := by
  let r := min (old.firstRadius c) (new.firstRadius c)
  obtain ⟨fits,changed,_⟩ := first_difference different
  change RadiusFits b c r at fits
  refine ⟨.ball c r,⟨legal,fits.1⟩,admitted,?_,changed⟩
  change some ((ballExtent c r).hull b) = some b
  congr 1; funext i
  have sides := (enclosure_sides ..).mp fits.2 i
  simp only [BoxCover.hull,Interval.hull,Int.min_eq_right sides.1,Int.max_eq_right sides.2]

-- A fixed coordinate leaves no room for an entity ball of positive radius.
theorem flat_entity_hits {b : BoxCover d} (fixed : (b i).lo = (b i).hi) (e q : ClosedShape d)
    (fits : boxEncloses b e.bounds = true) :
    e.intersects q = true ↔ ∃ p, e.bounds.Contains p ∧ q.Lattice p := by
  cases e with
  | box a ha => exact box_hits_points a ha q
  | ball c r =>
    have axis := (enclosure_sides ..).mp fits i
    simp only [bounds,ballExtent] at axis
    obtain rfl : r = 0 := by omega
    rw [point_hits]
    constructor
    · intro h; exact ⟨c,fun j => by simp [bounds,ballExtent,Interval.contains],h⟩
    · rintro ⟨p,pt,hit⟩
      have same : p = c := by
        funext j; have pair := pt j; simpa [bounds,ballExtent,Interval.contains] using Int.le_antisymm pair.2 pair.1
      exact same ▸ hit

theorem flat_exact (b : BoxCover d) (fixed : (b i).lo = (b i).hi) (old new : ClosedShape d) :
    (∀ p, LegalCenter p → b.Contains p → (old.Lattice p ↔ new.Lattice p)) ↔
    ∀ e : ClosedShape d, e.Admissible → boxEncloses b e.bounds = true →
      e.intersects old = e.intersects new := by
  rw [← profile_exact]
  constructor
  · intro points c legal
    apply (profile_balls b old new c).mpr
    intro r fits
    have sides := (enclosure_sides ..).mp fits.2
    have bound := sides i
    simp only [ballExtent] at bound
    obtain rfl : r = 0 := by omega
    apply Bool.eq_iff_iff.mpr
    rw [point_hits,point_hits]
    exact points c legal (fun j => by simpa [Interval.contains,ballExtent] using sides j)
  · intro equal p legal inside
    rw [← point_hits,← point_hits]
    exact Bool.eq_iff_iff.mp ((profile_balls b old new p).mp (equal p legal) 0 (zero_fits inside))

-- A hull of legal boxes has legal endpoints on every axis.
private theorem admitted_hull (extent : E → BoxCover d) (tree : Tree E)
    (leaves : ∀ e ∈ tree.leaves, (extent e).Admitted) (found : tree.cover extent = some b) : b.Admitted := by
  induction tree generalizing b with
  | empty => contradiction
  | leaf e => cases found; exact leaves e (by simp [Tree.leaves])
  | branch l r left right =>
    have a {x : BoxCover d} (h : l.cover extent = some x) : x.Admitted :=
      left (fun e mem => leaves e (List.mem_append_left _ mem)) h
    have z {y : BoxCover d} (h : r.cover extent = some y) : y.Admitted :=
      right (fun e mem => leaves e (List.mem_append_right _ mem)) h
    cases hl : l.cover extent with
    | none => exact z (by simpa [Tree.cover,hl,mergeCover] using found)
    | some x =>
      cases hr : r.cover extent with
      | none =>
        have same : x = b := by simpa [Tree.cover,hl,hr,mergeCover] using found
        exact same ▸ a hl
      | some y =>
        have same : x.hull y = b := by simpa [Tree.cover,hl,hr,mergeCover] using found
        subst b; intro j
        have xOK := a hl j
        have yOK := z hr j
        simp only [BoxCover.hull,Interval.hull]
        omega

-- A fixed coordinate forces each admitted ball in the subtree to have radius zero.
theorem flat_cover_admitted {i : Fin d} (shape : E → ClosedShape d) (tree : Tree E)
    (leaves : ∀ e ∈ tree.leaves, (shape e).Admissible) (found : tree.cover (fun e => (shape e).bounds) = some b)
    (fixed : (b i).lo = (b i).hi) : b.Admitted := by
  apply admitted_hull (fun e => (shape e).bounds) tree ?_ found
  intro e mem
  have ord := ordered (shape e)
  have low := tree_encloses _ tree found mem (p := fun j => ((shape e).bounds j).lo)
    (fun j => ⟨Int.le_refl _,ord j⟩)
  have high := tree_encloses _ tree found mem (p := fun j => ((shape e).bounds j).hi)
    (fun j => ⟨ord j,Int.le_refl _⟩)
  have ok := leaves e mem
  cases eq : shape e with
  | box a ha => simpa [eq,Admissible,bounds] using ok
  | ball c r =>
    have left := (low i).1
    have right := (high i).2
    simp only [eq,bounds,ballExtent] at left right
    obtain rfl : r = 0 := by omega
    have legal : LegalCenter c := (show LegalCenter c ∧ 0 ≤ limit by simpa [eq,Admissible] using ok).1
    exact fun j => by simpa [bounds,ballExtent] using legal j

end ClosedShape

private def gridPoint (d : Nat) (x y z : Int) : Fin d → Int :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

-- All integer positions in the unit ball's bounding box give the same answers.
-- The ball itself distinguishes the regions centered at (2,2) and (3,3).
theorem lattice_blind_spot {d : Nat} (dim : d = 2 ∨ d = 3) :
    let old := ClosedShape.ball (gridPoint d 2 2 0) 2
    let new := ClosedShape.ball (gridPoint d 3 3 0) 3
    let entity := ClosedShape.ball (gridPoint d 0 0 0) 1
    (∀ x y z : Fin 3,
      let p := ClosedShape.ball (gridPoint d ((x.val : Int)-1) ((y.val : Int)-1) ((z.val : Int)-1)) 0
      p.intersects old = p.intersects new) ∧ entity.intersects old = true ∧ entity.intersects new = false := by
  rcases dim with rfl | rfl <;> decide

end Locus
