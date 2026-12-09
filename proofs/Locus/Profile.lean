import Locus.Shape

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

theorem enclosure_sides (b a : BoxCover d) :
    boxEncloses b a = true ↔ ∀ i, (b i).lo ≤ (a i).lo ∧ (a i).hi ≤ (b i).hi := by simp [boxEncloses]

-- A positive integral radius needs a diameter of at least two on every axis.
theorem thin_entity_hits {b : BoxCover d} (thin : (b i).hi ≤ (b i).lo + 1) (e q : ClosedShape d)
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

theorem thin_contacts {b : BoxCover d} (thin : (b i).hi ≤ (b i).lo + 1) (e old new : ClosedShape d)
    (fits : boxEncloses b e.bounds = true) (points : ∀ p, e.bounds.Contains p → (old.Lattice p ↔ new.Lattice p)) :
    e.intersects old = e.intersects new := by
  apply Bool.eq_iff_iff.mpr
  rw [thin_entity_hits thin e old fits,thin_entity_hits thin e new fits]
  exact exists_congr fun p => and_congr_right (points p)

private theorem thin_bounds_admitted {b : BoxCover d} (thin : (b i).hi ≤ (b i).lo + 1)
    (e : ClosedShape d) (legal : e.Admissible) (fits : boxEncloses b e.bounds = true) :
    e.bounds.Admitted := by
  cases e with
  | box => exact legal
  | ball c r =>
    have axis := (enclosure_sides ..).mp fits i
    simp only [bounds,ballExtent] at axis
    obtain rfl : r = 0 := by omega
    exact fun j => by simpa [bounds,ballExtent] using legal.1 j

theorem thin_exact (b : BoxCover d) (thin : (b i).hi ≤ (b i).lo + 1) (old new : ClosedShape d) :
    (∀ p, LegalCenter p → b.Contains p → (old.Lattice p ↔ new.Lattice p)) ↔
    ∀ e : ClosedShape d, e.Admissible → boxEncloses b e.bounds = true →
      e.intersects old = e.intersects new := by
  constructor
  · intro points e legal fits
    have allowed := thin_bounds_admitted thin e legal fits
    have within := (box_encloses_exact b e.bounds e.ordered).mp fits
    apply thin_contacts thin e old new fits
    exact fun p inside => points p (fun j => ⟨Int.le_trans (allowed j).1 (inside j).1,
        Int.le_trans (inside j).2 (allowed j).2⟩) (within p inside)
  · intro entities p legal inside
    have fits : boxEncloses b (ballExtent p 0) = true :=
      (enclosure_sides ..).mpr fun j => by simpa [ballExtent,Interval.contains] using inside j
    rw [← point_hits,← point_hits]
    exact Bool.eq_iff_iff.mp (entities (.ball p 0) ⟨legal,by decide⟩ fits)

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

-- A thin hull inherits its endpoints from legal boxes and radius-zero balls.
theorem thin_cover_admitted {i : Fin d} (shape : E → ClosedShape d) (tree : Tree E)
    (leaves : ∀ e ∈ tree.leaves, (shape e).Admissible) (found : tree.cover (fun e => (shape e).bounds) = some b)
    (thin : (b i).hi ≤ (b i).lo + 1) : b.Admitted := by
  apply admitted_hull (fun e => (shape e).bounds) tree ?_ found
  intro e mem
  apply thin_bounds_admitted thin (shape e) (leaves e mem)
  exact (box_encloses_exact b _ (ordered (shape e))).mpr fun _ inside =>
    tree_encloses _ tree found mem inside

end ClosedShape

end Locus
