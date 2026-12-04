import Locus.Contact

namespace Locus

-- Points are balls of radius zero. All shapes in a frame have the same dimension.
inductive ClosedShape (d : Nat) where
  | box (extent : BoxCover d) (ordered : extent.Ordered)
  | ball (center : Fin d → Int) (radius : Nat)

namespace ClosedShape

def bounds : ClosedShape d → BoxCover d
  | .box b _ => b
  | .ball c r => ballExtent c r

def isBox : ClosedShape d → Bool
  | .box .. => true
  | .ball .. => false

def intersects : ClosedShape d → ClosedShape d → Bool
  | .box a _, .box b _ => overlapsBox a b
  | .ball c r, .box b _ | .box b _, .ball c r =>
    decide (squaredDistance (List.finRange d) c (b.clamp c) ≤ square r)
  | .ball c r, .ball e s => decide (squaredDistance (List.finRange d) c e ≤ square (r+s))

theorem ordered (s : ClosedShape d) : s.bounds.Ordered := by
  cases s with
  | box b h => exact h
  | ball c r => intro i; change c i - r ≤ c i + r; omega

abbrev containsAt (s : ClosedShape d) := regionAt s.isBox s.bounds

-- A ball may touch another ball between integer grid points.
theorem intersects_exact (positive : 0 < d) (s q : ClosedShape d) :
    s.intersects q = true ↔ ∃ k > 0, ∃ p, s.containsAt k p ∧ q.containsAt k p := by
  cases s with
  | box a ha =>
    cases q with
    | box b hb =>
      exact (region_box_hits true ha hb).trans (by simp [containsAt,regionAt,isBox,bounds,and_comm])
    | ball c r =>
      rw [intersects,← touches_ball positive]
      exact region_box_hits false (ordered (.ball c r)) ha
  | ball c r =>
    cases q with
    | box b hb =>
      rw [intersects,← touches_ball positive]
      exact (region_box_hits false (ordered (.ball c r)) hb).trans (by simp [containsAt,regionAt,isBox,bounds,and_comm])
    | ball e s =>
      simpa only [intersects,decide_eq_true_eq,containsAt,isBox,bounds,region_at_ball positive] using ball_ball_hits c e r s

theorem confined (positive : 0 < d) (s : ClosedShape d) (k : Nat) (p : Fin d → Int)
    (inside : s.containsAt k p) : (scaleBox k s.bounds).Contains p := by
  cases s with
  | box => exact inside
  | ball c r =>
    have hit := (region_at_ball positive c r k p).mp inside
    have axis (axes : List (Fin d)) (i : Fin d) (mem : i ∈ axes) :
        square (scalePoint k c i - p i).natAbs ≤ squaredDistance axes (scalePoint k c) p := by
      induction axes with
      | nil => cases mem
      | cons j tail ih =>
        simp only [squaredDistance,List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | h
        · omega
        · exact Nat.le_trans (ih h) (Nat.le_add_left ..)
    intro i
    have bound := Nat.le_trans (axis _ i (List.mem_finRange i)) hit
    have contact := ball_axis_cover (a := scalePoint k c i) (b := p i) (r := k*r) (s := 0)
      (rest := 0) (by simpa using bound)
    simpa [bounds,ballExtent,scaleBox,scalePoint,Interval.overlaps,Interval.contains,
      Int.mul_sub,Int.mul_add,Int.natCast_mul] using contact

theorem hit_overlaps (positive : 0 < d) {s q : ClosedShape d} (hit : s.intersects q = true) :
    s.bounds.overlaps q.bounds := by
  obtain ⟨k,pos,p,a,b⟩ := (intersects_exact positive s q).mp hit
  intro i
  have common := cover_complete (confined positive s k p a i) (confined positive q k p b i)
  have posInt : (0 : Int) < k := by omega
  exact ⟨Int.le_of_mul_le_mul_left common.1 posInt,Int.le_of_mul_le_mul_left common.2 posInt⟩

end ClosedShape
end Locus
