import Std

namespace Locus

def limit : Nat := 2^29 - 1

def square (n : Nat) : Nat := n * n

theorem square_mono {a b : Nat} (h : a ≤ b) : square a ≤ square b :=
  Nat.mul_le_mul h h

theorem distance_bound {x y z : Nat}
    (hx : x ≤ 2 * limit) (hy : y ≤ 2 * limit) (hz : z ≤ 2 * limit) :
    square x + square y + square z ≤ 12 * square limit := by
  have h₁ := square_mono hx
  have h₂ := square_mono hy
  have h₃ := square_mono hz
  simp [square, limit] at *
  omega

theorem numeric_exact {x y z : Nat}
    (hx : x ≤ 2 * limit) (hy : y ≤ 2 * limit) (hz : z ≤ 2 * limit) :
    square x + square y + square z < 2^63 := by
  have h := distance_bound hx hy hz
  simp [limit, square] at h ⊢
  omega

theorem widened_subtraction {a b : Int}
    (ha : -(limit : Int) ≤ a ∧ a ≤ limit)
    (hb : -(limit : Int) ≤ b ∧ b ≤ limit) :
    -(2 * (limit : Int)) ≤ a - b ∧ a - b ≤ 2 * (limit : Int) := by omega

theorem extent_bound {a r : Int}
    (ha : -(limit : Int) ≤ a ∧ a ≤ limit)
    (hr : 0 ≤ r ∧ r ≤ limit) :
    -(2 * (limit : Int)) ≤ a - r ∧ a + r ≤ 2 * (limit : Int) := by omega

theorem int64_distance_exact {x y z : Nat}
    (hx : x ≤ 2 * limit) (hy : y ≤ 2 * limit) (hz : z ≤ 2 * limit) :
    (Int64.ofNat (square x + square y + square z)).toInt =
      (square x + square y + square z : Nat) :=
  Int64.toInt_ofNat_of_lt (numeric_exact hx hy hz)

theorem clamp_within {p lo hi : Int} (ordered : lo ≤ hi) :
    lo ≤ min (max p lo) hi ∧ min (max p lo) hi ≤ hi := by omega

theorem component_bound {x rest radius : Nat}
    (hit : square x + rest ≤ square radius) : x ≤ radius := by
  apply Nat.mul_self_le_mul_self_iff.mp
  unfold square at hit
  omega

structure Interval where
  lo : Int
  hi : Int

def Interval.contains (a : Interval) (p : Int) : Prop := a.lo ≤ p ∧ p ≤ a.hi
def Interval.overlaps (a b : Interval) : Prop := a.lo ≤ b.hi ∧ b.lo ≤ a.hi
def Interval.hull (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩

theorem cover_complete {a b : Interval} {p : Int}
    (ha : a.contains p) (hb : b.contains p) : a.overlaps b := by
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hb with ⟨hb₁, hb₂⟩
  constructor <;> omega

theorem hull_contains_left {a b : Interval} {p : Int}
    (h : a.contains p) : (a.hull b).contains p := by
  simp only [Interval.contains, Interval.hull] at *
  constructor <;> omega

theorem hull_contains_right {a b : Interval} {p : Int}
    (h : b.contains p) : (a.hull b).contains p := by
  simp only [Interval.contains, Interval.hull] at *
  constructor <;> omega

theorem ball_axis_cover {a b : Int} {r s rest : Nat}
    (hit : square (a-b).natAbs + rest ≤ square (r+s)) :
    (Interval.mk (a-r) (a+r)).overlaps ⟨b-s,b+s⟩ := by
  have bound := component_bound hit
  have upper := Int.le_natAbs (a := a-b)
  have lower := Int.le_natAbs (a := -(a-b))
  simp only [Int.natAbs_neg] at lower
  constructor <;> dsimp <;> omega

theorem ball_box_axis_cover {c lo hi : Int} {radius rest : Nat}
    (ordered : lo ≤ hi)
    (hit : square (c - min (max c lo) hi).natAbs + rest ≤ square radius) :
    (Interval.mk (c-radius) (c+radius)).overlaps ⟨lo,hi⟩ := by
  have bound := component_bound hit
  have clamp := clamp_within (p := c) ordered
  have upper := Int.le_natAbs (a := c-min (max c lo) hi)
  have lower := Int.le_natAbs (a := -(c-min (max c lo) hi))
  simp only [Int.natAbs_neg] at lower
  constructor <;> dsimp <;> omega

theorem hull_overlap_left {a b q : Interval} (h : a.overlaps q) :
    (a.hull b).overlaps q := by
  simp only [Interval.overlaps, Interval.hull] at *
  constructor <;> omega

theorem hull_overlap_right {a b q : Interval} (h : b.overlaps q) :
    (a.hull b).overlaps q := by
  simp only [Interval.overlaps, Interval.hull] at *
  constructor <;> omega

end Locus
