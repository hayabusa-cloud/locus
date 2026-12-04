import Locus.Enclosure

namespace Locus

theorem distance_symm (axes : List (Fin d)) (c e : Fin d → Int) :
    squaredDistance axes c e = squaredDistance axes e c := by
  have axis (i : Fin d) : (c i-e i).natAbs = (e i-c i).natAbs := by
    rw [← Int.natAbs_neg (c i-e i),Int.neg_sub]
  simp only [squaredDistance,axis]

theorem distance_self (axes : List (Fin d)) (c : Fin d → Int) : squaredDistance axes c c = 0 := by
  induction axes with
  | nil => rfl
  | cons i tail ih => simpa [squaredDistance,square] using ih

-- If the sum of the radii is positive, the point dividing the segment
-- between the centers in the ratio r:s belongs to both closed balls.
theorem ball_contact_witness (c e : Fin d → Int) (r s : Nat)
    (hit : squaredDistance (List.finRange d) c e ≤ square (r+s)) :
    ∃ k > 0, ∃ p, squaredDistance (List.finRange d) (scalePoint k c) p ≤ square (k*r) ∧
      squaredDistance (List.finRange d) (scalePoint k e) p ≤ square (k*s) := by
  by_cases zero : r+s = 0
  · have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst r; subst s
    refine ⟨1,by decide,c,?_,?_⟩
    · have one : scalePoint 1 c = c := by funext i; simp [scalePoint]
      simp [one,distance_self,square]
    · have one : scalePoint 1 e = e := by funext i; simp [scalePoint]
      simpa only [one,Nat.mul_zero,distance_symm (List.finRange d) e c,Nat.zero_add] using hit
  · let p := fun i => (s : Int)*c i + (r : Int)*e i
    have first := squared_distance_factor (List.finRange d) (scalePoint (r+s) c) p c e r (fun i => by simp only [scalePoint,p,Int.natCast_add,Int.add_mul,Int.mul_sub]; omega)
    have second := squared_distance_factor (List.finRange d) (scalePoint (r+s) e) p e c s (fun i => by simp only [scalePoint,p,Int.natCast_add,Int.add_mul,Int.mul_sub]; omega)
    refine ⟨r+s,by omega,p,?_,?_⟩
    · rw [first,square_mul,Nat.mul_comm (square (r+s))]; exact Nat.mul_le_mul_left _ hit
    · rw [second,distance_symm _ e c,square_mul,Nat.mul_comm (square (r+s))]; exact Nat.mul_le_mul_left _ hit

theorem distance_zero {c p : Fin d → Int} (h : squaredDistance (List.finRange d) c p ≤ 0) : c = p := by
  have each (axes : List (Fin d)) (zero : squaredDistance axes c p ≤ 0) (i : Fin d) (hi : i ∈ axes) : c i = p i := by
    induction axes with
    | nil => cases hi
    | cons j tail ih =>
      change square (c j-p j).natAbs + squaredDistance tail c p ≤ 0 at zero
      rcases List.mem_cons.mp hi with rfl | mem
      · have sq : (c i-p i).natAbs*(c i-p i).natAbs = 0 := by unfold square at zero; omega
        have h0 : (c i-p i).natAbs = 0 := by rcases Nat.mul_eq_zero.mp sq with h | h <;> exact h
        have diff := Int.natAbs_eq_zero.mp h0
        omega
      · exact ih (by omega) mem
  exact funext (fun i => each _ h i (List.mem_finRange i))

private theorem distance_cons (i : Fin d) (tail : List (Fin d)) (x y : Fin d → Int) :
    (squaredDistance (i::tail) x y : Int) = (x i-y i)*(x i-y i) + (squaredDistance tail x y : Int) := by
  simp [squaredDistance,square,Int.natCast_mul]

-- The residual is the squared length of the weighted sum of the two displacements.
private theorem distance_balance (axes : List (Fin d)) (a b p : Fin d → Int) (r s : Nat) :
    r*s*squaredDistance axes a b + squaredDistance axes (fun i => (s:Int)*(a i-p i)+(r:Int)*(b i-p i)) (fun _ => 0) =
    (r+s)*(s*squaredDistance axes a p+r*squaredDistance axes b p) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul]
  induction axes with
  | nil => simp [squaredDistance]
  | cons i tail ih => simp only [distance_cons,Int.sub_zero]; grind

private theorem centers_within (a b p : Fin d → Int) (r s : Nat)
    (left : squaredDistance (List.finRange d) a p ≤ square r)
    (right : squaredDistance (List.finRange d) b p ≤ square s) :
    squaredDistance (List.finRange d) a b ≤ square (r+s) := by
  by_cases hr : r = 0
  · subst r; rw [distance_zero left,distance_symm]; simpa using right
  by_cases hs : s = 0
  · subst s; rw [distance_zero right]; simpa using left
  have scaled := Nat.mul_le_mul_left (r+s) (Nat.add_le_add (Nat.mul_le_mul_left s left) (Nat.mul_le_mul_left r right))
  have factor : (r+s)*(s*square r+r*square s) = r*s*square (r+s) := by unfold square; grind
  rw [factor,← distance_balance] at scaled
  exact (Nat.mul_le_mul_left_iff (Nat.mul_pos (by omega : 0 < r) (by omega : 0 < s))).mp
    (Nat.le_trans (Nat.le_add_right ..) scaled)

theorem ball_ball_hits (c e : Fin d → Int) (r s : Nat) :
    squaredDistance (List.finRange d) c e ≤ square (r+s) ↔
    ∃ k > 0, ∃ p, squaredDistance (List.finRange d) (scalePoint k c) p ≤ square (k*r) ∧
      squaredDistance (List.finRange d) (scalePoint k e) p ≤ square (k*s) := by
  refine ⟨ball_contact_witness c e r s,?_⟩
  rintro ⟨k,pos,p,first,second⟩
  have h := centers_within _ _ p _ _ first second
  rw [scaled_distance,← Nat.mul_add,square_mul] at h
  exact (Nat.mul_le_mul_left_iff (show 0 < square k from Nat.mul_pos pos pos)).mp h

end Locus
