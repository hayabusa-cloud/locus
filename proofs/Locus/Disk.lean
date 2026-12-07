import Locus.Traversal

namespace Locus.Disk

def AtPrecision (k : Nat) (n : Int) : Prop := ∃ x y z : Int, x*x + y*y = n + 2^k*z

-- Each precision has integer witnesses. The two coordinates may depend on the precision.
def Representable (n : Int) : Prop := ∀ k, AtPrecision k n

private theorem square_four (x : Int) : x*x % 4 = x%2 := by
  have reduce := Int.mul_emod x x 4
  have values : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases values with h|h|h|h <;> rw [reduce,h] <;> omega

-- Multiplication by two sends (x,y) to (x+y,x-y). For an even norm the inverse
-- divides both coordinates by two after this change of variables.
theorem halve {k : Nat} {n : Int} (h : AtPrecision (k+1) (2*n)) : AtPrecision k n := by
  obtain ⟨x,y,z,eq⟩ := h
  rw [Int.pow_succ] at eq
  have even : (x*x+y*y)%2 = 0 := by
    have : x*x+y*y = 2*(n+2^k*z) := by grind
    omega
  have sx := square_four x
  have sy := square_four y
  have parity : x%2 = y%2 := by omega
  let a := (x+y)/2
  let b := (x-y)/2
  have hx : a+b = x := by dsimp [a,b]; omega
  have hy : a-b = y := by dsimp [a,b]; omega
  have id : 2*(a*a+b*b) = x*x+y*y := by rw [← hx,← hy]; grind
  refine ⟨a,b,z,?_⟩
  have : 2*(a*a+b*b) = 2*(n+2^k*z) := by rw [id,eq]; grind
  omega

private theorem binary_double (n : Int) : Representable (2*n) ↔ Representable n := by
  constructor
  · exact fun h k => halve (h (k+1))
  · intro h k
    obtain ⟨x,y,z,eq⟩ := h k
    refine ⟨x+y,x-y,2*z,?_⟩
    grind

-- Lift an odd square by one binary digit at a time.
private theorem lift_square (t : Int) (unit : t%8 = 1) (k : Nat) :
    ∃ x c : Int, x%2 = 1 ∧ x*x = t + 8*2^k*c := by
  induction k with
  | zero => exact ⟨1,(1-t)/8,by decide,by simp; omega⟩
  | succ k ih =>
    obtain ⟨x,c,odd,eq⟩ := ih
    let a : Int := 2^k
    change x*x = t + 8*a*c at eq
    rw [Int.pow_succ]
    change ∃ x c : Int, x%2 = 1 ∧ x*x = t + 8*(a*2)*c
    by_cases hc : c%2 = 0
    · have halves : 2*(c/2) = c := by omega
      exact ⟨x,c/2,odd,by grind⟩
    · have halves : 2*((c+x)/2) = c+x := by omega
      refine ⟨x+4*a,(c+x)/2+a,by omega,?_⟩
      grind

theorem odd_residue {n : Int} (odd : n%2 = 1) (h : AtPrecision 2 n) : n%4 = 1 := by
  obtain ⟨x,y,z,eq⟩ := h
  have sx := square_four x
  have sy := square_four y
  change x*x+y*y = n+4*z at eq
  omega

private theorem odd_binary {n : Int} (odd : n%2 = 1) : Representable n ↔ n%4 = 1 := by
  constructor
  · exact fun h => odd_residue odd (h 2)
  · intro modulus k
    by_cases h : n%8 = 1
    · obtain ⟨x,c,_,eq⟩ := lift_square n h k
      exact ⟨x,0,8*c,by grind⟩
    · obtain ⟨x,c,_,eq⟩ := lift_square (n-4) (by omega) k
      exact ⟨x,2,8*c,by grind⟩

-- The odd part of zero is assigned zero, so the same low-bit test accepts the origin.
def oddPart (n : Nat) : Nat :=
  if n = 0 ∨ n%2 = 1 then n else oddPart (n/2)
termination_by n
decreasing_by omega

abbrev Allowed (n : Nat) : Prop := oddPart n % 4 < 2

theorem zero_allowed : Allowed 0 := by
  unfold Allowed
  rw [oddPart]
  decide

private theorem odd_part (n : Nat) (odd : n%2 = 1) : oddPart n = n := by
  rw [oddPart,ite_eq_left (Or.inr odd)]

theorem even_part (n : Nat) (nz : n ≠ 0) (even : n%2 = 0) :
    oddPart n = oddPart (n/2) := by
  rw [oddPart,ite_eq_right (by omega)]

theorem representable_iff (n : Nat) : Representable n ↔ Allowed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nz : n = 0
    · subst n
      exact ⟨fun _ => zero_allowed,fun _ k => ⟨0,0,0,by simp⟩⟩
    by_cases odd : n%2 = 1
    · rw [odd_binary (by omega)]
      unfold Allowed
      rw [odd_part n odd]
      omega
    · have even : n%2 = 0 := by omega
      have cast : (n : Int) = 2*((n/2 : Nat) : Int) := by omega
      rw [cast,binary_double,ih (n/2) (by omega)]
      unfold Allowed
      rw [even_part n nz even]

private theorem factor_odd {n : Nat} (nz : n ≠ 0) :
    ∃ k, n = oddPart n * 2^k ∧ oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2 = 1
    · exact ⟨0,by simp [odd_part n odd],by rwa [odd_part n odd]⟩
    have even : n%2 = 0 := by omega
    obtain ⟨k,eq,part⟩ := ih (n/2) (by omega) (by omega)
    rw [even_part n nz even]
    exact ⟨k+1,by rw [Nat.pow_succ,← Nat.mul_assoc,← eq]; omega,part⟩

theorem residue_one {n : Nat} (h : n%4 = 1) : Allowed n := by
  unfold Allowed
  rw [odd_part n (by omega)]
  omega

private theorem residue_three {n : Nat} (h : n%4 = 3) : ¬Allowed n := by
  unfold Allowed
  rw [odd_part n (by omega)]
  omega

private theorem residue_two {n : Nat} (h : n%8 = 2) : Allowed n := by
  unfold Allowed
  rw [even_part n (by omega) (by omega),odd_part (n/2) (by omega)]
  omega

private theorem residue_six {n : Nat} (h : n%8 = 6) : ¬Allowed n := by
  unfold Allowed
  rw [even_part n (by omega) (by omega),odd_part (n/2) (by omega)]
  omega

-- Once n fails, the previous possible level belongs to one of these two residue classes.
def floorLevel (n : Nat) : Nat :=
  if Allowed n then n else max (n - (n-1)%4) (n - (n-2)%8)

theorem level_greatest (n : Nat) : Allowed (floorLevel n) ∧ floorLevel n ≤ n ∧
    ∀ k, Allowed k → k ≤ n → k ≤ floorLevel n := by
  unfold floorLevel
  split
  next ok => exact ⟨ok,Nat.le_refl _,fun _ _ h => h⟩
  next bad =>
    have n1 : n%4 ≠ 1 := fun h => bad (residue_one h)
    have n2 : n%8 ≠ 2 := fun h => bad (residue_two h)
    have nz : n ≠ 0 := by intro h; subst n; exact bad zero_allowed
    have lo : 3 ≤ n := by omega
    let a := n - (n-1)%4
    let b := n - (n-2)%8
    have a1 : a%4 = 1 := by dsimp [a]; omega
    have b2 : b%8 = 2 := by dsimp [b]; omega
    change Allowed (max a b) ∧ max a b ≤ n ∧ _
    refine ⟨?_,by dsimp [a,b]; omega,?_⟩
    · by_cases ab : a ≤ b
      · rw [Nat.max_eq_right ab]; exact residue_two b2
      · rw [Nat.max_eq_left (by omega)]; exact residue_one a1
    · intro k ok between
      have different : k ≠ n := fun e => bad (e ▸ ok)
      have k3 : k%4 ≠ 3 := fun h => residue_three h ok
      have k6 : k%8 ≠ 6 := fun h => residue_six h ok
      dsimp [a,b] at *
      omega

def level (n : Int) : Int := if n < 0 then -1 else (floorLevel n.toNat : Int)

theorem level_exact {k : Nat} (ok : Allowed k) (n : Int) :
    (k : Int) ≤ level n ↔ (k : Int) ≤ n := by
  unfold level
  split
  · omega
  · obtain ⟨_,upper,largest⟩ := level_greatest n.toNat
    exact ⟨by omega,fun h => by have := largest k ok (by omega); omega⟩

theorem threshold (x y : Nat) (n : Int) :
    ((square x + square y : Nat) : Int) ≤ level n ↔ ((square x + square y : Nat) : Int) ≤ n := by
  apply level_exact
  apply (representable_iff _).mp
  intro k
  exact ⟨x,y,0,by simp [square]⟩

private theorem second_bit (n : Nat) : n &&& 2 = 0 ↔ n%4 < 2 := by
  have bound : n &&& 2 ≤ 2 := Nat.and_le_right
  have reduced := @Nat.and_mod_two_pow n 2 2
  change (n &&& 2)%4 = n%4 &&& 2 at reduced
  rw [Nat.mod_eq_of_lt (by omega)] at reduced
  rw [reduced]
  have cases : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases cases with h|h|h|h <;> rw [h] <;> decide

private theorem word_allowed (w : BitVec 64) :
    (w >>> w.ctz.toNat) &&& 2 = 0 ↔ Allowed w.toNat := by
  by_cases nz : w.toNat = 0
  · have eq : w = 0 := BitVec.eq_of_toNat_eq nz
    subst w
    refine ⟨fun _ => zero_allowed,fun _ => ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,nz,Nat.zero_shiftRight,Nat.zero_and]
  · obtain ⟨k,factor,odd⟩ := factor_odd nz
    rw [← BitVec.toNat_inj,BitVec.toNat_and,shifted_odd_part _ factor odd]
    exact second_bit _

def wordFloor (w : BitVec 64) : BitVec 64 :=
  if (w >>> w.ctz.toNat) &&& 2 = 0 then w
  else
    let a := w - ((w-1) &&& 3)
    let b := w - ((w-2) &&& 7)
    if a ≤ b then b else a

private theorem word_floor (w : BitVec 64) : (wordFloor w).toNat = floorLevel w.toNat := by
  unfold wordFloor floorLevel
  by_cases ok : Allowed w.toNat
  · rw [ite_eq_left ((word_allowed w).mpr ok),ite_eq_left ok]
  have bad : ¬ (w >>> w.ctz.toNat) &&& 2 = 0 := mt (word_allowed w).mp ok
  rw [ite_eq_right bad,ite_eq_right ok]
  have low : 3 ≤ w.toNat := by
    have one : w.toNat%4 ≠ 1 := fun h => ok (residue_one h)
    have two : w.toNat%8 ≠ 2 := fun h => ok (residue_two h)
    have zero : w.toNat ≠ 0 := fun e => ok (e ▸ zero_allowed)
    omega
  have maskA : ((w-1) &&& 3).toNat = (w.toNat-1)%4 := by
    rw [BitVec.toNat_and,BitVec.toNat_sub_of_le (by change 1 ≤ w.toNat; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have maskB : ((w-2) &&& 7).toNat = (w.toNat-2)%8 := by
    rw [BitVec.toNat_and,BitVec.toNat_sub_of_le (by change 2 ≤ w.toNat; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have fitsA : (w-1) &&& 3 ≤ w := by rw [BitVec.le_def,maskA]; omega
  have fitsB : (w-2) &&& 7 ≤ w := by
    rw [BitVec.le_def,maskB]
    have := Nat.mod_le (w.toNat-2) 8
    omega
  have maxNat (a b : BitVec 64) : (if a ≤ b then b else a).toNat = max a.toNat b.toNat := by
    by_cases h : a ≤ b
    · rw [ite_eq_left h,Nat.max_eq_right (BitVec.le_def.mp h)]
    · have ba : b ≤ a := by rw [BitVec.le_def] at *; omega
      rw [ite_eq_right h,Nat.max_eq_left (BitVec.le_def.mp ba)]
  rw [maxNat,BitVec.toNat_sub_of_le fitsA,BitVec.toNat_sub_of_le fitsB,maskA,maskB]

-- The signed guard discards empty sections before the unsigned shifts and masks.
def wordLevel (w : BitVec 64) : Int :=
  if w.toInt < 0 then -1 else ((wordFloor w).toNat : Int)

theorem word_level (w : BitVec 64) : wordLevel w = level w.toInt := by
  unfold wordLevel level
  by_cases neg : w.toInt < 0
  · simp [neg]
  rw [ite_eq_right neg,ite_eq_right neg,word_floor]
  have sign := BitVec.toInt_eq_toNat_cond w
  have within := w.isLt
  split at sign <;> simp_all <;> omega

end Locus.Disk
