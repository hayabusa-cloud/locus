import Std

namespace Locus

-- The coordinates have already been centered and biased into the 30-bit domain.
-- Each mask separates the remaining groups of adjacent bits.

private def spreadStep (shift : Nat) (mask x : BitVec 64) : BitVec 64 :=
  (x ||| (x <<< shift)) &&& mask

private def spread2 (x : BitVec 30) : BitVec 64 :=
  x.zeroExtend 64
    |> spreadStep 16 0x0000ffff0000ffff
    |> spreadStep 8  0x00ff00ff00ff00ff
    |> spreadStep 4  0x0f0f0f0f0f0f0f0f
    |> spreadStep 2  0x3333333333333333
    |> spreadStep 1  0x5555555555555555

private def spread3 (x : BitVec 30) : BitVec 64 :=
  (x.zeroExtend 64 >>> 10)
    |> spreadStep 32 0x001f00000000ffff
    |> spreadStep 16 0x001f0000ff0000ff
    |> spreadStep 8  0x100f00f00f00f00f
    |> spreadStep 4  0x10c30c30c30c30c3
    |> spreadStep 2  0x1249249249249249

def morton2 (x y : BitVec 30) : BitVec 64 :=
  spread2 x ||| (spread2 y <<< 1)

def morton3 (x y z : BitVec 30) : BitVec 64 :=
  spread3 x ||| (spread3 y <<< 1) ||| (spread3 z <<< 2)

private def placedBit (stride skip i : Nat) : BitVec 64 :=
  if i < skip then 0 else BitVec.twoPow 64 (stride * (i - skip))

/-- Interleave one axis by placing each retained input bit at a multiple of the stride. -/
def mortonAxis (stride skip : Nat) (x : BitVec 30) : Nat → BitVec 64
  | 0 => 0
  | i + 1 =>
    let previous := mortonAxis stride skip x i
    if x.getLsbD i then previous ||| placedBit stride skip i else previous

private theorem step_or (n : Nat) (mask a b : BitVec 64) :
    spreadStep n mask (a ||| b) = spreadStep n mask a ||| spreadStep n mask b := by
  unfold spreadStep
  rw [BitVec.shiftLeft_or_distrib]
  have regroup : (a ||| b) ||| ((a <<< n) ||| (b <<< n)) =
      (a ||| (a <<< n)) ||| (b ||| (b <<< n)) := by ac_rfl
  rw [regroup, BitVec.and_or_distrib_right]

-- A function that preserves zero and bitwise OR is determined by the 30 words
-- with a single bit set. Reassemble any coordinate one bit at a time.
private theorem axis_exact (f : BitVec 30 → BitVec 64) (stride skip : Nat)
    (zero : f 0 = 0) (unions : ∀ a b, f (a ||| b) = f a ||| f b)
    (single : ∀ i : Fin 30, f (BitVec.twoPow 30 i.val) = placedBit stride skip i.val)
    (x : BitVec 30) : f x = mortonAxis stride skip x 30 := by
  have lowerBits (k : Nat) (hk : k ≤ 30) :
      f ((x.setWidth k).setWidth 30) = mortonAxis stride skip x k := by
    induction k with
    | zero => simpa [BitVec.of_length_zero (x := x.setWidth 0), mortonAxis] using zero
    | succ k ih =>
      have before := ih (by omega)
      cases h : x.getLsbD k with
      | false =>
        rw [BitVec.setWidth_setWidth_succ_eq_setWidth_setWidth_of_getLsbD_false h, before]
        simp [mortonAxis, h]
      | true =>
        have bit := single ⟨k, by omega⟩
        rw [BitVec.setWidth_setWidth_succ_eq_setWidth_setWidth_or_twoPow_of_getLsbD_true h,
          unions, before]
        simp [mortonAxis, h, bit]
  simpa using lowerBits 30 (by decide)

private theorem spread2_exact (x : BitVec 30) : spread2 x = mortonAxis 2 0 x 30 := by
  apply axis_exact
  · decide
  · intro a b
    simp only [spread2, BitVec.zeroExtend, BitVec.setWidth_or, step_or]
  · decide +kernel

private theorem spread3_exact (x : BitVec 30) : spread3 x = mortonAxis 3 10 x 30 := by
  apply axis_exact
  · decide
  · intro a b
    simp only [spread3, BitVec.zeroExtend, BitVec.setWidth_or, BitVec.ushiftRight_or_distrib, step_or]
  · decide +kernel

theorem morton2_exact (x y : BitVec 30) :
    morton2 x y = mortonAxis 2 0 x 30 ||| (mortonAxis 2 0 y 30 <<< 1) := by
  simp only [morton2, spread2_exact]

theorem morton3_exact (x y z : BitVec 30) :
    morton3 x y z = mortonAxis 3 10 x 30 ||| (mortonAxis 3 10 y 30 <<< 1) |||
      (mortonAxis 3 10 z 30 <<< 2) := by
  simp only [morton3, spread3_exact]

end Locus
