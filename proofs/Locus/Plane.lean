import Locus.Profile

namespace Locus.Plane

-- Round down to the last possible squared distance modulo eight.
def level (n : Int) : Int :=
  if n < 0 then -1 else
  match n % 8 with
  | 3 => n - 1
  | 6 => n - 1
  | 7 => n - 2
  | _ => n

abbrev Allowed (k : Nat) : Prop := k % 8 ≠ 3 ∧ k % 8 ≠ 6 ∧ k % 8 ≠ 7

private theorem two_squares (x y : Nat) : Allowed (square x + square y) := by
  have residues : ∀ a b : Fin 8, Allowed (square a.val + square b.val) := by decide
  have h := residues ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩
  have sq (n : Nat) : square (n % 8) % 8 = square n % 8 := (Nat.mul_mod n n 8).symm
  have reduced : (square (x%8) + square (y%8)) % 8 = (square x + square y) % 8 := by
    rw [Nat.add_mod, sq, sq, ← Nat.add_mod]
  change Allowed (square (x%8) + square (y%8)) at h
  unfold Allowed at h ⊢
  rwa [reduced] at h

private theorem level_exact {k : Nat} (possible : Allowed k) (n : Int) :
    (k : Int) ≤ level n ↔ (k : Int) ≤ n := by
  unfold Allowed at possible
  unfold level
  split <;> (try split) <;> omega

-- This is the greatest reach supported by the residue test alone.
theorem level_greatest (n : Nat) : Allowed (level n).toNat ∧ (level n).toNat ≤ n ∧
    ∀ k, Allowed k → k ≤ n → k ≤ (level n).toNat := by
  have bounded : 0 ≤ level n ∧ level n ≤ (n : Int) ∧ Allowed (level n).toNat := by
    have nonnegative : ¬ (n : Int) < 0 := by omega
    simp only [level,ite_eq_right nonnegative]
    split <;> unfold Allowed <;> (first | omega | simp_all <;> omega)
  refine ⟨bounded.2.2,by omega,?_⟩
  intro k hk kn
  have := (level_exact hk n).mpr (by omega)
  omega

theorem disk_threshold (x y : Nat) (n : Int) :
    ((square x + square y : Nat) : Int) ≤ level n ↔ ((square x + square y : Nat) : Int) ≤ n :=
  level_exact (two_squares x y) n

-- Differences of two squares never have residue two modulo four.
private theorem square_four (n : Nat) : square n % 4 = 0 ∨ square n % 4 = 1 := by
  have finite : ∀ i : Fin 4, square i.val % 4 = 0 ∨ square i.val % 4 = 1 := by decide
  have h := finite ⟨n%4, Nat.mod_lt _ (by decide)⟩
  have reduced : square (n % 4) % 4 = square n % 4 := (Nat.mul_mod n n 4).symm
  simpa only [reduced] using h

private theorem reach_mod_four (r h : Nat) : ((square r : Int) - square h) % 4 ≠ 2 := by
  rcases square_four r with a|a <;> rcases square_four h with b|b <;> omega

-- Native reaches need only merge residues five and seven in the same block of eight.
def key (n : Int) : Int := if n < 0 then -1 else if n % 8 = 7 then n - 2 else n

theorem disk_keys (r h s k : Nat) :
    let a := (square r : Int) - square h
    let b := (square s : Int) - square k
    key a = key b ↔ level a = level b := by
  have decode (n : Int) : level (key n) = level n := by
    unfold key
    split
    · simp [level,‹n < 0›]
    split
    · have pos : ¬ n - 2 < 0 := by omega
      have residue : (n-2) % 8 = 5 := by omega
      simp [level,‹¬n < 0›,‹n % 8 = 7›,pos,residue]
    · rfl
  have encode (n : Int) (possible : n % 4 ≠ 2) :
      key n = if level n % 4 = 2 then level n + 1 else level n := by
    by_cases neg : n < 0
    · simp [key,level,neg]
    have values : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases values with v|v|v|v|v|v|v|v <;> simp [key,level,neg,v] <;> omega
  intro a b
  constructor
  · intro e
    simpa only [decode] using congrArg level e
  · intro e
    rw [encode a (reach_mod_four r h),encode b (reach_mod_four s k),e]

def reach (q : BoxCover d) (axis : Fin d) (height : Int) : Int :=
  (square (extentRadius q) : Int) - square ((centerOf q axis) - height).natAbs

-- The remaining two axes are the coordinates of the disk center in the plane.
def sameDisk (oldBox newBox : Bool) (b old new : BoxCover d) : Bool :=
  !oldBox && !newBox && ((List.finRange d).find? (fun i => (b i).lo == (b i).hi)).any fun i =>
    match (List.finRange d).erase i with
    | [j,k] => centerOf old j == centerOf new j && centerOf old k == centerOf new k &&
        key (reach old i (b i).lo) == key (reach new i (b i).lo)
    | _ => false

private theorem section_point {b : BoxCover d} {i j k : Fin d}
    (axes : (List.finRange d).erase i = [j,k]) (fixed : (b i).lo = (b i).hi)
    {p : Fin d → Int} (inside : b.Contains p) (q : BoxCover d) :
    regionContains false q p ↔
      ((square (centerOf q j - p j).natAbs + square (centerOf q k - p k).natAbs : Nat) : Int) ≤
        level (reach q i (b i).lo) := by
  let f := fun axis => square (centerOf q axis - p axis).natAbs
  have order := ((List.perm_cons_erase (List.mem_finRange i)).map f).sum_nat
  rw [axes] at order
  have place : p i = (b i).lo := by have := inside i; unfold Interval.contains at this; omega
  change ((List.finRange d).map f).sum ≤ _ ↔ _
  rw [order]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,f]
  rw [disk_threshold,reach,place]
  omega

theorem disk_points {b old new : BoxCover d} (same : sameDisk oldBox newBox b old new = true) :
    ∃ i, (b i).lo = (b i).hi ∧ ∀ p, b.Contains p →
      (regionContains oldBox old p ↔ regionContains newBox new p) := by
  simp only [sameDisk,Bool.and_eq_true,Bool.not_eq_true'] at same
  obtain ⟨⟨rfl,rfl⟩,same⟩ := same
  cases found : (List.finRange d).find? (fun i => (b i).lo == (b i).hi) with
  | none => simp [found] at same
  | some i =>
    have flat : ((b i).lo == (b i).hi) = true := List.find?_some (p := fun a : Fin d => (b a).lo == (b a).hi) found
    have fixed := beq_iff_eq.mp flat
    simp only [found,Option.any_some] at same
    split at same
    next j k axes =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      refine ⟨i,fixed,fun p inside => ?_⟩
      have levels : level (reach old i (b i).lo) = level (reach new i (b i).lo) :=
        (disk_keys _ _ _ _).mp same.2
      rw [section_point axes fixed inside,section_point axes fixed inside,same.1.1,same.1.2,levels]
    next => contradiction

theorem reach_int64 {r h : Nat} (radius : r ≤ limit) (offset : h ≤ 3*limit) :
    -(2^63 : Int) < (square r : Int) - square h ∧ (square r : Int) - square h < 2^63 := by
  have := square_mono radius
  have := square_mono offset
  have : square (3*limit) < 2^63 := by decide
  have : square limit < 2^63 := by decide
  omega

end Locus.Plane

namespace Locus.ClosedShape

theorem plane_contacts (positive : 0 < d) (entity old new : ClosedShape d) {b : BoxCover d}
    (same : Plane.sameDisk old.isBox new.isBox b old.bounds new.bounds = true)
    (fits : boxEncloses b entity.bounds = true) : entity.intersects old = entity.intersects new := by
  obtain ⟨_,fixed,points⟩ := Plane.disk_points same
  apply Bool.eq_iff_iff.mpr
  rw [flat_entity_hits fixed _ old fits,flat_entity_hits fixed _ new fits]
  apply exists_congr; intro p
  apply and_congr_right; intro inside
  have within := (box_encloses_exact b entity.bounds (ordered entity)).mp fits p inside
  simpa only [lattice_region positive] using points p within

private def xyz (x y z : Int) (i : Fin 3) : Int := if i.val = 0 then x else if i.val = 1 then y else z

-- Every entity enclosed by the plane agrees, even though the disks differ at (5/2,0,0).
theorem different_plane_sections :
    let old := ball (xyz 0 0 2) 3
    let new := ball (xyz 0 0 3) 4
    let b : BoxCover 3 := fun i => if i.val = 2 then ⟨0,0⟩ else ⟨-(limit : Int),limit⟩
    (∀ e : ClosedShape 3, boxEncloses b e.bounds = true → e.intersects old = e.intersects new) ∧
      ¬old.containsAt 2 (xyz 5 0 0) ∧ new.containsAt 2 (xyz 5 0 0) ∧
      (ball (xyz 3 0 1) 0).intersects old = false ∧ (ball (xyz 3 0 1) 0).intersects new = true := by
  intro old new b
  refine ⟨fun e fits => plane_contacts (by decide) e old new (b := b) (by decide) fits,?_,?_,?_,?_⟩
  · change ¬ (_ ≤ (_ : Nat))
    decide
  · change _ ≤ (_ : Nat)
    decide
  · decide
  · decide

end Locus.ClosedShape
