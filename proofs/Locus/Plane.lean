import Locus.Disk
import Locus.Profile
import Locus.Slice

namespace Locus.Plane

def reach (q : BoxCover d) (axis : Fin d) (height : Int) : Int :=
  (square (extentRadius q) : Int) - square ((centerOf q axis) - height).natAbs

-- The remaining two axes are the coordinates of the disk center in the plane.
def sameDisk (oldBox newBox : Bool) (b old new : BoxCover d) : Bool :=
  !oldBox && !newBox && ((List.finRange d).find? (fun i => (b i).lo == (b i).hi)).any fun i =>
    match (List.finRange d).erase i with
    | [j,k] => centerOf old j == centerOf new j && centerOf old k == centerOf new k &&
        Disk.level (reach old i (b i).lo) == Disk.level (reach new i (b i).lo)
    | _ => false

private theorem section_point {b : BoxCover d} {i j k : Fin d}
    (axes : (List.finRange d).erase i = [j,k]) (fixed : (b i).lo = (b i).hi)
    {p : Fin d → Int} (inside : b.Contains p) (q : BoxCover d) :
    regionContains false q p ↔
      ((square (centerOf q j - p j).natAbs + square (centerOf q k - p k).natAbs : Nat) : Int) ≤
        Disk.level (reach q i (b i).lo) := by
  let f := fun axis => square (centerOf q axis - p axis).natAbs
  have order := ((List.perm_cons_erase (List.mem_finRange i)).map f).sum_nat
  rw [axes] at order
  have place : p i = (b i).lo := by have := inside i; unfold Interval.contains at this; omega
  change ((List.finRange d).map f).sum ≤ _ ↔ _
  rw [order]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,f]
  rw [Disk.threshold,reach,place]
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
      rw [section_point axes fixed inside,section_point axes fixed inside,same.1.1,same.1.2,same.2]
    next => contradiction

-- Prefer a fixed plane. Otherwise compare both faces of the first unit-width axis.
def sameSlab (oldBox newBox : Bool) (b old new : BoxCover d) : Bool :=
  let axes := List.finRange d
  sameDisk oldBox newBox b old new ||
    (axes.all (fun i => (b i).lo != (b i).hi) &&
      (axes.find? (fun i => (b i).hi == (b i).lo + 1)).any fun i =>
        let face := fun h => sameDisk oldBox newBox (b.onAxis i ⟨h,h⟩) old new
        face (b i).lo && face (b i).hi)

theorem slab_points {b old new : BoxCover d} (same : sameSlab oldBox newBox b old new = true) :
    ∃ i, (b i).hi ≤ (b i).lo + 1 ∧ ∀ p, b.Contains p →
      (regionContains oldBox old p ↔ regionContains newBox new p) := by
  cases plane : sameDisk oldBox newBox b old new with
  | true =>
    obtain ⟨i,fixed,points⟩ := disk_points plane
    exact ⟨i,by omega,points⟩
  | false =>
    cases found : (List.finRange d).find? (fun i => (b i).hi == (b i).lo + 1) with
    | none => simp [sameSlab,plane,found] at same
    | some i =>
      have width : (b i).hi = (b i).lo + 1 :=
        beq_iff_eq.mp (List.find?_some (p := fun j : Fin d => (b j).hi == (b j).lo + 1) found)
      simp only [sameSlab,plane,Bool.false_or,found,Option.any_some,Bool.and_eq_true] at same
      refine ⟨i,by omega,fun p inside => ?_⟩
      have face := (face_contains i (inside i)).mpr ⟨inside,rfl⟩
      have bounds := inside i
      unfold Interval.contains at bounds
      have side : p i = (b i).lo ∨ p i = (b i).hi := by omega
      have atHeight : sameDisk oldBox newBox (b.onAxis i ⟨p i,p i⟩) old new = true := by
        rcases side with h | h <;> rw [h]
        · exact same.2.1
        · exact same.2.2
      obtain ⟨_,_,points⟩ := disk_points atHeight
      exact points p face

theorem reach_int64 {r h : Nat} (radius : r ≤ limit) (offset : h ≤ 3*limit) :
    -(2^63 : Int) < (square r : Int) - square h ∧ (square r : Int) - square h < 2^63 := by
  have := square_mono radius
  have := square_mono offset
  have : square (3*limit) < 2^63 := by decide
  have : square limit < 2^63 := by decide
  omega

end Locus.Plane

namespace Locus.ClosedShape

theorem slab_contacts (positive : 0 < d) (entity old new : ClosedShape d) {b : BoxCover d}
    (same : Plane.sameSlab old.isBox new.isBox b old.bounds new.bounds = true)
    (fits : boxEncloses b entity.bounds = true) : entity.intersects old = entity.intersects new := by
  obtain ⟨i,thin,points⟩ := Plane.slab_points same
  apply thin_contacts thin entity old new fits
  intro p inside
  have within := (box_encloses_exact b entity.bounds (ordered entity)).mp fits p inside
  simpa only [lattice_region positive] using points p within

theorem plane_contacts (positive : 0 < d) (entity old new : ClosedShape d) {b : BoxCover d}
    (same : Plane.sameDisk old.isBox new.isBox b old.bounds new.bounds = true)
    (fits : boxEncloses b entity.bounds = true) : entity.intersects old = entity.intersects new :=
  slab_contacts positive entity old new (by simp [Plane.sameSlab,same]) fits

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
  refine ⟨fun e fits => plane_contacts (by decide) e old new (b := b) (by decide +kernel) fits,?_,?_,?_,?_⟩
  · change ¬ (_ ≤ (_ : Nat))
    decide
  · change _ ≤ (_ : Nat)
    decide
  · decide
  · decide

-- Both moves increase the squared reach by three and have identical low 57
-- endpoint bits. One admits a boundary point, the other preserves every contact.
theorem native_plane_moves :
    let x : Int := 2^28
    let b : BoxCover 3 := fun i => if i.val = 2 then ⟨0,0⟩ else ⟨-(limit : Int),limit⟩
    let before := ball (xyz 0 0 (x-2)) limit
    let after := ball (xyz 0 0 (2^26)) (7*2^26)
    let edge := ball (xyz x 0 0) 0
    (∀ e : ClosedShape 3, boxEncloses b e.bounds = true → e.intersects before = e.intersects after) ∧
      edge.intersects (ball (xyz 0 0 216994806) 345172913) = false ∧
      edge.intersects (ball (xyz 0 0 0) (2^28)) = true := by
  intro x b before after edge
  exact ⟨fun e fits => plane_contacts (by decide) e before after (b := b) (by decide +kernel) fits,
    by decide +kernel,by decide +kernel⟩

end Locus.ClosedShape
