import Locus.Profile

namespace Locus.ClosedShape

/-- A zero-radius ball and the box at its center have one representation. -/
def canonical : ClosedShape d → ClosedShape d
  | .ball c 0 => .box (ballExtent c 0) (fun i => by simp [ballExtent])
  | s => s

theorem canonical_bounds (s : ClosedShape d) : s.canonical.bounds = s.bounds := by
  cases s with
  | box => rfl
  | ball c r => cases r <;> rfl

theorem canonical_at (positive : 0 < d) (s : ClosedShape d) (k : Nat) (p : Fin d → Int) :
    s.canonical.containsAt k p ↔ s.containsAt k p := by
  cases s with
  | box => rfl
  | ball c r =>
    cases r with
    | succ => rfl
    | zero =>
      change (scaleBox k (ballExtent c 0)).Contains p ↔ regionAt false (ballExtent c 0) k p
      rw [region_at_ball positive]
      simp only [Nat.mul_zero, square]
      constructor
      · intro inside
        have eq : scalePoint k c = p := by
          funext i
          have h := inside i
          simpa [scalePoint, scaleBox, ballExtent, Interval.contains] using Int.le_antisymm h.1 h.2
        simp [eq, distance_self]
      · intro hit
        obtain rfl := distance_zero hit
        intro i
        simp [scalePoint, scaleBox, ballExtent, Interval.contains]

theorem canonical_intersects (positive : 0 < d) (s q : ClosedShape d) :
    s.canonical.intersects q.canonical = s.intersects q := by
  apply Bool.eq_iff_iff.mpr
  simp only [intersects_exact positive, canonical_at positive]

theorem intersects_canonical_right (positive : 0 < d) (s q : ClosedShape d) :
    s.intersects q.canonical = s.intersects q := by
  apply Bool.eq_iff_iff.mpr
  simp only [intersects_exact positive,canonical_at positive]

-- Go stores two endpoints per axis and the radius. Its cached choice of
-- intersection test is determined by whether the endpoints differ.
def fields : ClosedShape d → {b : BoxCover d // b.Ordered} × Nat
  | .box b h => (⟨b, h⟩, 0)
  | .ball c r => (⟨fun i => ⟨c i, c i⟩, fun i => Int.le_refl (c i)⟩, r)

theorem canonical_isBox (s : ClosedShape d) : s.canonical.isBox = (s.fields.2 == 0) := by
  cases s with
  | box => rfl
  | ball c r => cases r <;> rfl

private def fromFields (f : {b : BoxCover d // b.Ordered} × Nat) : ClosedShape d :=
  match f.2 with
  | 0 => .box f.1.val f.1.property
  | r+1 => .ball (fun i => (f.1.val i).lo) (r+1)

theorem fields_iff_canonical (s t : ClosedShape d) : s.fields = t.fields ↔ s.canonical = t.canonical := by
  have singleton (c : Fin d → Int) : ballExtent c 0 = fun i => ⟨c i, c i⟩ := by
    funext i; simp [ballExtent]
  have decode (q : ClosedShape d) : fromFields q.fields = q.canonical := by
    cases q with
    | box => rfl
    | ball c r => cases r with
      | zero => simp [fromFields, fields, canonical, singleton]
      | succ => rfl
  have encode (q : ClosedShape d) : q.canonical.fields = q.fields := by
    cases q with
    | box => rfl
    | ball c r => cases r with
      | zero => simp [fields, canonical, singleton]
      | succ => rfl
  constructor
  · intro eq; rw [← decode s, eq, decode]
  · intro eq; rw [← encode s, eq, encode]

private theorem at_one (positive : 0 < d) (s : ClosedShape d) (p : Fin d → Int) :
    s.containsAt 1 p ↔ s.Lattice p := by
  cases s with
  | box b h => simp [containsAt, isBox, bounds, regionAt, scaleBox, Lattice, BoxCover.Contains, Interval.contains]
  | ball c r =>
    have one : scalePoint 1 c = c := by funext i; simp [scalePoint]
    simp only [containsAt, isBox, bounds, region_at_ball positive, one, Nat.one_mul, Lattice]

private def offset (c : Fin d → Int) (i : Fin d) (v : Int) (j : Fin d) :=
  if j = i then c j + v else c j

private theorem offset_distance (c : Fin d → Int) (i : Fin d) (v : Int) :
    squaredDistance (List.finRange d) c (offset c i v) = square v.natAbs := by
  let f := fun j => square (c j - offset c i v j).natAbs
  have tail : (((List.finRange d).erase i).map f).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    have ne := ((List.nodup_finRange d).mem_erase_iff.mp hj).1
    simp [f, offset, ne, square]
  change ((List.finRange d).map f).sum = _
  rw [((List.perm_cons_erase (List.mem_finRange i)).map f).sum_nat, List.map_cons, List.sum_cons, tail]
  have diff : c i - (c i + v) = -v := by omega
  simp [f, offset, diff]

private theorem endpoints (s : ClosedShape d) (i : Fin d) :
    (∃ p, s.Lattice p ∧ p i = (s.bounds i).lo) ∧
    (∃ p, s.Lattice p ∧ p i = (s.bounds i).hi) := by
  cases s with
  | box b h => exact ⟨⟨fun j => (b j).lo, fun j => ⟨Int.le_refl _, h j⟩, rfl⟩,
                       ⟨fun j => (b j).hi, fun j => ⟨h j, Int.le_refl _⟩, rfl⟩⟩
  | ball c r =>
    exact ⟨⟨offset c i (-r), by simp [Lattice, offset_distance], by simp [offset, bounds, ballExtent, Int.sub_eq_add_neg]⟩,
           ⟨offset c i r, by simp [Lattice, offset_distance], by simp [offset, bounds, ballExtent]⟩⟩

private theorem bounds_of_lattice (positive : 0 < d) (s t : ClosedShape d)
    (same : ∀ p, s.Lattice p ↔ t.Lattice p) : s.bounds = t.bounds := by
  have sides (a b : ClosedShape d) (sub : ∀ p, a.Lattice p → b.Lattice p) (i : Fin d) :
      (b.bounds i).lo ≤ (a.bounds i).lo ∧ (a.bounds i).hi ≤ (b.bounds i).hi := by
    have holds p (hit : a.Lattice p) : b.bounds.Contains p := by
      have h := b.confined positive 1 p ((at_one positive b p).mpr (sub p hit))
      simpa [scaleBox, BoxCover.Contains, Interval.contains] using h
    obtain ⟨⟨p, hp, lo⟩, ⟨q, hq, hi⟩⟩ := endpoints a i
    exact ⟨lo ▸ (holds p hp i).1, hi ▸ (holds q hq i).2⟩
  funext i
  have ab := sides s t (fun p => (same p).mp) i
  have ba := sides t s (fun p => (same p).mpr) i
  have ext (x y : Interval) (lo : x.lo = y.lo) (hi : x.hi = y.hi) : x = y := by
    cases x; cases y; simp_all
  exact ext _ _ (Int.le_antisymm ba.1 ab.1) (Int.le_antisymm ab.2 ba.2)

private theorem radius_at_corner (dims : 2 ≤ d) {r : Nat} (inside : d * square r ≤ square r) : r = 0 := by
  have twice := Nat.le_trans (Nat.mul_le_mul_right (square r) dims) inside
  have zero : r * r = 0 := by simp only [square, Nat.two_mul] at twice; omega
  rcases Nat.mul_eq_zero.mp zero with h | h <;> exact h

-- The upper corner of a ball's extent has squared distance d * r² from its center.
private theorem box_ball (dims : 2 ≤ d) (b : BoxCover d) (h : b.Ordered) (c : Fin d → Int) (r : Nat)
    (extent : b = ballExtent c r) (same : ∀ p, (box b h).Lattice p ↔ (ball c r).Lattice p) :
    (box b h).canonical = (ball c r).canonical := by
  subst b
  let corner := fun i => c i + (r : Int)
  have hit := (same corner).mp (fun i => (show c i - r ≤ c i + r ∧ c i + r ≤ c i + r by omega))
  have dist : squaredDistance (List.finRange d) c corner = d * square r := by
    have diff (i : Fin d) : c i - (c i + r) = -(r : Int) := by omega
    simp [squaredDistance, corner, diff, List.map_const', List.sum_replicate_nat]
  change squaredDistance (List.finRange d) c corner ≤ square r at hit
  rw [dist] at hit
  obtain rfl := radius_at_corner dims hit
  rfl

/-- In at least two dimensions, equality of the normalized shapes is decided by
    their sets of integer points, including positions outside the constructor domain. -/
theorem canonical_iff_lattice (dims : 2 ≤ d) (s t : ClosedShape d) :
    s.canonical = t.canonical ↔ ∀ p, s.Lattice p ↔ t.Lattice p := by
  have positive : 0 < d := by omega
  constructor
  · intro eq p
    rw [← at_one positive s, ← at_one positive t, ← canonical_at positive s, eq, canonical_at positive]
  · intro same
    have extent := bounds_of_lattice positive s t same
    cases s with
    | box a ha =>
      cases t with
      | box b hb => change a = b at extent; cases extent; rfl
      | ball c r => exact box_ball dims a ha c r extent same
    | ball c r =>
      cases t with
      | box b hb => exact (box_ball dims b hb c r extent.symm (fun p => (same p).symm)).symm
      | ball e n =>
        have centers : c = e := by simpa [bounds, extent_center positive] using congrArg centerOf extent
        have radii : r = n := by simpa [bounds, extent_radius positive] using congrArg extentRadius extent
        cases centers; cases radii; rfl

theorem canonical_iff_region (dims : 2 ≤ d) (s t : ClosedShape d) :
    s.canonical = t.canonical ↔ ∀ k > 0, ∀ p, s.containsAt k p ↔ t.containsAt k p := by
  have positive : 0 < d := by omega
  constructor
  · intro eq k _ p
    rw [← canonical_at positive s, eq, canonical_at positive]
  · intro same
    exact (canonical_iff_lattice dims s t).mpr (fun p =>
      (at_one positive s p).symm.trans ((same 1 (by decide) p).trans (at_one positive t p)))

private theorem legal_in_box {b : BoxCover d} (admitted : b.Admitted) (h : b.Contains p) :
    LegalCenter p := fun i => ⟨Int.le_trans (admitted i).1 (h i).1, Int.le_trans (h i).2 (admitted i).2⟩

private theorem ball_projects (positive : 0 < d) (c : Fin d → Int) (r : Nat) (i : Fin d)
    (center : LegalCenter c) {x : Int} (legal : -(limit : Int) ≤ x ∧ x ≤ limit) :
    (∃ p, LegalCenter p ∧ (ball c r).Lattice p ∧ p i = x) ↔ c i - r ≤ x ∧ x ≤ c i + r := by
  constructor
  · rintro ⟨p, _, hit, rfl⟩
    have h := (ball c r).confined positive 1 p ((at_one positive _ _).mpr hit) i
    simpa [scaleBox, bounds, ballExtent, Interval.contains] using h
  · intro inside
    let p := offset c i (x - c i)
    have exactAxis : p i = x := by simp [p, offset]; omega
    refine ⟨p, ?_, ?_, exactAxis⟩
    · intro j
      by_cases eq : j = i
      · simpa [eq, exactAxis] using legal
      · simpa [p, offset, eq] using center j
    · apply Nat.le_trans (Nat.le_of_eq (offset_distance ..)) (square_mono ?_)
      rcases Int.le_total 0 (x - c i) with pos | neg
      · have := Int.natAbs_of_nonneg pos; omega
      · have := Int.ofNat_natAbs_of_nonpos neg; omega

-- Equal projections on the legal interval have a common uncut endpoint.
-- A radius no greater than the coordinate limit cannot extend beyond both ends.
private theorem common_tip {a b : Int} {r s : Nat}
    (ha : -(limit : Int) ≤ a ∧ a ≤ limit) (hb : -(limit : Int) ≤ b ∧ b ≤ limit)
    (hr : r ≤ limit) (hs : s ≤ limit)
    (same : ∀ x, (-(limit : Int) ≤ x ∧ x ≤ limit) →
      ((a - r ≤ x ∧ x ≤ a + r) ↔ (b - s ≤ x ∧ x ≤ b + s))) :
    ∃ x, (-(limit : Int) ≤ x ∧ x ≤ limit) ∧
      ((x = a - r ∧ x = b - s) ∨ (x = a + r ∧ x = b + s)) := by
  have leftA := (same (max (-(limit : Int)) (a-r)) (by omega)).mp (by omega)
  have leftB := (same (max (-(limit : Int)) (b-s)) (by omega)).mpr (by omega)
  have rightA := (same (min (limit : Int) (a+r)) (by omega)).mp (by omega)
  have rightB := (same (min (limit : Int) (b+s)) (by omega)).mpr (by omega)
  by_cases lo : -(limit : Int) < a - r
  · exact ⟨a-r, by omega, Or.inl ⟨rfl, by omega⟩⟩
  · by_cases hi : a + r < (limit : Int)
    · exact ⟨a+r, by omega, Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨a-r, by omega, Or.inl ⟨rfl, by omega⟩⟩

private theorem tip_unique {c p : Fin d → Int} {r : Nat} (i j : Fin d) (different : j ≠ i)
    (hit : (ball c r).Lattice p) (atTip : p i = c i - r ∨ p i = c i + r) : p j = c j := by
  let f := fun n => square (c n - p n).natAbs
  have term : f i = square r := by
    rcases atTip with h | h
    · have eq : c i - p i = r := by omega
      simp [f, eq]
    · have eq : c i - p i = -(r : Int) := by omega
      simp [f, eq]
  change ((List.finRange d).map f).sum ≤ square r at hit
  rw [((List.perm_cons_erase (List.mem_finRange i)).map f).sum_nat, List.map_cons, List.sum_cons, term] at hit
  have zero : (((List.finRange d).erase i).map f).sum = 0 := by omega
  have mem := (List.nodup_finRange d).mem_erase_iff.mpr ⟨different, List.mem_finRange j⟩
  have sq := List.sum_eq_zero_iff_forall_eq_nat.mp zero (f j) (List.mem_map_of_mem mem)
  have mag : (c j - p j).natAbs = 0 := by
    change (c j - p j).natAbs * (c j - p j).natAbs = 0 at sq
    rcases Nat.mul_eq_zero.mp sq with h | h <;> exact h
  have := Int.natAbs_eq_zero.mp mag
  omega

private theorem legal_balls (dims : 2 ≤ d) (c e : Fin d → Int) (r s : Nat)
    (hc : (ball c r).Admissible) (he : (ball e s).Admissible)
    (same : ∀ p, LegalCenter p → ((ball c r).Lattice p ↔ (ball e s).Lattice p)) :
    c = e ∧ r = s := by
  have pos : 0 < d := by omega
  have tip (i : Fin d) := common_tip (ha := hc.1 i) (hb := he.1 i) hc.2 he.2 (fun x legal => by
    rw [← ball_projects pos c r i hc.1 legal, ← ball_projects pos e s i he.1 legal]
    exact ⟨fun ⟨p, h, hit, atX⟩ => ⟨p, h, (same p h).mp hit, atX⟩,
           fun ⟨p, h, hit, atX⟩ => ⟨p, h, (same p h).mpr hit, atX⟩⟩)
  have centers : c = e := by
    funext j
    let i : Fin d := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ne : j ≠ i := by
      intro eq
      have h := congrArg Fin.val eq
      by_cases zero : j.val = 0 <;> simp [i, zero] at h
    obtain ⟨x, legal, side⟩ := tip i
    obtain ⟨p, hp, hit, hx⟩ := (ball_projects pos c r i hc.1 legal).mpr (by rcases side with h | h <;> omega)
    have first := tip_unique i j ne hit (by rcases side with h | h <;> omega)
    have second := tip_unique i j ne ((same p hp).mp hit) (by rcases side with h | h <;> omega)
    exact first.symm.trans second
  refine ⟨centers, ?_⟩
  subst e
  obtain ⟨_, _, side⟩ := tip ⟨0, pos⟩
  rcases side with h | h <;> omega

private theorem legal_box_ball (dims : 2 ≤ d) (b : BoxCover d) (h : b.Ordered) (c : Fin d → Int) (r : Nat)
    (boxOK : b.Admitted) (ballOK : (ball c r).Admissible)
    (same : ∀ p, LegalCenter p → ((box b h).Lattice p ↔ (ball c r).Lattice p)) :
    (box b h).canonical = (ball c r).canonical := by
  let delta := fun i => if c i < 0 then (r : Int) else -(r : Int)
  let corner := fun i => c i + delta i
  have legal : LegalCenter corner := by
    intro i
    have := ballOK.1 i
    have := ballOK.2
    dsimp [corner, delta]
    split <;> omega
  have inBox : b.Contains corner := by
    intro i
    obtain ⟨p, hp, hit, atCorner⟩ :=
      (ball_projects (by omega) c r i ballOK.1 (legal i)).mpr (by dsimp [corner, delta]; split <;> omega)
    exact atCorner ▸ ((same p hp).mpr hit i)
  have hit := (same corner legal).mp inBox
  change squaredDistance (List.finRange d) c corner ≤ square r at hit
  have term (i : Fin d) : (c i - corner i).natAbs = r := by
    have diff : c i - corner i = -delta i := by dsimp [corner]; omega
    rw [diff, Int.natAbs_neg]
    dsimp [delta]; split <;> simp
  simp [squaredDistance, term, List.map_const', List.sum_replicate_nat] at hit
  obtain rfl := radius_at_corner dims hit
  apply (canonical_iff_lattice dims _ _).mpr
  intro p
  constructor
  · intro inside; exact (same p (legal_in_box boxOK inside)).mp inside
  · intro inside
    obtain rfl := distance_zero inside
    exact (same _ ballOK.1).mpr inside

/-- Every two distinct native shapes can be distinguished by a legal point query. -/
theorem canonical_iff_legal_points (dims : 2 ≤ d) (s t : ClosedShape d)
    (hs : s.Admissible) (ht : t.Admissible) :
    s.canonical = t.canonical ↔ ∀ p, LegalCenter p → (ball p 0).intersects s = (ball p 0).intersects t := by
  constructor
  · intro eq p _
    exact Bool.eq_iff_iff.mpr ((point_hits p s).trans (((canonical_iff_lattice dims s t).mp eq p).trans (point_hits p t).symm))
  · intro same
    have data (p) (h : LegalCenter p) : s.Lattice p ↔ t.Lattice p := by
      rw [← point_hits, ← point_hits, same p h]
    cases s with
    | box a ha =>
      cases t with
      | box b hb => exact (canonical_iff_lattice dims _ _).mpr (fun p =>
          ⟨fun hit => (data p (legal_in_box hs hit)).mp hit, fun hit => (data p (legal_in_box ht hit)).mpr hit⟩)
      | ball c r => exact legal_box_ball dims a ha c r hs ht data
    | ball c r =>
      cases t with
      | box b hb => exact (legal_box_ball dims b hb c r ht hs (fun p h => (data p h).symm)).symm
      | ball e n =>
        obtain ⟨rfl, rfl⟩ := legal_balls dims c e r n hs ht data
        rfl

theorem fields_iff_legal_points (dims : 2 ≤ d) (s t : ClosedShape d) (hs : s.Admissible) (ht : t.Admissible) :
    s.fields = t.fields ↔ ∀ p, LegalCenter p → (ball p 0).intersects s = (ball p 0).intersects t :=
  (fields_iff_canonical s t).trans (canonical_iff_legal_points dims s t hs ht)

end Locus.ClosedShape
