import Locus.Equality
import Locus.Visits

namespace Locus

namespace ClosedShape

-- Go dispatches queries and region moves on the stored radius. A point and
-- its singleton box both take the box branch, including on a silent visit.
abbrev geometry (d : Nat) : Geometry (ClosedShape d) := ⟨d,bounds,fun s => s.fields.2 == 0⟩

private abbrev rawGeometry (d : Nat) : Geometry (ClosedShape d) := ⟨d,bounds,isBox⟩

private theorem region_canonical (old next : ClosedShape d) :
    (geometry d).regionViable old next = (rawGeometry d).regionViable old.canonical next.canonical := by
  funext b
  cases line : segmentAxis b <;>
    simp [Geometry.regionViable,geometry,rawGeometry,canonical_bounds,canonical_isBox,line]

private theorem segment_points (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered)
    (axis : segmentAxis b = some i) (old new : ClosedShape d) :
    (rawGeometry d).regionViable old new b = false ↔
      ∀ p, b.Contains p → (old.Lattice p ↔ new.Lattice p) := by
  simp only [← lattice_region positive]
  by_cases boxes : old.isBox = true ∧ new.isBox = true
  · simp [Geometry.regionViable,rawGeometry,boxes.1,boxes.2,regionContains,
      sameClip_exact hb (ordered old) (ordered new),box_clip_exact]
  · have tags : (old.isBox && new.isBox) = false := by cases a : old.isBox <;> cases z : new.isBox <;> simp_all
    simpa [Geometry.regionViable,rawGeometry,tags,axis] using
      line_slice_equal hb (segment_axis_sound axis).1 old.isBox new.isBox old.bounds new.bounds

-- On an admitted segment the actual branch test skips exactly the universally silent moves.
theorem segment_pruning (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered) (admitted : b.Admitted)
    (axis : segmentAxis b = some i) (old new : ClosedShape d) :
    (geometry d).regionViable old new b = false ↔ ∀ e : ClosedShape d, e.Admissible →
      boxEncloses b e.bounds = true → e.intersects old = e.intersects new := by
  have skipped (a z : ClosedShape d) :
      (rawGeometry d).regionViable a z b = false ↔ ∀ e : ClosedShape d, e.Admissible →
        boxEncloses b e.bounds = true → e.intersects a = e.intersects z := by
    obtain ⟨j,fixed⟩ := (segment_axis_sound axis).2
    rw [segment_points positive hb axis,← thin_exact (i := j) b (by omega)]
    exact ⟨fun h p _ inside => h p inside,fun h p inside => h p
      (fun j => ⟨Int.le_trans (admitted j).1 (inside j).1,Int.le_trans (inside j).2 (admitted j).2⟩) inside⟩
  simpa only [region_canonical,intersects_canonical_right positive] using skipped old.canonical new.canonical

-- A difference on any row of an admitted extent is observable by a legal point entity.
theorem row_pruning (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered) (admitted : b.Admitted)
    (axis : rowAxis b = some i) (old new : ClosedShape d) :
    sameRows old.isBox new.isBox b old.bounds new.bounds = true ↔ ∀ e : ClosedShape d, e.Admissible →
      boxEncloses b e.bounds = true → e.intersects old = e.intersects new := by
  obtain ⟨_,thin⟩ := (row_axis_sound axis).2
  rw [same_rows_exact hb axis,← thin_exact b thin]
  simp only [lattice_region positive]
  exact ⟨fun h p _ hp => h p hp,fun h p hp => h p
    (fun j => ⟨Int.le_trans (admitted j).1 (hp j).1,Int.le_trans (hp j).2 (admitted j).2⟩) hp⟩

private theorem query_hits_box (positive : 0 < d) (q : ClosedShape d) {b : BoxCover d} (hb : b.Ordered) :
    touches ((geometry d).isBox q) q.bounds b = true ↔ (box b hb).intersects q = true := by
  calc
    _ ↔ touches q.canonical.isBox q.canonical.bounds b = true := by rw [canonical_isBox,canonical_bounds]
    _ ↔ (box b hb).intersects q.canonical = true :=
      (region_box_hits q.canonical.isBox (ordered q.canonical) hb).trans (intersects_exact positive (box b hb) q.canonical).symm
    _ ↔ _ := by rw [intersects_canonical_right positive]

theorem query_branch_complete (positive : 0 < d) (shape : E → ClosedShape d) (tree : Tree E)
    {e : E} (leaf : e ∈ tree.leaves) {q : ClosedShape d} (hit : (shape e).intersects q = true) :
    (tree.cover (fun x => (shape x).bounds)).any (touches ((geometry d).isBox q) q.bounds) = true := by
  obtain ⟨b, cover, hb, inside⟩ := leaf_extent (fun x => (shape x).bounds) tree leaf (ordered (shape e))
  obtain ⟨k, pos, p, entity, region⟩ := (intersects_exact positive (shape e) q).mp hit
  rw [cover]
  apply (query_hits_box positive q hb).mpr
  exact (intersects_exact positive (box b hb) q).mpr
    ⟨k, pos, p, inside k p (confined positive (shape e) k p entity), region⟩

-- A snapshot copies the matching entry. Watch activation projects the same visits onto IDs.
theorem query_visit_rows (positive : 0 < d) (shape : E → ClosedShape d) (tree : Tree E)
    (q : ClosedShape d) (emit : E → R) :
    let row := fun e => if (shape e).intersects q then some (emit e) else none
    (tree.visits (fun e => (shape e).bounds) (touches ((geometry d).isBox q) q.bounds) row).filterMap id =
      tree.leaves.filterMap row := by
  apply tree_visit_rows
  intro l r e leaf emitted
  by_cases hit : (shape e).intersects q = true
  · exact query_branch_complete positive shape (.branch l r) leaf hit
  · simp [hit] at emitted

-- Comparing the very same tree and leaf actions isolates the cost in node visits.
theorem query_visits_le_bounds (positive : 0 < d) (shape : E → ClosedShape d) (tree : Tree E)
    (q : ClosedShape d) (row : E → Option R) :
    let bounds := fun e => (shape e).bounds
    (tree.visits bounds (touches ((geometry d).isBox q) q.bounds) row).length ≤
      (tree.visits bounds (fun b => overlapsBox b q.bounds) row).length := by
  apply tree_visits_mono_on
  intro t b cover touch
  have hb := tree_cover_ordered (fun e => (shape e).bounds) (fun e => ordered (shape e)) t cover
  have hit := (query_hits_box positive q hb).mp touch
  exact (overlapsBox_exact ..).mpr (hit_overlaps positive hit)

private theorem region_branch (positive : 0 < d) (tree : Tree (E × ClosedShape d))
    {entry : E × ClosedShape d} (leaf : entry ∈ tree.leaves) (old q : ClosedShape d)
    (changed : entry.2.intersects old ≠ entry.2.intersects q) :
    (tree.cover (fun a => a.2.bounds)).any ((rawGeometry d).regionViable old q) = true := by
  obtain ⟨b,cover,hb,inside⟩ := leaf_extent (fun a : E × ClosedShape d => a.2.bounds) tree leaf (ordered entry.2)
  rw [cover]
  change (rawGeometry d).regionViable old q b = true
  apply Classical.byContradiction
  intro skip
  have within (k p) (hit : entry.2.containsAt k p) := inside k p (confined positive entry.2 k p hit)
  have contained {p} (pt : entry.2.bounds.Contains p) : b.Contains p :=
    tree_encloses (fun a : E × ClosedShape d => a.2.bounds) tree cover leaf pt
  have fits := (box_encloses_exact b entry.2.bounds (ordered entry.2)).mpr (fun _ h => contained h)
  have equalHits : entry.2.intersects old = true ↔ entry.2.intersects q = true := by
    cases line : segmentAxis b with
    | some i =>
      obtain ⟨j,fixed⟩ := (segment_axis_sound line).2
      have points := (segment_points positive hb line old q).mp (by simpa using skip)
      exact Bool.eq_iff_iff.mp (thin_contacts (i := j) (by omega) _ _ _ fits (fun p pt => points p (contained pt)))
    | none =>
      by_cases disks : Plane.sameSlab old.isBox q.isBox b old.bounds q.bounds = true
      · exact Bool.eq_iff_iff.mp (slab_contacts positive entry.2 old q disks fits)
      by_cases rows : sameRows old.isBox q.isBox b old.bounds q.bounds = true
      · cases axis : rowAxis b with
        | none => simp [sameRows,axis] at rows
        | some i =>
          obtain ⟨j,thin⟩ := (row_axis_sound axis).2
          have points := (same_rows_exact hb axis ..).mp rows
          apply Bool.eq_iff_iff.mp (thin_contacts thin _ _ _ fits ?_)
          exact fun p pt => by simpa only [lattice_region positive] using points p (contained pt)
      rw [intersects_exact positive,intersects_exact positive]
      by_cases boxes : old.isBox = true ∧ q.isBox = true
      · have same := (sameClip_exact hb (ordered old) (ordered q)).mp
            (by simpa [Geometry.regionViable,rawGeometry,boxes.1,boxes.2] using skip)
        apply exists_congr; intro k
        apply and_congr_right; intro pos
        apply exists_congr; intro p
        apply and_congr_right; intro pt
        have clip : (scaleBox k b).clip (scaleBox k old.bounds) = (scaleBox k b).clip (scaleBox k q.bounds) := by
          rw [scaled_clip _ _ pos,scaled_clip _ _ pos,same]
        simpa only [containsAt,boxes.1,boxes.2,regionAt,ite_true] using
          (box_clip_exact ..).mp clip p (within k p pt)
      · have tags : (old.isBox && q.isBox) = false := by cases a : old.isBox <;> cases z : q.isBox <;> simp_all
        have quiet : coverage old.isBox old.bounds b ≠ .mixed ∧
            coverage old.isBox old.bounds b = coverage q.isBox q.bounds b := by
          by_cases mixed : coverage old.isBox old.bounds b = .mixed
          · simp [Geometry.regionViable,rawGeometry,tags,line,mixed,disks,rows] at skip
          · exact ⟨mixed,by simpa [Geometry.regionViable,rawGeometry,tags,line,mixed] using skip⟩
        exact uniform_region_hits (ordered old) (ordered q) hb quiet.2 quiet.1 _ within
  cases a : entry.2.intersects old <;> cases z : entry.2.intersects q <;> simp_all

private theorem hits_fields (positive : 0 < d) {a b : ClosedShape d} (same : a.fields = b.fields)
    (s : ClosedShape d) : s.intersects a = s.intersects b := by
  rw [← intersects_canonical_right positive s a, ← intersects_canonical_right positive s b,
    (fields_iff_canonical a b).mp same]

-- Substituting equal region fields preserves the complete list, including
-- every empty visit on which a bounded read can pause.
theorem region_visits_fields [DecidableEq E] [DecidableEq W] (positive : 0 < d) (w : W)
    (f g : Indexed E W (ClosedShape d)) {q r : ClosedShape d}
    (tree : f.tree h = g.tree k) (before : (f.state.regions w).fields = (g.state.regions w).fields)
    (after : q.fields = r.fields) :
    spatialVisits (geometry d) h intersects w f (.region w q) =
      spatialVisits (geometry d) k intersects w g (.region w r) := by
  simp only [spatialVisits,ite_true,tree,region_canonical,(fields_iff_canonical ..).mp before,
    (fields_iff_canonical ..).mp after,hits_fields positive before,hits_fields positive after]

theorem activation_visits_fields [DecidableEq E] [DecidableEq W] (positive : 0 < d) (w : W)
    (f : Indexed E W (ClosedShape d)) {q r : ClosedShape d} (same : q.fields = r.fields) :
    spatialVisits (geometry d) height intersects w f (.activate w q) =
      spatialVisits (geometry d) height intersects w f (.activate w r) := by
  have extent := congrArg bounds ((fields_iff_canonical q r).mp same)
  simp only [canonical_bounds] at extent
  simp only [spatialVisits,ite_true,geometry,same,extent,hits_fields positive same]

end ClosedShape

-- The row specification iterates over IDs; the physical leaves carry both the ID and its shape.
private theorem activation_entries (ids : List E) (get : E → Option S) (hit : S → Bool) :
    (ids.filterMap (fun e => (get e).map (e,·))).filterMap
      (fun entry => if hit entry.2 then some (Event.mk entry.1 true) else none) =
    (ids.filter (fun e => (get e).any hit)).map (⟨·,true⟩) := by
  induction ids with
  | nil => rfl
  | cons e tail ih =>
    cases found : get e with
    | none => simpa [found] using ih
    | some s => cases h : hit s <;> simp [found,h,ih]

private theorem region_entries (ids : List E) (get : E → Option S) (old new : S → Bool) :
    (ids.filterMap (fun e => (get e).map (e,·))).filterMap
      (fun entry => transition entry.1 (fun _ => old entry.2) (fun _ => new entry.2)) =
    changes (ids.filter (fun e => (get e).any old || (get e).any new))
      (fun e => (get e).any old) (fun e => (get e).any new) := by
  induction ids with
  | nil => rfl
  | cons e tail ih =>
    cases found : get e with
    | none => simpa [found] using ih
    | some s =>
      cases a : old s <;> cases z : new s <;> simpa [found,a,z,changes_cons,transition] using ih

private theorem member_any (state : Spatial E W S) (hit : S → S → Bool) (w : W) :
    state.member hit w = fun e => (state.entities e).any (fun s => hit s (state.regions w)) := by
  funext e
  cases found : state.entities e <;> simp [Spatial.member,found]

-- Erasing silent visits preserves both the events and their order for every operation.
open ClosedShape in
theorem spatial_visit_rows [DecidableEq E] [DecidableEq W] (positive : 0 < d) (w : W)
    (f : Indexed E W (ClosedShape d)) (op : SpatialOp E W (ClosedShape d)) (fits : f.rows.length ≤ 2^height) :
    (spatialVisits (ClosedShape.geometry d) height ClosedShape.intersects w f op).filterMap id =
      spatialRows ClosedShape.intersects w f op := by
  cases op with
  | activate who q =>
    by_cases same : who = w
    · subst who
      simp only [spatialVisits,↓reduceIte,geometry]
      rw [query_visit_rows positive (fun entry : E × ClosedShape d => entry.2) (f.tree height) q
        (fun entry => Event.mk entry.1 true), indexed_tree_entries f fits,
        activation_entries f.rows f.state.entities (fun s => s.intersects q)]
      simp [spatialRows,spatialApply,member_any]
    · simp [spatialVisits,spatialRows,same]
  | region who q =>
    by_cases same : who = w
    · subst who
      simp only [spatialVisits,↓reduceIte]
      rw [tree_visit_rows, indexed_tree_entries f fits,
        region_entries f.rows f.state.entities (fun s => s.intersects (f.state.regions w)) (fun s => s.intersects q)]
      · simp [spatialRows,spatialCandidates,member_any,spatialApply]
      · intro l r ⟨e,s⟩ leaf emitted
        rw [region_canonical]
        apply region_branch positive (.branch l r) leaf
        simp only [intersects_canonical_right positive]
        intro equal
        simp [transition,equal] at emitted
    · simp [spatialVisits,spatialRows,spatialCandidates,same,changes]
  | entity e shape => rfl
  | close who => by_cases same : who = w <;> simp [spatialVisits,spatialRows,spatialCandidates,changes,same]
  | «seal» => rfl

end Locus
