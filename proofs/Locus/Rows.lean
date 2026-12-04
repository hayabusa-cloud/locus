import Locus.Profile
import Locus.Visits

namespace Locus

namespace ClosedShape

abbrev geometry (d : Nat) : Geometry (ClosedShape d) := ⟨d,bounds,isBox⟩

private theorem segment_points (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered)
    (axis : segmentAxis b = some i) (old new : ClosedShape d) :
    (geometry d).regionViable old new b = false ↔
      ∀ p, b.Contains p → (old.Lattice p ↔ new.Lattice p) := by
  simp only [← lattice_region positive]
  by_cases boxes : old.isBox = true ∧ new.isBox = true
  · simp [Geometry.regionViable,geometry,boxes.1,boxes.2,regionContains,
      sameClip_exact hb (ordered old) (ordered new),box_clip_exact]
  · have tags : (old.isBox && new.isBox) = false := by cases a : old.isBox <;> cases z : new.isBox <;> simp_all
    simpa [Geometry.regionViable,geometry,tags,axis] using
      line_slice_equal hb (segment_axis_sound axis).1 old.isBox new.isBox old.bounds new.bounds

-- On an admitted segment the actual branch test skips exactly the universally silent moves.
theorem segment_pruning (positive : 0 < d) {b : BoxCover d} (hb : b.Ordered) (admitted : b.Admitted)
    (axis : segmentAxis b = some i) (old new : ClosedShape d) :
    (geometry d).regionViable old new b = false ↔ ∀ e : ClosedShape d, e.Admissible →
      boxEncloses b e.bounds = true → e.intersects old = e.intersects new := by
  obtain ⟨j,fixed⟩ := (segment_axis_sound axis).2
  rw [segment_points positive hb axis,← flat_exact b fixed]
  exact ⟨fun h p _ inside => h p inside,fun h p inside => h p
    (fun j => ⟨Int.le_trans (admitted j).1 (inside j).1,Int.le_trans (inside j).2 (admitted j).2⟩) inside⟩

theorem query_branch_complete (positive : 0 < d) (shape : E → ClosedShape d) (tree : Tree E)
    {e : E} (leaf : e ∈ tree.leaves) {q : ClosedShape d} (hit : (shape e).intersects q = true) :
    (tree.cover (fun x => (shape x).bounds)).any (touches q.isBox q.bounds) = true := by
  obtain ⟨b, cover, hb, inside⟩ := leaf_extent (fun x => (shape x).bounds) tree leaf (ordered (shape e))
  obtain ⟨k, pos, p, entity, region⟩ := (intersects_exact positive (shape e) q).mp hit
  rw [cover]
  exact (region_box_hits q.isBox (ordered q) hb).mpr
    ⟨k, pos, p, inside k p (confined positive (shape e) k p entity), region⟩

-- A snapshot copies the matching entry. Watch activation projects the same visits onto IDs.
theorem query_visit_rows (positive : 0 < d) (shape : E → ClosedShape d) (tree : Tree E)
    (q : ClosedShape d) (emit : E → R) :
    let row := fun e => if (shape e).intersects q then some (emit e) else none
    (tree.visits (fun e => (shape e).bounds) (touches q.isBox q.bounds) row).filterMap id =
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
    (tree.visits bounds (touches q.isBox q.bounds) row).length ≤
      (tree.visits bounds (fun b => overlapsBox b q.bounds) row).length := by
  apply tree_visits_mono_on
  intro t b cover touch
  have hb := tree_cover_ordered (fun e => (shape e).bounds) (fun e => ordered (shape e)) t cover
  have witness := (region_box_hits q.isBox (ordered q) hb).mp touch
  have hit := (intersects_exact positive (box b hb) q).mpr witness
  exact (overlapsBox_exact ..).mpr (hit_overlaps positive hit)

private theorem region_branch (positive : 0 < d) (tree : Tree (E × ClosedShape d))
    {entry : E × ClosedShape d} (leaf : entry ∈ tree.leaves) (old q : ClosedShape d)
    (changed : entry.2.intersects old ≠ entry.2.intersects q) :
    (tree.cover (fun a => a.2.bounds)).any ((geometry d).regionViable old q) = true := by
  obtain ⟨b,cover,hb,inside⟩ := leaf_extent (fun a : E × ClosedShape d => a.2.bounds) tree leaf (ordered entry.2)
  rw [cover]
  change (geometry d).regionViable old q b = true
  apply Classical.byContradiction
  intro skip
  have within (k p) (hit : entry.2.containsAt k p) := inside k p (confined positive entry.2 k p hit)
  have equalHits : entry.2.intersects old = true ↔ entry.2.intersects q = true := by
    cases line : segmentAxis b with
    | some i =>
      have points := (segment_points positive hb line old q).mp (by simpa using skip)
      obtain ⟨_,fixed⟩ := (segment_axis_sound line).2
      have contained {p} (pt : entry.2.bounds.Contains p) : b.Contains p :=
        tree_encloses (fun a : E × ClosedShape d => a.2.bounds) tree cover leaf pt
      have fits := (box_encloses_exact b entry.2.bounds (ordered entry.2)).mpr (fun _ h => contained h)
      rw [flat_entity_hits fixed _ old fits,flat_entity_hits fixed _ q fits]
      exact exists_congr (fun p => and_congr_right (fun pt => points p (contained pt)))
    | none =>
      rw [intersects_exact positive,intersects_exact positive]
      by_cases boxes : old.isBox = true ∧ q.isBox = true
      · have same := (sameClip_exact hb (ordered old) (ordered q)).mp
            (by simpa [Geometry.regionViable,geometry,boxes.1,boxes.2] using skip)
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
          simpa [Geometry.regionViable,geometry,tags,line] using skip
        exact uniform_region_hits (ordered old) (ordered q) hb quiet.2 quiet.1 _ within
  cases a : entry.2.intersects old <;> cases z : entry.2.intersects q <;> simp_all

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
        apply region_branch positive (.branch l r) leaf
        intro equal
        simp [transition,equal] at emitted
    · simp [spatialVisits,spatialRows,spatialCandidates,same,changes]
  | entity e shape => rfl
  | close who => by_cases same : who = w <;> simp [spatialVisits,spatialRows,spatialCandidates,changes,same]
  | «seal» => rfl

end Locus
