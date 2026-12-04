import Locus.Census

namespace Locus

-- One optional row per traversal visit. Silent visits include internal nodes,
-- pruned subtrees and empty padding. Only the prefix consumed by a read is returned.
structure Cursor (Row : Type) where
  returned : List Row
  remaining : List (Option Row)

def Cursor.rows (c : Cursor Row) := c.returned ++ c.remaining.filterMap id
def Cursor.start (visits : List (Option Row)) : Cursor Row := ⟨[],visits⟩
def Cursor.consume (c : Cursor Row) (visits tail : List (Option Row)) : Cursor Row :=
  ⟨c.returned ++ visits.filterMap id,tail⟩

theorem cursor_partition (c : Cursor Row) (split : c.remaining = visits ++ tail) :
    (c.consume visits tail).rows = c.rows := by
  simp [Cursor.rows,Cursor.consume,split,List.filterMap_append,List.append_assoc]

abbrev Cursors (Watch Row : Type) := Watch → Nat → Cursor Row

def issue (book : Cursors Watch Row) (version : Nat) (visits : Watch → List (Option Row)) :
    Cursors Watch Row := fun w v => if v = version then .start (visits w) else book w v

def consume [DecidableEq Watch] (book : Cursors Watch Row) (watch : Watch) (version : Nat)
    (visits tail : List (Option Row)) : Cursors Watch Row :=
  set book watch (set (book watch) version ((book watch version).consume visits tail))

-- The activation frame is read by Initial. Later frames are decoded by Read.
-- Initial rows use the same membership bit, tagged by the activation version.
def spatialRows [DecidableEq Entity] [DecidableEq Watch] (hit : Shape → Shape → Bool)
    (w : Watch) (f : Indexed Entity Watch Shape) (op : SpatialOp Entity Watch Shape) : List (Event Entity) :=
  match op with
  | .activate who shape =>
    if who = w then (f.rows.filter ((spatialApply f.state (.activate who shape)).member hit w)).map (⟨·,true⟩)
    else []
  | _ => changes (spatialCandidates hit f.state f.rows w op)
      (f.state.member hit w) ((spatialApply f.state op).member hit w)

theorem spatial_initial_rows [DecidableEq Entity] [DecidableEq Watch]
    (hit : Shape → Shape → Bool) (w : Watch) (f : Indexed Entity Watch Shape) (q : Shape) :
    spatialRows hit w f (.activate w q) =
      (f.rows.filter ((spatialApply f.state (.activate w q)).member hit w)).map (⟨·,true⟩) := by
  simp [spatialRows]

theorem spatial_rows_reconstruct [DecidableEq Entity] [DecidableEq Watch]
    (hit : Shape → Shape → Bool) (w : Watch) (f : Indexed Entity Watch Shape)
    (op : SpatialOp Entity Watch Shape) (valid : f.Valid)
    (later : ∀ q, op ≠ .activate w q) :
    deliver (f.state.member hit w) (spatialRows hit w f op) = (spatialApply f.state op).member hit w := by
  cases op with
  | activate who q =>
    have different : who ≠ w := by rintro rfl; exact later q rfl
    have other := Ne.symm different
    funext e
    simp [spatialRows,different,deliver,Spatial.member,spatialApply,Locus.set,other]
  | entity | region | close | «seal» => exact spatial_group_reconstructs hit f.state f.rows w _ valid

-- One label per actual tree visit. The result of a positive-budget prefix
-- includes the silent work that a list of returned rows alone would forget.
inductive WalkTrace (bounds : Entity → BoxCover d) (hit : Entity → Bool) (q : BoxCover d) :
    List (Tree Entity) → List (Option Entity) → List (Tree Entity) → Prop
  | refl (work) : WalkTrace bounds hit q work [] work
  | next (row : Option Entity) (step : Walk bounds hit q before row.toList middle)
      (rest : WalkTrace bounds hit q middle visits after) :
      WalkTrace bounds hit q before (row::visits) after

theorem WalkTrace.run (trace : WalkTrace bounds hit q before visits after) :
    WalkRun bounds hit q before visits.length (visits.filterMap id) after := by
  induction trace with
  | refl => exact .refl _
  | next row step _ ih =>
    have joined := WalkRun.next step ih
    cases row <;> exact joined

theorem trace_rows (tree : Tree Entity) (trace : WalkTrace bounds hit q [tree] visits [])
    (covered : ∀ e, hit e = true → (bounds e).overlaps q) :
    visits.filterMap id = tree.leaves.filter hit :=
  (streamed_query_exact bounds hit q covered tree trace.run).1

def tagVisits (f : α → β) (visits : List (Option α)) := visits.map (Option.map f)

theorem tag_visits_rows (f : α → β) (visits : List (Option α)) :
    (tagVisits f visits).filterMap id = (visits.filterMap id).map f := by
  induction visits with
  | nil => rfl
  | cons visit _ ih => cases visit <;> simp_all [tagVisits]

theorem initial_walk_issues [DecidableEq Entity] [DecidableEq Watch]
    (hit : Shape → Shape → Bool) (w : Watch) (f : Indexed Entity Watch Shape) (shape : Shape)
    (tree : Tree Entity) (census : tree.leaves = f.rows)
    (trace : WalkTrace bounds ((spatialApply f.state (.activate w shape)).member hit w) q [tree] visits [])
    (covered : ∀ e, (spatialApply f.state (.activate w shape)).member hit w e = true → (bounds e).overlaps q) :
    (tagVisits (fun e => Event.mk e true) visits).filterMap id = spatialRows hit w f (.activate w shape) := by
  rw [tag_visits_rows,trace_rows tree trace covered,census,spatial_initial_rows]

private theorem changed_rows (rows : List Entity) (old new : Entity → Bool) :
    changes (rows.filter (fun e => old e || new e)) old new =
      (rows.filter (fun e => old e != new e)).map (fun e => Event.mk e (new e)) := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    cases a : old e <;> cases b : new e <;> simp [a,b,changes_cons,ih]

theorem region_walk_issues [DecidableEq Entity] [DecidableEq Watch]
    (hit : Shape → Shape → Bool) (w : Watch) (f : Indexed Entity Watch Shape) (shape : Shape)
    (tree : Tree Entity) (census : tree.leaves = f.rows)
    (trace : WalkTrace bounds (fun e => f.state.member hit w e !=
      (spatialApply f.state (.region w shape)).member hit w e) q [tree] visits [])
    (covered : ∀ e, (f.state.member hit w e != (spatialApply f.state (.region w shape)).member hit w e) = true →
      (bounds e).overlaps q) :
    (tagVisits (fun e => Event.mk e ((spatialApply f.state (.region w shape)).member hit w e)) visits).filterMap id =
      spatialRows hit w f (.region w shape) := by
  rw [tag_visits_rows,trace_rows tree trace covered,census]
  simp only [spatialRows,spatialCandidates,↓reduceIte,changed_rows]

end Locus
