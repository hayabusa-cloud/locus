import Locus.Geometry

namespace Locus

abbrev BoxCover (dimensions : Nat) := Fin dimensions → Interval

def BoxCover.overlaps (a b : BoxCover d) : Prop :=
  ∀ axis, (a axis).overlaps (b axis)

def BoxCover.hull (a b : BoxCover d) : BoxCover d :=
  fun axis => (a axis).hull (b axis)

theorem box_hull_left {a b q : BoxCover d} (h : a.overlaps q) :
    (a.hull b).overlaps q := fun axis => hull_overlap_left (h axis)

theorem box_hull_right {a b q : BoxCover d} (h : b.overlaps q) :
    (a.hull b).overlaps q := fun axis => hull_overlap_right (h axis)

inductive Tree (Entity : Type) where
  | empty
  | leaf (entity : Entity)
  | branch (left right : Tree Entity)

def Tree.leaves : Tree Entity → List Entity
  | .empty => []
  | .leaf e => [e]
  | .branch l r => l.leaves ++ r.leaves

def mergeCover (a b : Option (BoxCover d)) : Option (BoxCover d) :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (x.hull y)

def Tree.cover (bounds : Entity → BoxCover d) : Tree Entity → Option (BoxCover d)
  | .empty => none
  | .leaf e => some (bounds e)
  | .branch l r => mergeCover (l.cover bounds) (r.cover bounds)

def possible (summary : Option (BoxCover d)) (q : BoxCover d) : Prop :=
  ∃ box, summary = some box ∧ box.overlaps q

theorem possible_merge_left {a b : Option (BoxCover d)} {q : BoxCover d}
    (h : possible a q) : possible (mergeCover a b) q := by
  obtain ⟨box, same, overlap⟩ := h
  subst a
  cases b with
  | none => exact ⟨box, rfl, overlap⟩
  | some other => exact ⟨box.hull other, rfl, box_hull_left overlap⟩

theorem possible_merge_right {a b : Option (BoxCover d)} {q : BoxCover d}
    (h : possible b q) : possible (mergeCover a b) q := by
  obtain ⟨box, same, overlap⟩ := h
  subst b
  cases a with
  | none => exact ⟨box, rfl, overlap⟩
  | some other => exact ⟨other.hull box, rfl, box_hull_right overlap⟩

theorem tree_cover_complete (bounds : Entity → BoxCover d) (t : Tree Entity)
    (member : e ∈ t.leaves) (hit : (bounds e).overlaps q) :
    possible (t.cover bounds) q := by
  induction t with
  | empty => simp [Tree.leaves] at member
  | leaf x =>
      have same : e = x := by simpa [Tree.leaves] using member
      subst x
      exact ⟨bounds e, rfl, hit⟩
  | branch l r il ir =>
      rcases List.mem_append.mp member with left | right
      · exact possible_merge_left (il left)
      · exact possible_merge_right (ir right)

-- Bounding-box pruning gives a reference query. Rows relates the exact region
-- test and its charged branch visits to final membership.
open Classical in
noncomputable def Tree.query (bounds : Entity → BoxCover d)
    (hit : Entity → Bool) (q : BoxCover d) : Tree Entity → List Entity
  | .empty => []
  | .leaf e => if hit e then [e] else []
  | .branch l r => if possible ((Tree.branch l r).cover bounds) q then
      l.query bounds hit q ++ r.query bounds hit q else []

theorem query_exact (bounds : Entity → BoxCover d) (hit : Entity → Bool)
    (q : BoxCover d) (covered : ∀ e, hit e = true → (bounds e).overlaps q)
    (t : Tree Entity) : t.query bounds hit q = t.leaves.filter hit := by
  classical
  induction t with
  | empty => rfl
  | leaf e => simp [Tree.query, Tree.leaves, List.filter_cons]
  | branch l r il ir =>
      by_cases viable : possible ((Tree.branch l r).cover bounds) q
      · simp [Tree.query, viable, Tree.leaves, List.filter_append, il, ir]
      · have nohits : ((Tree.branch l r).leaves.filter hit) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro e he
          have pair := List.mem_filter.mp he
          exact viable (tree_cover_complete bounds (.branch l r) pair.1 (covered e pair.2))
        simpa [Tree.query, viable] using nohits.symm

theorem query_unique (bounds : Entity → BoxCover d) (hit : Entity → Bool)
    (q : BoxCover d) (covered : ∀ e, hit e = true → (bounds e).overlaps q)
    (t : Tree Entity) (unique : t.leaves.Nodup) :
    (t.query bounds hit q).Nodup := by
  rw [query_exact bounds hit q covered]
  exact List.Pairwise.filter hit unique

def Tree.nodes : Tree Entity → Nat
  | .empty => 1
  | .leaf _ => 1
  | .branch l r => 1 + l.nodes + r.nodes

-- A work stack is proof-only: the implementation encodes it in the node index.
def pendingNodes (work : List (Tree Entity)) : Nat := (work.map Tree.nodes).sum

inductive Visit : List (Tree Entity) → List (Tree Entity) → Prop
  | skip (node : Tree Entity) (rest : List (Tree Entity)) : Visit (node::rest) rest
  | descend (left right : Tree Entity) (rest : List (Tree Entity)) :
      Visit (.branch left right::rest) (left::right::rest)

theorem traversal_decreases (h : Visit before after) :
    pendingNodes after < pendingNodes before := by
  cases h with
  | skip node rest =>
      have positive : 0 < node.nodes := by cases node <;> simp [Tree.nodes] <;> omega
      simp only [pendingNodes, List.map_cons, List.sum_cons]
      omega
  | descend left right rest =>
      simp only [pendingNodes, List.map_cons, List.sum_cons, Tree.nodes]
      omega

end Locus
