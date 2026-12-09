import Locus.Cursor
import Locus.Slice
import Locus.Plane

namespace Locus

-- The integer extent and the shape discriminator are the two pieces of Go
-- geometry the traversal needs in addition to the exact intersection test.
structure Geometry (Shape : Type) where
  dimensions : Nat
  bounds : Shape → BoxCover dimensions
  isBox : Shape → Bool

def sameClip (b p q : BoxCover d) : Bool :=
  let left := overlapsBox b p
  let right := overlapsBox b q
  left == right && (!left || (List.finRange d).all fun i =>
    decide (((b.meet p) i).lo = ((b.meet q) i).lo ∧ ((b.meet p) i).hi = ((b.meet q) i).hi))

private theorem clip_nonempty {b q : BoxCover d} (hb : b.Ordered) (hq : q.Ordered) :
    overlapsBox b q = true ↔ (b.meet q).Ordered := by
  rw [overlapsBox_exact]
  constructor <;> intro h i <;> have a := hb i <;> have c := hq i <;> have h := h i
  all_goals simp only [BoxCover.meet,Interval.overlaps] at *; omega

theorem sameClip_exact {b p q : BoxCover d} (hb : b.Ordered) (hp : p.Ordered) (hq : q.Ordered) :
    sameClip b p q = true ↔ b.clip p = b.clip q := by
  classical
  have axes : (∀ i, ((b.meet p) i).lo = ((b.meet q) i).lo ∧ ((b.meet p) i).hi = ((b.meet q) i).hi) ↔
      b.meet p = b.meet q := by
    constructor
    · intro h; funext i; obtain ⟨lo,hi⟩ := h i
      exact (show ∀ a b : Interval, a.lo = b.lo → a.hi = b.hi → a = b by
        rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ lo hi
    · intro h; rw [h]; simp
  cases l : overlapsBox b p <;> cases r : overlapsBox b q <;>
    simp_all [sameClip,BoxCover.clip,←clip_nonempty hb hp,←clip_nonempty hb hq]

-- Count every node visited, including a rejected root or an empty padding leaf.
def Tree.visits (bounds : E → BoxCover d) (viable : BoxCover d → Bool) (row : E → Option R) :
    Tree E → List (Option R)
  | .empty => [none]
  | .leaf e => [row e]
  | .branch l r => none :: (if ((Tree.branch l r).cover bounds).any viable then
      l.visits bounds viable row ++ r.visits bounds viable row else [])

theorem tree_visits_bounded (tree : Tree E) (bounds : E → BoxCover d) (viable : BoxCover d → Bool)
    (row : E → Option R) :
    0 < (tree.visits bounds viable row).length ∧ (tree.visits bounds viable row).length ≤ tree.nodes := by
  induction tree with
  | empty | leaf => simp [Tree.visits,Tree.nodes]
  | branch l r il ir =>
    simp only [Tree.visits,Tree.nodes,List.length_cons]
    split <;> simp_all <;> omega

theorem branch_first_visit (l r : Tree E) (bounds : E → BoxCover d) (viable : BoxCover d → Bool)
    (row : E → Option R) : ((Tree.branch l r).visits bounds viable row).head? = some none := rfl

theorem tree_visits_mono_on (tree : Tree E) (bounds : E → BoxCover d) (fine coarse : BoxCover d → Bool)
    (row : E → Option R) (accept : ∀ (t : Tree E) b, t.cover bounds = some b → fine b = true → coarse b = true) :
    (tree.visits bounds fine row).length ≤ (tree.visits bounds coarse row).length := by
  induction tree with
  | empty | leaf => exact Nat.le_refl _
  | branch l r il ir =>
    have both : ((Tree.branch l r).cover bounds).any fine = true →
        ((Tree.branch l r).cover bounds).any coarse = true := by
      cases h : (Tree.branch l r).cover bounds with
      | none => simp
      | some b => exact accept (.branch l r) b h
    cases f : ((Tree.branch l r).cover bounds).any fine <;>
      cases c : ((Tree.branch l r).cover bounds).any coarse <;> simp_all [Tree.visits] <;> omega

theorem tree_visits_mono (tree : Tree E) (bounds : E → BoxCover d) (fine coarse : BoxCover d → Bool)
    (row : E → Option R) (accept : ∀ b, fine b = true → coarse b = true) :
    (tree.visits bounds fine row).length ≤ (tree.visits bounds coarse row).length :=
  tree_visits_mono_on tree bounds fine coarse row (fun _ b _ => accept b)

-- The summary test can skip exactly when every rejected descendant is silent.
theorem tree_visit_rows (tree : Tree E) (bounds : E → BoxCover d) (viable : BoxCover d → Bool)
    (row : E → Option R)
    (sound : ∀ l r : Tree E, ∀ e ∈ (Tree.branch l r).leaves, (row e).isSome →
      ((Tree.branch l r).cover bounds).any viable = true) :
    (tree.visits bounds viable row).filterMap id = tree.leaves.filterMap row := by
  induction tree with
  | empty => rfl
  | leaf e => cases h : row e <;> simp [Tree.visits,Tree.leaves,h]
  | branch l r il ir =>
    cases ok : ((Tree.branch l r).cover bounds).any viable with
    | true => simp [Tree.visits,Tree.leaves,ok,List.filterMap_append,il,ir]
    | false =>
      have empty : ((Tree.branch l r).leaves.filterMap row) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro value mem
        obtain ⟨e,leaf,found⟩ := List.mem_filterMap.mp mem
        have valid := sound l r e leaf (by simp [found])
        simp_all
      simp [Tree.visits,ok,empty]

def Indexed.entry (f : Indexed E W S) (rank : Nat) : Option (E × S) :=
  f.rows[rank]?.bind (fun e => (f.state.entities e).map (e,·))

-- The physical subtree starts at the first provisioned leaf and covers the live prefix.
def Indexed.tree (f : Indexed E W S) (height : Nat) : Tree (E × S) :=
  let h := min height (heapHeight f.rows.length)
  heapTree (fun slot => f.entry (slot-2^height)) h (2^(height-h))

theorem indexed_tree_canonical (f : Indexed E W S) (fits : f.rows.length ≤ 2^height) :
    let h := heapHeight f.rows.length
    f.tree height = heapTree (fun slot => f.entry (slot-2^h)) h 1 := by
  have h := heap_height_le.mpr fits
  simpa only [Indexed.tree,Nat.min_eq_right h] using heap_prefix_tree f.entry h

theorem indexed_tree_capacity_independent (f : Indexed E W S)
    (left : f.rows.length ≤ 2^h) (right : f.rows.length ≤ 2^k) : f.tree h = f.tree k :=
  (indexed_tree_canonical f left).trans (indexed_tree_canonical f right).symm

theorem indexed_tree_entries (f : Indexed E W S) (fits : f.rows.length ≤ 2^height) :
    (f.tree height).leaves = f.rows.filterMap (fun e => (f.state.entities e).map (e,·)) := by
  rw [indexed_tree_canonical f fits,heap_leaf_interval,Nat.one_mul,List.range'_eq_map_range]
  simp only [Indexed.entry,List.filterMap_map,Function.comp_def,Nat.add_sub_cancel_left]
  have enough : f.rows.length ≤ 2^(heapHeight f.rows.length) := heap_height_le.mp (Nat.le_refl _)
  have rows := congrArg (List.filterMap (fun e => (f.state.entities e).map (e,·))) (array_enumeration _ _ enough)
  simpa only [List.filterMap_filterMap] using rows

theorem indexed_live_visit_bound (f : Indexed E W S) (height : Nat)
    (bounds : E × S → BoxCover d) (viable : BoxCover d → Bool) (row : E × S → Option R) :
    0 < ((f.tree height).visits bounds viable row).length ∧
      ((f.tree height).visits bounds viable row).length ≤ 2^(min height (heapHeight f.rows.length)+1)-1 := by
  have bound := tree_visits_bounded (f.tree height) bounds viable row
  have nodes : (f.tree height).nodes + 1 = 2^(min height (heapHeight f.rows.length)+1) := heap_node_bound _ _ _
  omega

theorem indexed_visits_bounded (f : Indexed E W S) (height : Nat)
    (bounds : E × S → BoxCover d) (viable : BoxCover d → Bool) (row : E × S → Option R) :
    0 < ((f.tree height).visits bounds viable row).length ∧
      ((f.tree height).visits bounds viable row).length ≤ 2^(height+1)-1 := by
  have live := indexed_live_visit_bound f height bounds viable row
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.min_le_left height (heapHeight f.rows.length)))
  omega

def Geometry.regionViable (g : Geometry S) (old new : S) (b : BoxCover g.dimensions) : Bool :=
  if g.isBox old && g.isBox new then !sameClip b (g.bounds old) (g.bounds new)
  else
    match segmentAxis b with
    | some i => decide (lineSlice (g.isBox old) (g.bounds old) b i ≠ lineSlice (g.isBox new) (g.bounds new) b i)
    | none =>
      let previous := coverage (g.isBox old) (g.bounds old) b
      if previous = .mixed then
        !(Plane.sameSlab (g.isBox old) (g.isBox new) b (g.bounds old) (g.bounds new) ||
          sameRows (g.isBox old) (g.isBox new) b (g.bounds old) (g.bounds new))
      else previous != coverage (g.isBox new) (g.bounds new) b

-- Equality on the occupied heights lets a partially covered root finish in one visit.
theorem slab_root_visit (g : Geometry S) (old new : S) (extent : E → BoxCover g.dimensions)
    (l r : Tree E) (row : E → Option R) {b : BoxCover g.dimensions}
    (cover : (Tree.branch l r).cover extent = some b) (wide : segmentAxis b = none)
    (mixed : coverage (g.isBox old) (g.bounds old) b = .mixed) (sphere : g.isBox old = false)
    (same : Plane.sameSlab (g.isBox old) (g.isBox new) b (g.bounds old) (g.bounds new) = true) :
    (Tree.branch l r).visits extent (g.regionViable old new) row = [none] := by
  have tags : (g.isBox old && g.isBox new) = false := by simp [sphere]
  simp [Tree.visits,Geometry.regionViable,cover,tags,wide,mixed,same]

theorem plane_root_visit (g : Geometry S) (old new : S) (extent : E → BoxCover g.dimensions)
    (l r : Tree E) (row : E → Option R) {b : BoxCover g.dimensions}
    (cover : (Tree.branch l r).cover extent = some b) (wide : segmentAxis b = none)
    (mixed : coverage (g.isBox old) (g.bounds old) b = .mixed)
    (same : Plane.sameDisk (g.isBox old) (g.isBox new) b (g.bounds old) (g.bounds new) = true) :
    (Tree.branch l r).visits extent (g.regionViable old new) row = [none] := by
  have spheres := same
  simp only [Plane.sameDisk,Bool.and_eq_true,Bool.not_eq_true'] at spheres
  exact slab_root_visit g old new extent l r row cover wide mixed spheres.1.1 (by simp [Plane.sameSlab,same])

def spatialVisits [DecidableEq E] [DecidableEq W] (g : Geometry S) (height : Nat) (hit : S → S → Bool)
    (w : W) (f : Indexed E W S) (op : SpatialOp E W S) : List (Option (Event E)) :=
  let old := f.state.regions w
  let bounds := fun (entry : E × S) => g.bounds entry.2
  match op with
  | .activate who q =>
    if who = w then (f.tree height).visits bounds (touches (g.isBox q) (g.bounds q))
      (fun (e,s) => if hit s q then some ⟨e,true⟩ else none) else [none]
  | .region who q =>
    if who = w then (f.tree height).visits bounds (g.regionViable old q)
      (fun (e,s) => transition e (fun _ => hit s old) (fun _ => hit s q)) else [none]
  | .entity e _ => [transition e (f.state.member hit w) ((spatialApply f.state op).member hit w)]
  | .close who => if who = w then [] else [none]
  | .seal => []

-- Equality retains every silent visit as well as every emitted row.
theorem spatial_visits_capacity_independent [DecidableEq E] [DecidableEq W] (g : Geometry S)
    (hit : S → S → Bool) (w : W) (f : Indexed E W S) (op : SpatialOp E W S)
    (left : f.rows.length ≤ 2^h) (right : f.rows.length ≤ 2^k) :
    spatialVisits g h hit w f op = spatialVisits g k hit w f op := by
  cases op <;> simp only [spatialVisits,indexed_tree_capacity_independent f left right]

end Locus
