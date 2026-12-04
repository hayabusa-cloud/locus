import Locus.Index

namespace Locus

-- Parent paths are proof-only; Go encodes this entire path in one heap index.
inductive Path where
  | root
  | left (parent : Path)
  | right (parent : Path)
  deriving DecidableEq

def Path.code : Path → Nat
  | .root => 1
  | .left p => 2*p.code
  | .right p => 2*p.code+1

theorem path_positive (p : Path) : 0 < p.code := by
  induction p <;> simp_all [Path.code] <;> omega

theorem path_code_injective {a b : Path} (same : a.code = b.code) : a = b := by
  induction a generalizing b with
  | root =>
      cases b with
      | root => rfl
      | left p => have := path_positive p; simp only [Path.code] at same; omega
      | right p => have := path_positive p; simp only [Path.code] at same; omega
  | left p ih =>
      cases b with
      | root => have := path_positive p; simp only [Path.code] at same; omega
      | left q => exact congrArg Path.left (ih (by simp only [Path.code] at same; omega))
      | right q => simp only [Path.code] at same; omega
  | right p ih =>
      cases b with
      | root => have := path_positive p; simp only [Path.code] at same; omega
      | left q => simp only [Path.code] at same; omega
      | right q => exact congrArg Path.right (ih (by simp only [Path.code] at same; omega))

def Path.next : Path → Option Path
  | .root => none
  | .left p => some (.right p)
  | .right p => p.next

-- Reference successor by ascent through right children. Zero ends the traversal.
def skipNode (node : Nat) : Nat :=
  if node ≤ 1 then 0 else if node % 2 = 1 then skipNode (node/2) else node+1
termination_by node
decreasing_by omega

def nextCode : Option Path → Nat
  | none => 0
  | some p => p.code

theorem stackless_successor (p : Path) : skipNode p.code = nextCode p.next := by
  induction p with
  | root => simp [Path.code,Path.next,nextCode,skipNode]
  | left p ih =>
      have positive := path_positive p
      rw [Path.code,skipNode]
      have large : ¬2*p.code ≤ 1 := by omega
      simp [large,Path.next,nextCode,Path.code]
  | right p ih =>
      have positive := path_positive p
      rw [Path.code,skipNode]
      have large : ¬2*p.code+1 ≤ 1 := by omega
      have quotient : (2*p.code+1)/2 = p.code := by omega
      simpa [large,quotient,Path.next] using ih

-- Interpret a path relative to the physical root selected for this frame.
def Path.address (root : Nat) : Path → Nat
  | .root => root
  | .left p => 2 * address root p
  | .right p => 2 * address root p + 1

private theorem address_lower (root : Nat) (p : Path) : root ≤ Path.address root p := by
  induction p <;> simp_all [Path.address] <;> omega

private theorem subtree_factor (depth : Nat) (p : Path) :
    let root := 2^depth
    ∃ q k : Nat, Path.address root p + 1 = q*2^k ∧ q%2 = 1 ∧
      (if q ≤ root+1 then 0 else q) = (p.next.map (Path.address root)).getD 0 := by
  induction p with
  | root =>
    cases depth with
    | zero => exact ⟨1,1,rfl,rfl,rfl⟩
    | succ n => exact ⟨2^(n+1)+1,0,by simp [Path.address],by simp [Nat.pow_succ],by simp [Path.next]⟩
  | left p _ =>
    have lo := address_lower (2^depth) p
    have pos := Nat.two_pow_pos depth
    exact ⟨2 * Path.address (2^depth) p + 1,0,by simp [Path.address],by omega,
      by simp [Path.next,Path.address,show ¬2 * Path.address (2^depth) p + 1 ≤ 2^depth+1 by omega]⟩
  | right p ih =>
    obtain ⟨q,k,factor,odd,next⟩ := ih
    refine ⟨q,k+1,?_,odd,next⟩
    rw [Path.address,Nat.pow_succ,←Nat.mul_assoc,←factor]
    omega

private theorem shifted_odd_part (x : BitVec 64) {q k : Nat}
    (value : x.toNat = q*2^k) (odd : q%2 = 1) : (x >>> x.ctz.toNat).toNat = q := by
  have pos : 0 < x.toNat := value ▸ Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have nz : x ≠ 0 := by intro h; simp [h] at pos
  have bit (j : Nat) : x.getLsbD j = (decide (k ≤ j) && q.testBit (j-k)) := by
    change x.toNat.testBit j = _
    rw [value,Nat.testBit_mul_two_pow]
  have first := BitVec.getLsbD_true_ctz_of_ne_zero nz
  rw [bit] at first
  have low := of_decide_eq_true (Bool.and_eq_true_iff.mp first).1
  have high : ¬ k < x.ctz.toNat := by
    intro lt
    have clear := BitVec.getLsbD_false_of_lt_ctz (x := x) lt
    simp [bit,Nat.testBit_zero,odd] at clear
  rw [BitVec.toNat_ushiftRight,show x.ctz.toNat = k by omega,Nat.shiftRight_eq_div_pow,value]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

def subtreeWordSkip (root : Nat) (n : BitVec 64) : Nat :=
  let sum := n+1
  let next := (sum >>> sum.ctz.toNat).toNat
  if next ≤ root+1 then 0 else next

theorem subtree_word_successor (depth : Nat) (p : Path) (fits : Path.address (2^depth) p + 1 < 2^64) :
    subtreeWordSkip (2^depth) (BitVec.ofNat 64 (Path.address (2^depth) p)) =
      (p.next.map (Path.address (2^depth))).getD 0 := by
  obtain ⟨q,k,factor,odd,next⟩ := subtree_factor depth p
  have sum : (BitVec.ofNat 64 (Path.address (2^depth) p) + 1).toNat = q * 2^k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show Path.address (2^depth) p < 2^64 by omega)]
    exact (Nat.mod_eq_of_lt fits).trans factor
  rwa [subtreeWordSkip,shifted_odd_part _ sum odd]

-- The provisioned root is the special case at depth zero.
def wordSkip := subtreeWordSkip 1

private theorem address_one (p : Path) : Path.address 1 p = p.code := by
  induction p <;> simp_all [Path.address,Path.code]

theorem word_successor (p : Path) (fits : p.code+1 < 2^64) :
    wordSkip (BitVec.ofNat 64 p.code) = nextCode p.next := by
  have result := subtree_word_successor 0 p (by simpa only [Nat.pow_zero,address_one] using fits)
  cases e : p.next <;> simpa [wordSkip,e,nextCode,address_one] using result

theorem heap_word_skip (p : Path) {leaves : Nat} (within : p.code < 2*leaves) (bound : leaves ≤ 2^20) :
    wordSkip (BitVec.ofNat 64 p.code) = skipNode p.code := by
  rw [word_successor p (by omega),stackless_successor]

def Path.pending : Path → List Path
  | .root => []
  | .left p => .right p :: p.pending
  | .right p => p.pending

def pathWork : Option Path → List Path
  | none => []
  | some p => p :: p.pending

theorem successor_pending (p : Path) : pathWork p.next = p.pending := by
  induction p with
  | root => rfl
  | left => rfl
  | right p ih => exact ih

theorem descend_pending (p : Path) :
    pathWork (some (.left p)) = .left p :: .right p :: p.pending := rfl

def mappedWork (tree : Path → Tree Entity) (cursor : Option Path) : List (Tree Entity) :=
  (pathWork cursor).map tree

theorem heap_skip_refines (tree : Path → Tree Entity) (p : Path) :
    Visit (mappedWork tree (some p)) (mappedWork tree p.next) := by
  unfold mappedWork
  rw [successor_pending]
  exact Visit.skip (tree p) (p.pending.map tree)

theorem heap_descend_refines (tree : Path → Tree Entity) (p : Path)
    (children : tree p = .branch (tree (.left p)) (tree (.right p))) :
    Visit (mappedWork tree (some p)) (mappedWork tree (some (.left p))) := by
  simpa [mappedWork,pathWork,Path.pending,children] using
    Visit.descend (tree (.left p)) (tree (.right p)) (p.pending.map tree)

-- An array's node function is the complete tree obtained by the exact heap
-- child addresses. Empty padding remains a visited empty leaf, never a row.
def heapTree (leaf : Nat → Option Entity) : Nat → Nat → Tree Entity
  | 0, node => match leaf node with | none => .empty | some e => .leaf e
  | height+1, node => .branch (heapTree leaf height (2*node)) (heapTree leaf height (2*node+1))

-- This is the least height that can contain the given number of live ranks.
def heapHeight (count : Nat) := if count ≤ 1 then 0 else (count-1).log2+1

theorem heap_height_le {count height : Nat} : heapHeight count ≤ height ↔ count ≤ 2^height := by
  unfold heapHeight
  split
  · have := @Nat.one_le_two_pow height; omega
  · have := Nat.log2_lt (k := height) (by omega : count-1 ≠ 0); omega

theorem prefix_root_address {count height : Nat} (fits : count ≤ 2^height) :
    2^height >>> heapHeight count = 2^(height - heapHeight count) := by
  rw [Nat.shiftRight_eq_div_pow,←Nat.pow_sub_mul_pow 2 (heap_height_le.mpr fits)]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

private theorem heap_tree_congr (a b : Nat → Option E) (height left right : Nat)
    (agree : ∀ i < 2^height, a (left*2^height+i) = b (right*2^height+i)) :
    heapTree a height left = heapTree b height right := by
  induction height generalizing left right with
  | zero => simp [heapTree,show a left = b right by simpa using agree 0 (by decide)]
  | succ h ih =>
    have base (n : Nat) : (2*n)*2^h = n*2^(h+1) := by simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc]
    have width : 2^(h+1) = 2^h+2^h := by simp [Nat.pow_succ,Nat.mul_two]
    simp only [heapTree]
    congr 1
    · apply ih
      intro i hi
      simpa only [base] using agree i (by rw [width]; omega)
    · apply ih
      intro i hi
      simpa only [Nat.add_mul,Nat.one_mul,base,Nat.add_assoc] using agree (2^h+i) (by rw [width]; omega)

theorem heap_prefix_tree (entry : Nat → Option E) {height live : Nat} (fits : live ≤ height) :
    heapTree (fun slot => entry (slot-2^height)) live (2^(height-live)) =
      heapTree (fun slot => entry (slot-2^live)) live 1 := by
  apply heap_tree_congr
  intro i _
  simp [Nat.pow_sub_mul_pow 2 fits]

theorem heap_leaf_interval (leaf : Nat → Option Entity) (height node : Nat) :
    (heapTree leaf height node).leaves =
      (List.range' (node*2^height) (2^height)).filterMap leaf := by
  induction height generalizing node with
  | zero => cases h : leaf node <;> simp [heapTree,Tree.leaves,h]
  | succ h ih =>
      simp only [heapTree,Tree.leaves,ih]
      rw [←List.filterMap_append]
      have left : 2*node*2^h = node*2^(h+1) := by
        simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc]
      have right : (2*node+1)*2^h = node*2^(h+1)+2^h := by
        simp [Nat.add_mul,left]
      rw [left,right,List.range'_append_1]
      have twice : 2^h+2^h = 2^(h+1) := by simp [Nat.pow_succ,Nat.mul_two]
      rw [twice]

theorem heap_node_bound (leaf : Nat → Option Entity) (height node : Nat) :
    (heapTree leaf height node).nodes + 1 = 2^(height+1) := by
  induction height generalizing node with
  | zero => cases h : leaf node <;> simp [heapTree,Tree.nodes,h]
  | succ h ih =>
      have left := ih (2*node)
      have right := ih (2*node+1)
      simp only [heapTree,Tree.nodes,Nat.pow_succ] at *
      omega

theorem heap_query_exact (leaf : Nat → Option Entity) (height node : Nat)
    (bounds : Entity → BoxCover d) (hit : Entity → Bool) (q : BoxCover d)
    (covered : ∀ e, hit e = true → (bounds e).overlaps q) :
    (heapTree leaf height node).query bounds hit q =
      ((List.range' (node*2^height) (2^height)).filterMap leaf).filter hit := by
  rw [query_exact bounds hit q covered,heap_leaf_interval]

-- Generic array enumeration including empty padding. This is the finite
-- leaf interval emitted by heap_leaf_interval, rebased at the first leaf.
theorem array_enumeration (rows : List Entity) (capacity : Nat) (fits : rows.length ≤ capacity) :
    ((List.range capacity).filterMap (fun i => rows[i]?)) = rows := by
  induction capacity generalizing rows with
  | zero => cases rows <;> simp_all
  | succ n ih =>
      cases rows with
      | nil => simp
      | cons x xs =>
          rw [List.range_succ_eq_map]
          simpa [List.filterMap_map,Function.comp_def] using congrArg (x :: ·) (ih xs (by simpa using fits))

open Classical in
noncomputable def answers (bounds : Entity → BoxCover d) (hit : Entity → Bool)
    (q : BoxCover d) (work : List (Tree Entity)) : List Entity :=
  (work.map (Tree.query bounds hit q)).flatten

-- One visit can skip a subtree with no matches. The pruning theorem justifies
-- that skip. Descent uses the same bounding-box test as the Go row scan.
inductive Walk (bounds : Entity → BoxCover d) (hit : Entity → Bool) (q : BoxCover d) :
    List (Tree Entity) → List Entity → List (Tree Entity) → Prop
  | skip (node rest) (empty : node.query bounds hit q = []) : Walk bounds hit q (node::rest) [] rest
  | descend (left right rest) (viable : possible ((Tree.branch left right).cover bounds) q) :
      Walk bounds hit q (.branch left right::rest) [] (left::right::rest)
  | emit (e rest) (matchLeaf : hit e = true) : Walk bounds hit q (.leaf e::rest) [e] rest

theorem walk_preserves_answers (step : Walk bounds hit q before output after) :
    answers bounds hit q before = output ++ answers bounds hit q after := by
  classical
  cases step <;> simp_all [answers,Tree.query]

theorem walk_decreases (step : Walk bounds hit q before output after) :
    pendingNodes after < pendingNodes before := by
  cases step
  · exact traversal_decreases (.skip _ _)
  · exact traversal_decreases (.descend _ _ _)
  · exact traversal_decreases (.skip _ _)

inductive WalkRun (bounds : Entity → BoxCover d) (hit : Entity → Bool) (q : BoxCover d) :
    List (Tree Entity) → Nat → List Entity → List (Tree Entity) → Prop
  | refl (work) : WalkRun bounds hit q work 0 [] work
  | next (step : Walk bounds hit q before output middle)
      (rest : WalkRun bounds hit q middle count tail after) :
      WalkRun bounds hit q before (count+1) (output++tail) after

theorem walk_run_exact (run : WalkRun bounds hit q before count output after) :
    answers bounds hit q before = output ++ answers bounds hit q after ∧
      count + pendingNodes after ≤ pendingNodes before := by
  induction run with
  | refl => exact ⟨by simp,by simp⟩
  | next step rest ih =>
      have preserve := walk_preserves_answers step
      have decrease := walk_decreases step
      exact ⟨by rw [preserve,ih.1,List.append_assoc],by omega⟩

theorem streamed_query_exact (bounds : Entity → BoxCover d) (hit : Entity → Bool)
    (q : BoxCover d) (covered : ∀ e, hit e = true → (bounds e).overlaps q)
    (tree : Tree Entity) (run : WalkRun bounds hit q [tree] count output []) :
    output = tree.leaves.filter hit ∧ count ≤ tree.nodes := by
  have h := walk_run_exact run
  constructor
  · simpa [answers,query_exact bounds hit q covered] using h.1.symm
  · simpa [pendingNodes] using h.2

end Locus
