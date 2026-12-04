import Locus.Visits

namespace Locus

-- Removing the old entry shifts any insertion position to its right one place left.
def RankCut (rows : List α) (before : α → Bool) (cut : Nat) : Prop :=
  cut ≤ rows.length ∧ ∀ i a, rows[i]? = some a → (before a = true ↔ i < cut)

theorem erased_rank_cut {rows : List α} (cut : RankCut rows before pos) (live : src < rows.length) :
    RankCut (rows.eraseIdx src) before (if src < pos then pos-1 else pos) := by
  obtain ⟨fits,partition⟩ := cut
  constructor
  · rw [List.length_eraseIdx_of_lt live]; split <;> omega
  · intro i a found
    rw [List.getElem?_eraseIdx] at found
    split at found
    · rw [partition _ _ found]
      split <;> omega
    · rw [partition _ _ found]
      split <;> omega

-- The Go binary search on the protected predecessor.
def findRank (before : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo+(hi-lo)/2
    if before mid then findRank before (mid+1) hi else findRank before lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem find_rank_exact (before : Nat → Bool) (pos lo hi : Nat) (window : lo ≤ pos ∧ pos ≤ hi)
    (partition : ∀ i, lo ≤ i → i < hi → (before i = true ↔ i < pos)) :
    findRank before lo hi = pos := by
  induction n : hi-lo using Nat.strongRecOn generalizing lo hi with
  | ind n ih =>
    rw [findRank]
    split
    · rename_i active
      let m := lo+(hi-lo)/2
      have low : lo ≤ m := by dsimp [m]; omega
      have high : m < hi := by dsimp [m]; omega
      have mid := partition m low high
      by_cases less : before m = true
      · have below := mid.mp less
        rw [ite_eq_left less]
        exact ih _ (by omega) _ _ ⟨by omega,window.2⟩ (fun i l u => partition i (by omega) u) rfl
      · have above : pos ≤ m := Nat.le_of_not_gt (fun h => less (mid.mpr h))
        rw [ite_eq_right less]
        exact ih _ (by omega) _ _ ⟨window.1,by omega⟩ (fun i l u => partition i l (by omega)) rfl
    · omega

-- The arithmetic score is proof-only. Go compares key and slot separately.
theorem morton_slot_order (kx ky x y : Nat) (hx : x < 2^20) (hy : y < 2^20) :
    (kx < ky ∨ kx = ky ∧ x < y) ↔ kx * 2^20 + x < ky * 2^20 + y := by omega

theorem morton_slot_unique {kx ky x y : Nat} (hx : x < 2^20) (hy : y < 2^20)
    (eq : kx*2^20+x = ky*2^20+y) : kx = ky ∧ x = y := by omega

private theorem partition_exists (test : Nat → Bool) (size : Nat)
    (ordered : ∀ i j, i ≤ j → j < size → test j = true → test i = true) :
    ∃ cut ≤ size, ∀ i < size, test i = true ↔ i < cut := by
  induction size with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    by_cases last : test n = true
    · exact ⟨n+1,Nat.le_refl _,fun i hi => ⟨fun _ => hi,fun _ => ordered i n (by omega) (by omega) last⟩⟩
    · obtain ⟨cut,fits,part⟩ := ih (fun i j le lt => ordered i j le (by omega))
      refine ⟨cut,by omega,?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i; exact ⟨fun h => False.elim (last h),fun h => by omega⟩
      · exact part i (by omega)

theorem sorted_rank_cut (rows : List α) (key : α → Nat) (target : Nat)
    (sorted : rows.Pairwise (fun a b => key a < key b)) :
    let before := fun a => decide (key a < target)
    let test := fun (i : Nat) => rows[i]?.any before
    RankCut rows before (findRank test 0 rows.length) := by
  let test := fun (i : Nat) => rows[i]?.any (fun a => decide (key a < target))
  have mono (i j : Nat) (le : i ≤ j) (hi : j < rows.length) (yes : test j = true) : test i = true := by
    by_cases eq : i = j
    · exact eq ▸ yes
    have left : i < rows.length := by omega
    have lt := List.pairwise_iff_getElem.mp sorted i j left hi (by omega)
    simp only [test,List.getElem?_eq_getElem left,List.getElem?_eq_getElem hi,Option.any_some,decide_eq_true_eq] at *
    omega
  obtain ⟨cut,fits,part⟩ := partition_exists test rows.length mono
  have found := find_rank_exact test cut 0 rows.length ⟨Nat.zero_le _,fits⟩ (fun i _ hi => part i hi)
  change RankCut rows _ (findRank test 0 rows.length)
  rw [found]
  refine ⟨fits,?_⟩
  intro i a present
  by_cases hi : i < rows.length
  · simpa only [test,present,Option.any_some] using part i hi
  · rw [List.getElem?_eq_none (by omega)] at present; contradiction

theorem present_rank (rows : List α) (key : α → Nat) (sorted : rows.Pairwise (fun a b => key a < key b))
    (found : rows[pos]? = some a) :
    findRank (fun i => rows[i]?.any (fun b => decide (key b < key a))) 0 rows.length = pos := by
  have live : pos < rows.length := by
    by_cases h : pos < rows.length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at found; contradiction
  have same := Option.some.inj ((List.getElem?_eq_getElem live).symm.trans found)
  apply find_rank_exact _ _ _ _ ⟨Nat.zero_le _,by omega⟩
  intro i _ hi
  simp only [List.getElem?_eq_getElem hi,Option.any_some,decide_eq_true_eq,←same]
  by_cases lt : i < pos
  · exact ⟨fun _ => lt,fun _ => List.pairwise_iff_getElem.mp sorted i pos hi live lt⟩
  · by_cases eq : i = pos
    · subst i; simp
    · have reverse := List.pairwise_iff_getElem.mp sorted pos i live hi (by omega)
      omega

private theorem sorted_insert (rows : List α) (key : α → Nat) (value : α)
    (sorted : rows.Pairwise (fun a b => key a < key b))
    (cut : RankCut rows (fun a => decide (key a < key value)) dst)
    (fresh : ∀ a ∈ rows, key a ≠ key value) :
    (rows.insertIdx dst value).Pairwise (fun a b => key a < key b) := by
  induction rows generalizing dst with
  | nil =>
    obtain ⟨fits,_⟩ := cut
    have zero : dst = 0 := by simpa using fits
    simp [zero]
  | cons head tail ih =>
    cases dst with
    | zero =>
      rw [List.insertIdx_zero,List.pairwise_cons]
      refine ⟨?_,sorted⟩
      intro a mem
      obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
      have absent := fresh a mem
      have after := cut.2 i a found
      simp only [decide_eq_true_eq,Nat.not_lt_zero,iff_false] at after
      omega
    | succ dst =>
      obtain ⟨prior,ordered⟩ := List.pairwise_cons.mp sorted
      have fits := Nat.le_of_succ_le_succ cut.1
      rw [List.insertIdx_succ_cons,List.pairwise_cons]
      constructor
      · intro a mem
        rcases (List.mem_insertIdx fits).mp mem with rfl | old
        · have first := cut.2 0 head rfl
          exact of_decide_eq_true (first.mpr (Nat.zero_lt_succ _))
        · exact prior a old
      · apply ih ordered _ (fun a old => fresh a (.tail _ old))
        refine ⟨fits,?_⟩
        intro i a found
        simpa only [Nat.succ_lt_succ_iff] using cut.2 (i+1) a (by simpa using found)

-- The next mutation can binary-search this frame as well. A vacant slot
-- starts at the count; an old entry is first omitted from its former rank.
theorem moved_order_sorted (rows : List α) (key : α → Nat) (src : Nat) (value : α)
    (sorted : rows.Pairwise (fun a b => key a < key b))
    (fresh : ∀ a ∈ rows.eraseIdx src, key a ≠ key value) :
    let cut := findRank (fun i => rows[i]?.any (fun a => decide (key a < key value))) 0 rows.length
    ((rows.eraseIdx src).insertIdx (if src < cut then cut-1 else cut) value).Pairwise (fun a b => key a < key b) := by
  have original := sorted_rank_cut rows key (key value) sorted
  apply sorted_insert _ _ _ (List.Pairwise.sublist (List.eraseIdx_sublist rows src) sorted) _ fresh
  by_cases live : src < rows.length
  · exact erased_rank_cut original live
  · have empty : rows.eraseIdx src = rows := List.eraseIdx_of_length_le (by omega)
    have stay : ¬ src < findRank (fun i => rows[i]?.any (fun a => decide (key a < key value))) 0 rows.length := by
      have := original.1
      omega
    simpa only [empty,ite_eq_right stay] using original

-- One overlapping copy followed by one placement. An empty row represents
-- the old insertion sentinel or the new padding at the last rank on removal.
def moveRank (rows : Nat → α) (src dst : Nat) (value : α) (i : Nat) : α :=
  if i = dst then value
  else if src ≤ i ∧ i < dst then rows (i+1)
  else if dst < i ∧ i ≤ src then rows (i-1)
  else rows i

theorem moved_live_rows (rows : List α) (src dst : Nat) (value : α) (cut : dst ≤ (rows.eraseIdx src).length) :
    moveRank (fun i => rows[i]?) src dst (some value) i = ((rows.eraseIdx src).insertIdx dst value)[i]? := by
  simp only [moveRank,List.getElem?_insertIdx,List.getElem?_eraseIdx]
  repeat' split
  all_goals first | rfl | omega | congr 1 <;> omega

theorem removed_live_rows (rows : List α) (live : src < rows.length) :
    moveRank (fun i => rows[i]?) src (rows.length-1) none i = (rows.eraseIdx src)[i]? := by
  by_cases past : rows.length ≤ i
  · have l : rows[i]? = none := List.getElem?_eq_none past
    have r : rows[i+1]? = none := List.getElem?_eq_none (by omega)
    simp only [moveRank,List.getElem?_eraseIdx]
    repeat' split
    all_goals first | omega | exact l.trans r.symm
  · by_cases last : i = rows.length-1
    · subst i
      simp only [moveRank,↓reduceIte,List.getElem?_eraseIdx]
      rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]
    · simp only [moveRank,List.getElem?_eraseIdx]
      repeat' split
      all_goals first | rfl | omega

-- Recover the previous abstract permutation, including slot reuse and insertion.
theorem moved_order [BEq α] [LawfulBEq α] (rows : List α) (a : α) (cut : dst ≤ (rows.erase a).length) :
    moveRank (fun i => rows[i]?) (rows.idxOf a) dst (some a) i = (editOrder rows a true dst)[i]? := by
  rw [editOrder,List.erase_eq_eraseIdx_of_idxOf (a := a) rfl] at *
  exact moved_live_rows rows _ _ a cut

theorem removed_order [BEq α] [LawfulBEq α] (rows : List α) (a : α) (live : rows.idxOf a < rows.length) :
    moveRank (fun i => rows[i]?) (rows.idxOf a) (rows.length-1) none i = (editOrder rows a false 0)[i]? := by
  simp only [editOrder,Bool.false_eq_true,↓reduceIte,List.erase_eq_eraseIdx_of_idxOf (a := a) rfl]
  exact removed_live_rows rows live

theorem move_rank_map (f : α → β) (rows : Nat → α) (src dst : Nat) (value : α) (i : Nat) :
    moveRank (fun j => f (rows j)) src dst (f value) i = f (moveRank rows src dst value i) := by
  by_cases same : i = dst <;> by_cases left : src ≤ i ∧ i < dst <;> by_cases right : dst < i ∧ i ≤ src <;>
    simp [moveRank,same,left,right]

structure HeapSpan where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi

def HeapSpan.between (a b : Nat) : HeapSpan := ⟨min a b,max a b,by omega⟩
def HeapSpan.width (s : HeapSpan) := s.hi-s.lo+1
abbrev HeapSpan.Has (s : HeapSpan) (i : Nat) := s.lo ≤ i ∧ i ≤ s.hi
def HeapSpan.parent (s : HeapSpan) : HeapSpan := ⟨s.lo/2,s.hi/2,by have := s.ordered; omega⟩
def HeapSpan.level (s : HeapSpan) : Nat → HeapSpan
  | 0 => s
  | h+1 => (s.level h).parent

theorem move_rank_outside (rows : Nat → α) (value : α) (outside : ¬(HeapSpan.between src dst).Has i) :
    moveRank rows src dst value i = rows i := by
  simp only [HeapSpan.between,HeapSpan.Has] at outside
  simp only [moveRank]; repeat' split
  all_goals first | rfl | omega

private theorem children_outside (s : HeapSpan) (outside : ¬s.parent.Has i) : ¬s.Has (2*i) ∧ ¬s.Has (2*i+1) := by
  simp only [HeapSpan.parent,HeapSpan.Has] at *
  omega

-- Consecutive levels of a complete heap occupy disjoint parts of the array.
theorem refit_parent_level (s : HeapSpan) (lower : 2^(h+1) ≤ s.lo) (upper : s.hi < 2^(h+2)) :
    2^h ≤ s.parent.lo ∧ s.parent.hi < 2^(h+1) ∧ s.parent.hi < s.lo := by
  simp only [HeapSpan.parent,Nat.pow_succ] at *
  omega

-- Write the parents from left to right in one flat array, reading both
-- children from that same array as it stands at each iteration.
def refitBand (join : α → α → α) (cells : Nat → α) (lo : Nat) : Nat → Nat → α
  | 0 => cells
  | n+1 =>
    let prev := refitBand join cells lo n
    let i := lo+n
    set prev i (join (prev (2*i)) (prev (2*i+1)))

theorem refit_band_exact (join : α → α → α) (cells : Nat → α) (lo n : Nat) (disjoint : lo+n ≤ 2*lo) (i : Nat) :
    refitBand join cells lo n i = if lo ≤ i ∧ i < lo+n then join (cells (2*i)) (cells (2*i+1)) else cells i := by
  induction n generalizing i with
  | zero => simp only [refitBand,Nat.add_zero,ite_eq_right (by omega : ¬(lo ≤ i ∧ i < lo))]
  | succ n ih =>
    have earlier : lo+n ≤ 2*lo := by omega
    simp only [refitBand,set]
    by_cases last : i = lo+n
    · subst i
      rw [ite_eq_left rfl,ih earlier,ih earlier]
      simp only [ite_eq_right (by omega : ¬(lo ≤ 2*(lo+n) ∧ 2*(lo+n) < lo+n)),
        ite_eq_right (by omega : ¬(lo ≤ 2*(lo+n)+1 ∧ 2*(lo+n)+1 < lo+n)),ite_eq_left (by omega : lo ≤ lo+n ∧ lo+n < lo+(n+1))]
    · rw [ite_eq_right last,ih earlier]
      by_cases inside : lo ≤ i ∧ i < lo+n
      · rw [ite_eq_left inside,ite_eq_left (by omega)]
      · rw [ite_eq_right inside,ite_eq_right (by omega)]

theorem refit_parent_band (join : α → α → α) (cells : Nat → α) (s : HeapSpan)
    (lower : 2^(h+1) ≤ s.lo) (upper : s.hi < 2^(h+2)) (i : Nat) :
    refitBand join cells s.parent.lo s.parent.width i =
      if s.parent.Has i then join (cells (2*i)) (cells (2*i+1)) else cells i := by
  obtain ⟨base,last,_⟩ := refit_parent_level s lower upper
  have order := s.parent.ordered
  have endAt : s.parent.lo+s.parent.width = s.parent.hi+1 := by unfold HeapSpan.width; omega
  rw [refit_band_exact _ _ _ _ (by rw [endAt]; rw [Nat.pow_succ] at last; omega),endAt]
  simp only [HeapSpan.Has,Nat.lt_succ_iff]

def foldHeap (join : α → α → α) (leaf : Nat → α) : Nat → Nat → α
  | 0, i => leaf i
  | h+1, i => join (foldHeap join leaf h (2*i)) (foldHeap join leaf h (2*i+1))

-- The cache is addressed by height and the one-based index at that height.
-- The Go loop overwrites one whole interval before advancing to its parents.
def refitHeap (join : α → α → α) (cache : Nat → Nat → α) (leaf : Nat → α) (s : HeapSpan) : Nat → Nat → α
  | 0, i => if s.Has i then leaf i else cache 0 i
  | h+1, i => if (s.level (h+1)).Has i then
      join (refitHeap join cache leaf s h (2*i)) (refitHeap join cache leaf s h (2*i+1))
    else cache (h+1) i

private theorem fold_unchanged {s : HeapSpan} (join : α → α → α) (old fresh : Nat → α)
    (same : ∀ i, ¬s.Has i → fresh i = old i) (h i : Nat) (outside : ¬(s.level h).Has i) :
    foldHeap join fresh h i = foldHeap join old h i := by
  induction h generalizing i with
  | zero => exact same i outside
  | succ h ih =>
    obtain ⟨left,right⟩ := children_outside _ outside
    simp only [foldHeap,ih _ left,ih _ right]

theorem refit_heap_exact (join : α → α → α) (old fresh : Nat → α) (s : HeapSpan)
    (cache : Nat → Nat → α) (valid : ∀ h i, cache h i = foldHeap join old h i)
    (same : ∀ i, ¬s.Has i → fresh i = old i) (h i : Nat) :
    refitHeap join cache fresh s h i = foldHeap join fresh h i := by
  induction h generalizing i with
  | zero =>
    simp only [refitHeap,foldHeap]; split
    · rfl
    · exact (valid 0 i).trans (same i ‹_›).symm
  | succ h ih =>
    simp only [refitHeap]
    split
    · simp only [foldHeap,ih]
    · exact (valid _ i).trans (fold_unchanged join old fresh same _ i ‹_›).symm

theorem heap_cover_fold (bounds : E → BoxCover d) (leaf : Nat → Option E) (h i : Nat) :
    (heapTree leaf h i).cover bounds = foldHeap mergeCover (fun j => (leaf j).map bounds) h i := by
  induction h generalizing i with
  | zero => cases eq : leaf i <;> simp [heapTree,Tree.cover,foldHeap,eq]
  | succ h ih => simp only [heapTree,Tree.cover,foldHeap,ih]

-- Both the permutation and the cached leaf covers undergo the same move.
def refitCover (bounds : E → BoxCover d) (old : Nat → Option E) (src dst : Nat) (value : Option E) :=
  refitHeap mergeCover (fun h i => (heapTree old h i).cover bounds)
    (moveRank (fun j => (old j).map bounds) src dst (value.map bounds)) (.between src dst)

theorem moved_heap_cover (bounds : E → BoxCover d) (old : Nat → Option E) (src dst : Nat)
    (value : Option E) (h i : Nat) :
    refitCover bounds old src dst value h i = (heapTree (moveRank old src dst value) h i).cover bounds := by
  rw [refitCover,refit_heap_exact _ _ _ _ _ (heap_cover_fold bounds old) (fun _ outside => move_rank_outside _ _ outside),
    heap_cover_fold]
  exact congrArg (fun leaf => foldHeap mergeCover leaf h i) (funext (move_rank_map (Option.map bounds) old src dst value))

def cachedVisits (cache : Nat → Nat → Option (BoxCover d)) (leaf : Nat → Option E) (viable : BoxCover d → Bool)
    (row : E → Option R) : Nat → Nat → List (Option R)
  | 0, i => [(leaf i).bind row]
  | h+1, i => none :: (if (cache (h+1) i).any viable then
      cachedVisits cache leaf viable row h (2*i) ++ cachedVisits cache leaf viable row h (2*i+1) else [])

theorem moved_heap_visits (bounds : E → BoxCover d) (old : Nat → Option E) (src dst : Nat) (value : Option E)
    (viable : BoxCover d → Bool) (row : E → Option R) (h i : Nat) :
    cachedVisits (refitCover bounds old src dst value) (moveRank old src dst value) viable row h i =
      (heapTree (moveRank old src dst value) h i).visits bounds viable row := by
  induction h generalizing i with
  | zero => cases eq : moveRank old src dst value i <;> simp [cachedVisits,heapTree,Tree.visits,eq]
  | succ h ih => simp only [cachedVisits,moved_heap_cover,heapTree,Tree.visits,ih]

def HeapSpan.writes (s : HeapSpan) : Nat → Nat
  | 0 => s.width
  | h+1 => s.width+s.parent.writes h

theorem refit_write_bound (s : HeapSpan) (h : Nat) : s.writes h ≤ 2*s.width+2*h := by
  induction h generalizing s with
  | zero => simp only [HeapSpan.writes]; omega
  | succ h ih =>
    have bound := ih s.parent
    have ordered := s.ordered
    simp only [HeapSpan.writes,HeapSpan.parent,HeapSpan.width] at *
    omega

theorem single_rank_writes (i h : Nat) : (HeapSpan.between i i).writes h = h+1 := by
  induction h generalizing i with
  | zero => simp [HeapSpan.writes,HeapSpan.width,HeapSpan.between]
  | succ h ih =>
    have parent : (HeapSpan.between i i).parent = HeapSpan.between (i/2) (i/2) := by simp [HeapSpan.between,HeapSpan.parent]
    rw [HeapSpan.writes,parent,ih]
    simp [HeapSpan.width,HeapSpan.between,Nat.add_comm]

end Locus
