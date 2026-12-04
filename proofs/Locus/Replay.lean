import Locus.Spatial

namespace Locus.Replay

-- Each slot is a pair of genuine point replacements. A visible excursion
-- names the entity that enters at the first version and leaves at the second.
def rows (v : Nat) : List (Option Key) → List (Nat × Event Key)
  | [] => []
  | none :: tail => rows (v+2) tail
  | some e :: tail => (v,⟨e,true⟩) :: (v+1,⟨e,false⟩) :: rows (v+2) tail

def home (Key : Type) : Spatial Key Unit Nat := ⟨fun _ => some 1, fun _ => 0⟩

private def excursion [DecidableEq Key] (base : Spatial Key Unit Nat) (driver : Key)
    (choice : Option Key) (v : Nat) : Spatial Key Unit Nat × List (Nat × Event Key) :=
  let e := choice.getD driver
  let mid := spatialApply base (.entity e (some (if choice.isSome then 0 else 2)))
  let last := spatialApply mid (.entity e (some 1))
  let member := fun (s : Spatial Key Unit Nat) => s.member (· == ·) ()
  (last, (changes [e] (member base) (member mid)).map (v, ·) ++
    (changes [e] (member mid) (member last)).map (v+1, ·))

-- The three points embed on an axis in either dimension. All entities start
-- at 1 and the watch is at 0. Both replacements change the entity's shape.
theorem point_excursion [DecidableEq Key] (driver : Key) (choice : Option Key) (v : Nat) :
    let e := choice.getD driver
    let mid := spatialApply (home Key) (.entity e (some (if choice.isSome then 0 else 2)))
    mid.entities e ≠ (home Key).entities e ∧
      excursion (home Key) driver choice v = (home Key,rows v [choice]) := by
  have restore (e : Key) (p : Nat) :
      set (set (fun _ : Key => some 1) e (some p)) e (some 1) = fun _ => some 1 := by
    funext k
    by_cases same : k = e <;> simp [set,same]
  cases choice <;> simp [excursion,home,spatialApply,restore,Spatial.member,changes,transition,set,rows]

def play [DecidableEq Key] (driver : Key) (base : Spatial Key Unit Nat) (v : Nat) :
    List (Option Key) → Spatial Key Unit Nat × List (Nat × Event Key)
  | [] => (base,[])
  | choice :: tail =>
    let (mid,first) := excursion base driver choice v
    let (last,rest) := play driver mid (v+2) tail
    (last,first ++ rest)

theorem same_endpoint [DecidableEq Key] (driver : Key) (v : Nat) (word : List (Option Key)) :
    play driver (home Key) v word = (home Key,rows v word) := by
  induction word generalizing v with
  | nil => rfl
  | cons choice tail ih =>
    simp only [play,(point_excursion driver choice v).2,ih]
    cases choice <;> rfl

private theorem version_lower {r : Nat × Event Key} (found : r ∈ rows v xs) : v ≤ r.1 := by
  induction xs generalizing v with
  | nil => simp [rows] at found
  | cons o tail ih =>
    cases o with
    | none => exact Nat.le_trans (by omega : v ≤ v+2) (ih found)
    | some e =>
      simp only [rows,List.mem_cons] at found
      rcases found with rfl | rfl | rest
      · exact Nat.le_refl _
      · exact Nat.le_succ _
      · exact Nat.le_trans (by omega : v ≤ v+2) (ih rest)

private theorem later_rows {xs : List (Option Key)} {tail : List (Nat × Event Key)} :
    rows (v+2) xs ≠ (v,⟨e,true⟩) :: tail := by
  intro equal
  have hit : (v,⟨e,true⟩) ∈ rows (v+2) xs := by rw [equal]; exact .head _
  have past := version_lower hit
  dsimp at past
  omega

theorem rows_identify {xs ys : List (Option Key)} (sameLength : xs.length = ys.length)
    (sameRows : rows v xs = rows v ys) : xs = ys := by
  induction xs generalizing v ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at sameLength
    | cons b ys =>
      have length : xs.length = ys.length := by simpa using sameLength
      cases a with
      | none =>
        cases b with
        | none => exact congrArg (none :: ·) (ih length sameRows)
        | some e =>
          exact (later_rows sameRows).elim
      | some e =>
        cases b with
        | none =>
          exact (later_rows sameRows.symm).elim
        | some f =>
          simp only [rows,List.cons.injEq,Prod.mk.injEq,Event.mk.injEq,true_and,and_true] at sameRows
          obtain ⟨eq,_,tail⟩ := sameRows
          exact List.cons_eq_cons.mpr ⟨congrArg some eq,ih length tail⟩

-- Pascal's recurrence counts the choices of visible positions.
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

private def visible (keys : List Key) (tails : List (List (Option Key))) :=
  keys.flatMap fun e => tails.map (some e :: ·)

def schedules (keys : List Key) : Nat → Nat → List (List (Option Key))
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (schedules keys n 0).map (none :: ·)
  | n+1, k+1 => (schedules keys n (k+1)).map (none :: ·) ++ visible keys (schedules keys n k)

private theorem visible_length (keys : List Key) (tails : List (List (Option Key))) :
    (visible keys tails).length = keys.length * tails.length := by
  induction keys with
  | nil => simp [visible]
  | cons e keys ih =>
    simp only [visible,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    change tails.length + (visible keys tails).length = (keys.length+1) * tails.length
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem schedule_count (keys : List Key) (n k : Nat) :
    (schedules keys n k).length = choose n k * keys.length^k := by
  induction n generalizing k with
  | zero => cases k <;> simp [schedules,choose]
  | succ n ih =>
    cases k with
    | zero => simpa [schedules,choose] using ih 0
    | succ k =>
      simp only [schedules,List.length_append,List.length_map,visible_length,ih,choose,Nat.pow_succ,Nat.add_mul]
      ac_rfl

private theorem cons_unique (a : α) {tails : List (List α)} (h : tails.Nodup) :
    (tails.map (a :: ·)).Nodup := h.map _ fun _ _ diff eq => diff (List.cons.inj eq).2

private theorem visible_unique {keys : List Key} {tails : List (List (Option Key))}
    (names : keys.Nodup) (h : tails.Nodup) : (visible keys tails).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun e _ => cons_unique (some e) h, names.imp ?_⟩
  intro e f diff x hx y hy equal
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact diff (Option.some.inj (List.cons.inj equal).1)

theorem schedules_unique {keys : List Key} (names : keys.Nodup) (n k : Nat) :
    (schedules keys n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [schedules]
  | succ n ih =>
    cases k with
    | zero => exact cons_unique none (ih 0)
    | succ k =>
      apply List.nodup_append.mpr
      refine ⟨cons_unique none (ih _),visible_unique names (ih _),?_⟩
      intro x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      cases eq

theorem mem_schedules {keys : List Key} {word : List (Option Key)} :
    word ∈ schedules keys n k ↔ word.length = n ∧ (word.filterMap id).length = k ∧ word.filterMap id ⊆ keys := by
  induction n generalizing word k with
  | zero => cases k <;> cases word <;> simp [schedules]
  | succ n ih =>
    cases word with
    | nil => cases k <;> simp [schedules,visible]
    | cons a tail =>
      cases a <;> cases k <;> simp [schedules,visible,List.cons_subset,ih,and_assoc,and_left_comm,and_comm]

-- The observations of an exact decoder distinguish all schedules, even
-- though every schedule ends at the same version and the same positions.
theorem retained_states [DecidableEq Key] {keys : List Key} (names : keys.Nodup) (driver : Key) (n k v : Nat)
    (store : List (Option Key) → State) (drain : State → List (Nat × Event Key))
    (exactRows : ∀ w ∈ schedules keys n k, drain (store w) = (play driver (home Key) v w).2)
    (states : List State) (covers : ∀ w ∈ schedules keys n k, store w ∈ states) :
    choose n k * keys.length^k ≤ states.length := by
  let words := schedules keys n k
  have distinct : (words.map store).Nodup := List.pairwise_map.mpr <|
    (schedules_unique names n k).imp_of_mem (by
      intro x y hx hy diff equal
      have same : rows v x = rows v y := by
        simpa only [same_endpoint] using (exactRows x hx).symm.trans ((congrArg drain equal).trans (exactRows y hy))
      exact diff (rows_identify ((mem_schedules.mp hx).1.trans (mem_schedules.mp hy).1.symm) same))
  have bound := distinct.length_le_of_subset (l₂ := states) (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact covers w hw)
  simpa [words,schedule_count] using bound

-- Numbering the schedules gives a decoder with exactly this many available
-- codes. This is a representation bound for fixed n, k and keys.
theorem replay_code [DecidableEq Key] (keys : List Key) (n k v : Nat) :
    ∃ (encode : List (Option Key) → Nat) (decode : Nat → List (Nat × Event Key)),
      ∀ w ∈ schedules keys n k,
        encode w < choose n k * keys.length^k ∧ decode (encode w) = rows v w := by
  let words := schedules keys n k
  refine ⟨words.idxOf,fun i => (words[i]?.map (rows v)).getD [],?_⟩
  intro w found
  have inside : words.idxOf w < words.length := List.idxOf_lt_length_of_mem found
  have get : words[words.idxOf w]? = some w := by
    rw [List.getElem?_eq_getElem inside,List.getElem_idxOf]
  exact ⟨by simpa [words,schedule_count] using inside,by simp [get]⟩

end Locus.Replay
