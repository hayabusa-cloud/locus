import Locus.Region
import Locus.Replay
import Locus.Rows
import Locus.Capacity

namespace Locus.Frontier

private def interval (left wide : Bool) (i : Fin d) : Interval :=
  if i.val = 0 then ⟨if left then -3 else -2, if wide then 0 else -1⟩ else ⟨-10,10⟩

private def region (d : Nat) (left wide : Bool) : ClosedShape d :=
  .box (interval left wide) (by intro i; cases left <;> cases wide <;> simp [interval] <;> split <;> decide)

private def point (d : Nat) (right : Bool) : ClosedShape d :=
  .ball (fun i => if i.val = 0 then (if right then 2 else -2) else 0) 0

private def scene (d : Nat) (left wide : Bool) : Indexed Bool Unit (ClosedShape d) :=
  ⟨⟨fun i => some (point d i),fun _ => region d left wide⟩,[false,true]⟩

private def work (d : Nat) (left wide toggle : Bool) :=
  spatialVisits (ClosedShape.geometry d) 1 ClosedShape.intersects () (scene d left wide)
    (.region () (region d (!left) (if toggle then !wide else wide)))

theorem native_successor (d : Nat) (left wide toggle : Bool) :
    let next := if toggle then !wide else wide
    spatialApply (scene d left wide).state (.region () (region d (!left) next)) =
      (scene d (!left) next).state := by
  dsimp [scene,spatialApply,set]
  congr 1

theorem native_move (dim : d = 2 ∨ d = 3) (left wide toggle : Bool) :
    work d left wide toggle = (if toggle then [none,none,none] else [none]) ∧
      (point d false).intersects (region d left wide) = true ∧
      (point d true).intersects (region d left wide) = false ∧
      region d left wide ≠ region d (!left) (if toggle then !wide else wide) := by
  have diff (pos : 0 < d) (a b c : Bool) :
      region d a b ≠ region d (!a) c := by
    intro eq
    have lo := congrArg (fun (s : ClosedShape d) => (s.bounds ⟨0,pos⟩).lo) eq
    cases a <;> simp [region,ClosedShape.bounds,interval] at lo
  rcases dim with rfl | rfl <;> refine ⟨?_,?_,?_,diff (by decide) left wide _⟩ <;>
    cases left <;> cases wide <;> cases toggle <;> decide

theorem native_legal (dim : d = 2 ∨ d = 3) (a b : Bool) :
    (region d a b).Admissible ∧ (point d a).Admissible := by
  constructor
  · intro i
    change -(limit : Int) ≤ (interval a b i).lo ∧ (interval a b i).hi ≤ limit
    cases a <;> cases b <;> by_cases h : i.val = 0 <;> simp [interval,h,limit] <;> decide
  · refine ⟨?_,by decide⟩
    intro i
    rcases dim with rfl | rfl <;> cases a <;> by_cases h : i.val = 0 <;> simp [h,limit] <;> decide

abbrev Word := List (Option Unit)

private def flip : Nat → Bool → Bool
  | 0, b => b
  | n+1, b => flip n (!b)

-- Advance Through only on the last charged visit of each version.
private def charges (v : Nat) (xs : List (Option R)) :=
  List.replicate (xs.length-1) v ++ [v+1]

def run (d : Nat) (left wide : Bool) (v : Nat) : Word → (Bool × Bool) × List Nat
  | [] => ((left,wide),[])
  | x :: tail =>
    let later := run d (!left) (if x.isSome then !wide else wide) (v+1) tail
    (later.1,charges v (work d left wide x.isSome) ++ later.2)

def through (v : Nat) : Word → List Nat
  | [] => []
  | none :: tail => (v+1) :: through (v+1) tail
  | some () :: tail => v :: v :: (v+1) :: through (v+1) tail

-- The final region depends only on length and the number of long visits.
-- All intermediate regions in this execution contain exactly the left point.
theorem native_trace (dim : d = 2 ∨ d = 3) (w : Word) (a b : Bool) (v : Nat) :
    run d a b v w = ((flip w.length a,flip (w.filterMap id).length b),through v w) := by
  induction w generalizing a b v with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [run,ih,(native_move dim ..).1,through,charges,flip,List.replicate_succ]

theorem through_identifies {x y : Word} (same : through v x = through v y) : x = y := by
  induction x generalizing y v with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys => cases b <;> simp [through] at same
  | cons a xs ih =>
    cases y with
    | nil => cases a <;> simp [through] at same
    | cons b ys =>
      cases a <;> cases b <;> simp_all [through] <;> exact ih same

-- This allocator represents one uncontended writer, a stable current address
-- and distinct owed versions. A short version adds no history obligation.
abbrev Pool := Frames.Address × List Frames.Address

private def take (p : Pool) :=
  claimFirst (fun i => decide (i ∉ p.1 :: p.2)) (List.finRange 4)

def publish (p : Pool) : Word → Option Pool
  | [] => some p
  | x :: xs => (take p).bind fun i => publish (i,if x.isSome then i::p.2 else p.2) xs

private theorem spare (p : Pool) (room : p.2.length ≤ 2) : ∃ i, take p = some i := by
  have unused : ∃ i : Fin 4, i ∉ p.1 :: p.2 := by
    apply Classical.byContradiction
    intro no
    have incl : List.finRange 4 ⊆ p.1 :: p.2 := fun i _ => Classical.byContradiction fun outside => no ⟨i,outside⟩
    have size := (List.nodup_finRange 4).length_le_of_subset incl
    simp only [List.length_finRange,List.length_cons] at size
    omega
  obtain ⟨i,free⟩ := unused
  obtain ⟨j,found,_⟩ := admission_progress (fun j => decide (j ∉ p.1 :: p.2))
    (List.finRange 4) ⟨i,List.mem_finRange i,decide_eq_true free⟩
  exact ⟨j,found⟩

theorem four_frames (w : Word) (p : Pool) (room : p.2.length + (w.filterMap id).length ≤ 2) :
    ∃ q, publish p w = some q ∧ q.2.length = p.2.length + (w.filterMap id).length := by
  induction w generalizing p with
  | nil => exact ⟨p,by simp [publish],by simp⟩
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons,id_eq,List.length_cons] at room ⊢
    · obtain ⟨i,ok⟩ := spare p (by omega)
      obtain ⟨q,rest,len⟩ := ih (i,p.2) room
      exact ⟨q,by simpa [publish,ok] using rest,len⟩
    · obtain ⟨i,ok⟩ := spare p (by omega)
      obtain ⟨q,rest,len⟩ := ih (i,i::p.2) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room)
      exact ⟨q,by simpa [publish,ok] using rest,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len⟩

theorem four_full : ∀ head : Frames.Address,
    (publish (head,[]) [some (),some (),some (),none]).isSome ∧
    publish (head,[]) [some (),some (),some (),none,none] = none := by decide

-- Every member of this family must actually be admitted before it imposes
-- an information cost. The native shape path and the four addresses agree.
theorem retained_states (dim : d = 2 ∨ d = 3) (n k v : Nat) (p : Pool) (room : p.2.length + k ≤ 2)
    (encode : Word → Fin m) (decode : Fin m → List Nat)
    (correct : ∀ w ∈ Replay.schedules [()] n k, (publish p w).isSome →
      decode (encode w) = (run d false false v w).2) : Replay.choose n k ≤ m := by
  let words := Replay.schedules [()] n k
  have codes : (words.map encode).Nodup := List.pairwise_map.mpr <|
    (Replay.schedules_unique (by simp : [()].Nodup) n k).imp_of_mem (by
      intro x y hx hy diff eq
      have exactOn (w : Word) (inFamily : w ∈ words) : decode (encode w) = through v w := by
        have count := (Replay.mem_schedules.mp inFamily).2.1
        obtain ⟨q,accepted,_⟩ := four_frames w p (by simpa [count] using room)
        simpa [native_trace dim] using correct w inFamily (by simp [accepted])
      exact diff (through_identifies ((exactOn x hx).symm.trans ((congrArg decode eq).trans (exactOn y hy)))))
  have size := codes.length_le_of_subset (l₂ := List.finRange m) (fun i _ => List.mem_finRange i)
  simpa [words,Replay.schedule_count] using size

theorem exact_code (dim : d = 2 ∨ d = 3) (n k v : Nat) :
    ∃ (encode : Word → Nat) (decode : Nat → List Nat), ∀ w ∈ Replay.schedules [()] n k,
      encode w < Replay.choose n k ∧ decode (encode w) = (run d false false v w).2 := by
  let words := Replay.schedules [()] n k
  refine ⟨words.idxOf,fun i => (words[i]?.map (through v)).getD [],?_⟩
  intro w found
  have inside : words.idxOf w < words.length := List.idxOf_lt_length_of_mem found
  have get : words[words.idxOf w]? = some w := by rw [List.getElem?_eq_getElem inside,List.getElem_idxOf]
  exact ⟨by simpa [words,Replay.schedule_count] using inside,by simp [get,native_trace dim]⟩

end Locus.Frontier
