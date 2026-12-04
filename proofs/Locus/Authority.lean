import Locus.Protocol

namespace Locus

-- A candidate belongs to a lane for one invocation. A close reserve belongs
-- to a watch generation. The lane's seal address is fixed by provisioning.
structure Rights (Owner Watch : Type) where
  lease : Owner → Option Watch
  intent : Owner → Cut Watch

def Rights.Permits (r : Rights Owner Watch) (actor charge : Owner) : Prop :=
  charge = actor ∨ ∃ w, r.lease charge = some w ∧
    (r.intent actor = .activate w ∨ r.intent actor = .close w)

def Rights.Publishes (r : Rights Owner Watch) (actor charge : Owner) : Cut Watch → Prop
  | .close w => r.lease charge = some w
  | _ => charge = actor

def Pending (writers : List (Owner × Writer)) (o : Owner) : Prop :=
  ∃ c, (o,c) ∈ writers ∧ c.phase ≠ .returned

def Registered (s : Shared Reader Watch) (w : Watch) : Prop := ∃ win, s.watches w = some win

def OpenWatch (s : Shared Reader Watch) (w : Watch) : Prop :=
  ∃ win, s.watches w = some win ∧ win.closed = none

def Reserved (lease : Owner → Option Watch) (m : Machine Slot Owner Reader Watch Value Op) : Prop :=
  ∀ w, OpenWatch m.shared w → ∃ i o, lease o = some w ∧ (m.store.cells i).owner = some o

def Backed (r : Rights Owner Watch) (m : Protocol Slot Owner Reader Watch Value Op) : Prop :=
  ∀ i o, (m.machine.store.cells i).owner = some o →
    match r.lease o with
    | none => Pending m.writers o
    | some w => Registered m.machine.shared w ∨
        ∃ a, Pending m.writers a ∧ r.intent a = .activate w

-- The frame rule covers both private data and the draft. The return check
-- applies to the selected call, including refusal before any publication.
structure WriterAccess (r : Rights Owner Watch) (actor : Owner) (next : Writer)
    (m n : Machine Slot Owner Reader Watch Value Op) : Prop where
  lane : r.lease actor = none
  frame : ∀ i o, ¬ r.Permits actor o →
    ((m.store.cells i).owner = some o ∨ (n.store.cells i).owner = some o) →
    n.store.cells i = m.store.cells i ∧ n.drafts i = m.drafts i
  returned : next.phase = .returned → ∀ i, (n.store.cells i).owner ≠ some actor
  reserve : ∀ i o w, (n.store.cells i).owner = some o → r.Permits actor o →
    r.lease o = some w → Registered n.shared w ∨
      (next.phase ≠ .returned ∧ r.intent actor = .activate w)

theorem pending_other {a o : Owner} (other : o ≠ a) (front back : List (Owner × Writer)) :
    Pending (front ++ (a,old)::back) o → Pending (front ++ (a,next)::back) o := by
  rintro ⟨c,h,pending⟩
  exact ⟨c,by simpa [List.mem_append,List.mem_cons,other] using h,pending⟩

theorem writer_preserves_backing (r : Rights Owner Watch) (a : Owner)
    (m n : Machine Slot Owner Reader Watch Value Op) (front back : List (Owner × Writer))
    (access : WriterAccess r a next m n)
    (prior : Backed r ⟨m,front ++ (a,old)::back⟩)
    (kept : ∀ w, Registered m.shared w → Registered n.shared w) :
    Backed r ⟨n,front ++ (a,next)::back⟩ := by
  intro i o held
  have live (pending : next.phase ≠ .returned) : Pending (front ++ (a,next)::back) a :=
    ⟨next,by simp,pending⟩
  by_cases permit : r.Permits a o
  · cases tag : r.lease o with
    | none =>
      have eq : o = a := permit.resolve_right (by rintro ⟨w,h,_⟩; simp_all)
      subst o
      exact live (fun done => access.returned done i held)
    | some w =>
      rcases access.reserve i o w held permit tag with registered | ⟨pending,intent⟩
      · exact Or.inl registered
      · exact Or.inr ⟨a,live pending,intent⟩
  · have oldHeld : (m.store.cells i).owner = some o := by
      rw [←(access.frame i o permit (.inr held)).1]; exact held
    have was := prior i o oldHeld
    have other : o ≠ a := fun eq => permit (.inl eq)
    cases tag : r.lease o <;> simp only [tag] at was ⊢
    · exact pending_other other front back was
    · rcases was with present | ⟨opener,pending,intent⟩
      · exact Or.inl (kept _ present)
      · have diff : opener ≠ a := by
          rintro rfl
          exact permit (.inr ⟨_,tag,.inl intent⟩)
        exact Or.inr ⟨opener,pending_other diff front back pending,intent⟩

theorem initial_backing [DecidableEq Slot] (r : Rights Owner Watch) (slot : Slot)
    (value : Value) (writers : List (Owner × Writer)) :
    Backed r (⟨Machine.initial slot value,writers⟩ : Protocol Slot Owner Reader Watch Value Op) := by
  intro i o held
  by_cases same : i = slot <;> simp [Machine.initial,Store.initial,same] at held

theorem registered_cut [DecidableEq Watch] (s : Shared Reader Watch) (c : Cut Watch) :
    Registered s w → Registered (c.apply s) w := by
  rintro ⟨win,found⟩
  cases c with
  | keep | region => exact ⟨win,found⟩
  | activate who =>
    by_cases eq : w = who <;> simp [Registered,Cut.apply,Locus.set,eq,found]
  | close who =>
    by_cases eq : w = who
    · subst who; simp [Registered,Cut.apply,Locus.set,found]
    · simp [Registered,Cut.apply,Locus.set,eq,found]
  | «seal» => simp [Registered,Cut.apply,found]

theorem backing_environment (r : Rights Owner Watch) {m n : Machine Slot Owner Reader Watch Value Op}
    (prior : Backed r ⟨m,writers⟩)
    (owners : ∀ i o, (n.store.cells i).owner = some o → (m.store.cells i).owner = some o)
    (kept : ∀ i o w, (n.store.cells i).owner = some o → r.lease o = some w →
      Registered m.shared w → Registered n.shared w) :
    Backed r ⟨n,writers⟩ := by
  intro i o held
  have old := prior i o (owners i o held)
  cases tag : r.lease o <;> simp only [tag] at old ⊢
  · exact old
  · exact old.imp (kept i o _ held tag) id

theorem publication_permitted (r : Rights Owner Watch) (intent : r.intent a = c)
    (charge : r.Publishes a o c) : r.Permits a o := by
  cases c with
  | close w => exact .inr ⟨w,charge,.inr intent⟩
  | _ => exact .inl charge

theorem registered_target [DecidableEq Watch] (s : Shared Reader Watch) {c : Cut Watch}
    (enabled : c.Enabled s) (target : c = .activate w ∨ c = .close w) :
    Registered (c.apply s) w := by
  rcases target with h | h <;> subst c
  · exact ⟨⟨s.root,s.root,none⟩,by simp [Cut.apply,Locus.set]⟩
  · obtain ⟨win,found,_⟩ := enabled
    exact ⟨{win with closed := some s.root},by simp [Cut.apply,Locus.set,found]⟩

-- Publishing releases ownership of the selected cell. If a call publishes
-- its watch's reserved frame, it must have no separate ordinary candidate.
theorem commit_access [DecidableEq Slot] [DecidableEq Watch]
    (r : Rights Owner Watch) (m : Machine Slot Owner Reader Watch Value Op) (a : Owner)
    (i : Slot) (d : Draft Owner Op) (c : Cut Watch) (lane : r.lease a = none)
    (safe : m.Safe apply) (draft : m.drafts i = some d)
    (intent : r.intent a = c) (charge : r.Publishes a d.owner c) (enabled : c.Enabled m.shared)
    (borrowed : d.owner ≠ a → ∀ j, (m.store.cells j).owner ≠ some a) :
    WriterAccess r a ⟨m.store.root,.returned⟩ m ((m.commit apply i d c.seals).cut c) := by
  have held := (safe.prepared i d draft).1
  have permits := publication_permitted r intent charge
  constructor
  · exact lane
  · intro j o forbidden owned
    by_cases same : j = i
    · subst j
      rcases owned with before | after
      · cases Option.some.inj (held.symm.trans before); exact False.elim (forbidden permits)
      · simp [Machine.cut,Machine.commit,Store.commit,Locus.set] at after
    · simp [Machine.cut,Machine.commit,Store.commit,Locus.set,same]
  · intro _ j own
    by_cases same : j = i
    · subst j; simp [Machine.cut,Machine.commit,Store.commit,Locus.set] at own
    · have old : (m.store.cells j).owner = some a := by
        simpa [Machine.cut,Machine.commit,Store.commit,Locus.set,same] using own
      by_cases mine : d.owner = a
      · rw [mine] at held; exact same (safe.physical.exclusive j i a old held)
      · exact borrowed mine j old
  · intro j o w own permit tag
    rcases permit with eq | ⟨who,kind,role⟩
    · subst o; simp_all
    · cases Option.some.inj (kind.symm.trans tag)
      apply Or.inl
      apply registered_target
        (m.commit apply i d c.seals).shared ((cut_enabled_commit c m i d).mpr enabled)
      rwa [←intent]

theorem abort_candidate_clear [DecidableEq Slot] (s : Store Slot Owner Value) (safe : s.Safe)
    (owned : (s.cells i).owner = some o) :
    ∀ j, ((s.reuse i ⟨.free,(s.cells i).payload,none⟩).cells j).owner ≠ some o := by
  intro j
  by_cases same : j = i
  · simp [Store.reuse,Locus.set,same]
  · intro remains
    exact same (safe.exclusive j i o (by simpa [Store.reuse,Locus.set,same] using remains) owned)

-- A refusal may return immediately with no candidate, or abort its owned
-- candidate. Any close reservation of a failed Watch is returned first.
theorem abort_access [DecidableEq Slot] (r : Rights Owner Watch)
    (m : Machine Slot Owner Reader Watch Value Op) (i : Slot) (a : Owner) (next : Writer)
    (lane : r.lease a = none) (safe : m.store.Safe) (held : (m.store.cells i).owner = some a)
    (leases : ∀ j o w, (m.store.cells j).owner = some o → r.Permits a o →
      r.lease o = some w → Registered m.shared w) :
    WriterAccess r a next m (m.reuse i ⟨.free,(m.store.cells i).payload,none⟩ m.shared) := by
  constructor
  · exact lane
  · intro j o forbidden owns
    by_cases same : j = i
    · subst j
      rcases owns with old | new
      · exact False.elim (forbidden (.inl (Option.some.inj (old.symm.trans held))))
      · simp [Machine.reuse,Store.reuse,Locus.set] at new
    · simp [Machine.reuse,Store.reuse,Locus.set,same]
  · exact fun _ => abort_candidate_clear m.store safe held
  · intro j o w owns permit tag
    by_cases eq : j = i
    · subst j; simp [Machine.reuse,Store.reuse,Locus.set] at owns
    · exact Or.inl (leases j o w (by simpa [Machine.reuse,Store.reuse,Locus.set,eq] using owns) permit tag)

end Locus
