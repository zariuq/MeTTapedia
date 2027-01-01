module

public import Mettapedia.Languages.MeTTa.SpacePlanBasisKinds

/-!
# Typed writes on space plans

An element type is a predicate on the stored rows. An add supplies a
new row and a removal only names a target. Plans may produce several
physical changes for one command, including rows that the caller did
not supply. Closure under these changes is a separate obligation.

The same current contents may satisfy a narrower type. Changing the
accepted type of every possible snapshot requires a stronger implication.
None of these conditions identifies a fixed interpretation of the rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

def Valid (T : α → Prop) (xs : List α) : Prop := ∀ x ∈ xs, T x

def TypedBag (T : α → Prop) (m : Multiset α) : Prop := ∀ x ∈ m, T x

theorem valid_bag (T : α → Prop) (xs : List α) :
    Valid T xs ↔ TypedBag T (bag xs) := by
  simp [Valid, TypedBag, bag]

theorem Valid.perm (h : Valid T xs) (same : bag xs = bag ys) : Valid T ys :=
  (valid_bag ..).mpr (same ▸ (valid_bag ..).mp h)

theorem Valid.read (h : Valid T xs) (P : Plan α) : Valid T (P.read xs) :=
  h.perm (P.read_perm xs).symm

theorem valid_read_iff (P : Plan α) (T : α → Prop) (xs : List α) :
    Valid T (P.read xs) ↔ Valid T xs :=
  ⟨fun h => h.perm (P.read_perm xs), fun h => h.read _⟩

theorem Valid.weaken (h : Valid T xs) (weaker : ∀ a, T a → U a) : Valid U xs :=
  fun a mem => weaker a (h a mem)

theorem valid_single (T : α → Prop) (x : α) : Valid T [x] ↔ T x := by simp [Valid]

theorem valid_append (T : α → Prop) (xs ys : List α) :
    Valid T (xs ++ ys) ↔ Valid T xs ∧ Valid T ys := by
  constructor
  · intro valid
    exact ⟨fun a m => valid a (List.mem_append_left _ m),
      fun a m => valid a (List.mem_append_right _ m)⟩
  · rintro ⟨left, right⟩ a m
    exact (List.mem_append.mp m).elim (left a) (right a)

/-- Retyping performs no edit. Only the present rows need to be accepted.
An empty snapshot can start with any element type. -/
def retype? (U : α → Prop) [DecidablePred U] (xs : List α) : Option (List α) :=
  if xs.all (fun a => decide (U a)) then some xs else none

theorem retype_iff (U : α → Prop) [DecidablePred U] (xs ys : List α) :
    retype? U xs = some ys ↔ Valid U xs ∧ xs = ys := by
  simp [retype?, Valid, List.all_eq_true]

theorem retype_visit (U : α → Prop) [DecidablePred U] (P : Plan α) (xs : List α) :
    retype? U (P.read xs) = some (P.read xs) ↔ Valid U xs := by
  rw [retype_iff, valid_read_iff]
  simp

/-- Only a global widening permits unchecked reuse of every snapshot.
A single occurrence witnesses every failure of the implication. -/
theorem weakening_iff (T U : α → Prop) :
    (∀ xs, Valid T xs → Valid U xs) ↔ ∀ x, T x → U x := by
  constructor
  · intro reuse x hx
    exact (valid_single U x).mp (reuse [x] ((valid_single T x).mpr hx))
  · exact fun weaker _ h => h.weaken weaker

theorem retype_everywhere_iff (T U : α → Prop) [DecidablePred U] :
    (∀ xs, Valid T xs → retype? U xs = some xs) ↔ ∀ x, T x → U x := by
  simp only [retype_iff, and_true, weakening_iff]

/-- Erasing a target cannot by itself introduce a new row. The plan
still has to justify any writes it chooses to do during that erase. -/
inductive Allowed (T : α → Prop) : Command α → Prop where
  | add {x : α} (typed : T x) : Allowed T (.add x)
  | remove (x : α) : Allowed T (.remove x)

theorem allow_writes_iff (T U : α → Prop) :
    (∀ c, Allowed T c → Allowed U c) ↔ ∀ x, T x → U x := by
  constructor
  · intro lift x tx
    have accepted := lift (.add x) (.add tx)
    cases accepted with | add h => exact h
  · intro lift c accepted
    cases accepted with
    | add h => exact .add (lift _ h)
    | remove x => exact .remove x

/-- Every new occurrence emitted during a logical edit respects the type.
This stronger property controls intermediate states as well. -/
def Writes (T : α → Prop) (changes : List (Delta α)) : Prop :=
  ∀ x, Delta.append x ∈ changes → T x

def SafeWrites (T : α → Prop) (P : Plan α) : Prop :=
  ∀ xs, Valid T xs → ∀ c, Allowed T c → Writes T (deltas P xs c)

section Edits

variable [DecidableEq α]

/-- Admissibility for a publicly committed edit. -/
def Closed (T : α → Prop) (P : Plan α) : Prop :=
  ∀ xs, Valid T xs → ∀ c, Allowed T c → Valid T (edit P xs c)

theorem Writes.perform {ds : List (Delta α)} (writes : Writes T ds) (h : Valid T xs) :
    Valid T (ds.foldl Delta.onList xs) := by
  induction ds generalizing xs with
  | nil => exact h
  | cons d ds ih =>
    apply ih (fun a ha => writes a (List.mem_cons_of_mem _ ha))
    cases d with
    | append x =>
      exact (valid_append ..).mpr ⟨h, (valid_single ..).mpr (writes x List.mem_cons_self)⟩
    | erase x => exact fun a ha => h a (List.erase_subset ha)

theorem SafeWrites.closed (h : SafeWrites T P) : Closed T P :=
  fun _ valid c allowed => (h _ valid c allowed).perform valid

theorem Closed.one (h : Closed T P) (laws : E.BagLaws) {s : E.State}
    (valid : Valid T (E.rows s)) (allowed : Allowed T cmd) :
    Valid T (E.rows ((P.over E).step s cmd)) :=
  (h _ valid cmd allowed).perm ((bag_carries laws).one P s cmd).symm

theorem Closed.history (h : Closed T P) (laws : E.BagLaws) {s : E.State}
    (valid : Valid T (E.rows s)) {cs : List (Command α)} (allowed : ∀ c ∈ cs, Allowed T c) :
    Valid T (E.rows (cs.foldl (P.over E).step s)) := by
  induction cs generalizing s with
  | nil => exact valid
  | cons c cs ih =>
    exact ih (h.one laws valid (allowed c List.mem_cons_self))
      (fun a mem => allowed _ (List.mem_cons_of_mem _ mem))

theorem Closed.observation (h : Closed T P) (laws : E.BagLaws) {s : E.State}
    (valid : Valid T (E.rows s)) {cs : List (Command α)} (allowed : ∀ c ∈ cs, Allowed T c) :
    Valid T ((P.over E).behaviourFrom s cs) :=
  (h.history laws valid allowed).read P

theorem Closed.initial (h : Closed T P) (laws : E.BagLaws)
    {cs : List (Command α)} (allowed : ∀ c ∈ cs, Allowed T c) :
    Valid T ((P.over E).behaviour cs) :=
  h.observation laws (s := E.empty) (by simp [Valid, laws.rows_empty]) allowed

/-- One command on the list implementation is a complete test for the
type invariant over all engines and arbitrarily long admitted edits. -/
theorem closed_iff (T : α → Prop) (P : Plan α) :
    Closed T P ↔
      ∀ F : Engine.{u,u} α, F.BagLaws → ∀ s, Valid T (F.rows s) →
        ∀ cs, (∀ c ∈ cs, Allowed T c) → Valid T ((P.over F).behaviourFrom s cs) := by
  constructor
  · exact fun h _ laws _ valid _ allowed => h.observation laws valid allowed
  · intro all xs valid cmd allowed
    have seen := all (listEngine α) listEngine_logLaws.bagLaws xs valid [cmd]
      (by simpa using allowed)
    have raw := (valid_read_iff P T _).mp seen
    exact raw.perm ((bag_carries listEngine_logLaws.bagLaws).one P xs cmd)

/-- Each step may select a different plan. The proof does not assume that
plans agree on row ordering or multiplicity. -/
theorem mixed (laws : E.BagLaws) {s : E.State} (valid : Valid T (E.rows s))
    (schedule : List (Plan α × Command α))
    (safe : ∀ pair ∈ schedule, Closed T pair.1 ∧ Allowed T pair.2) :
    Valid T (E.rows (schedule.foldl (fun state pair => (pair.1.over E).step state pair.2) s)) := by
  induction schedule generalizing s with
  | nil => exact valid
  | cons pair rest ih =>
    have step := safe _ List.mem_cons_self
    exact ih (step.1.one laws valid step.2) (fun _ m => safe _ (List.mem_cons_of_mem _ m))

omit [DecidableEq α] in
theorem bag_writes (T : α → Prop) : SafeWrites T bagPlan := by
  intro xs valid c accepted
  cases accepted with
  | add ok => simpa [Writes, deltas, bagPlan] using ok
  | remove => simp [Writes, deltas, bagPlan]

theorem log_admission (T : α → Prop) (laws : E.LogLaws)
    {s : E.State} (valid : Valid T (E.rows s)) {cs : List (Command α)}
    (allowed : ∀ c ∈ cs, Allowed T c) :
    Valid T ((bagPlan.over E).behaviourFrom s cs) :=
  (bag_writes T).closed.observation laws.bagLaws valid allowed

theorem set_writes (T : α → Prop) : SafeWrites T setPlan := by
  intro xs valid c accepted
  cases accepted with
  | @add x ok => by_cases present : x ∈ xs <;> simp [Writes, deltas, setPlan, present, ok]
  | remove => simp [Writes, deltas, setPlan]

omit [DecidableEq α] in
theorem oblivious_set_writes (T : α → Prop) : SafeWrites T obliviousSetPlan := by
  intro xs valid c accepted
  cases accepted with
  | add ok => simpa [Writes, deltas, obliviousSetPlan] using ok
  | remove => simp [Writes, deltas, obliviousSetPlan]

omit [DecidableEq α] in
theorem priority_writes (T : α → Prop) (r : α → α → Prop) [DecidableRel r] :
    SafeWrites T (priorityPlan r) := by
  intro xs valid c accepted
  cases accepted with
  | add ok => simpa [Writes, deltas, priorityPlan] using ok
  | remove => simp [Writes, deltas, priorityPlan]

end Edits

end Mettapedia.Languages.MeTTa.TypedSpacePlan
