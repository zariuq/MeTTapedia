module

public import Mettapedia.Languages.MeTTa.SpaceKindEngine

/-!
# Changing the plan of a live space

The engine laws describe individual deltas. A plan chooses a sequence of
deltas from its current rows. Even when two stores contain the same bag,
that choice may reveal an order the engine makes no promise to preserve.

The criterion here applies at an arbitrary nonempty cut as well as an empty
one. Check the observer and the *effect* of each edit on the common view,
including preservation of any representation invariant such as unique
keys. These two local conditions are necessary and sufficient on the list
engine and lift to any pair of engines carrying the required laws.
Clients may use their reads in choosing subsequent edits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpacePlanBasis

open SpaceKindEngine
open SpaceKindRefinement
open SpaceKindTheories (matchView)

universe u v w i j k
variable {α : Type u} {S : Type i} {O : Type j} {C : Type k}

def deltas (P : Plan α) (rows : List α) : Command α → List (Delta α)
  | .add x => P.add rows x
  | .remove x => P.remove rows x

def bag (rows : List α) : Multiset α := rows

variable [DecidableEq α]

/-- Reference effect on a current list. Any number of engine deltas
may implement one public command. -/
def edit (P : Plan α) (rows : List α) (cmd : Command α) : List α :=
  (deltas P rows cmd).foldl Delta.onList rows

/-- Which observations of the raw store evolve as on a list? -/
def Carries (E : Engine.{u, v} α) (view : List α → S) :=
  ∀ s ds, view (E.rows (E.perform s ds)) = view (ds.foldl Delta.onList (E.rows s))

variable {E : Engine.{u, v} α} {F : Engine.{u, w} α}
    {view : List α → S} {domain : Set S} {read : List α → O} {P R : Plan α}

theorem log_carries (h : E.LogLaws) (view : List α → S) : Carries E view :=
  fun s ds => congrArg view (Engine.rows_perform_log h s ds)

theorem edits_bag (rows : List α) (ds : List (Delta α)) :
    bag (ds.foldl Delta.onList rows) = ds.foldl Delta.onBag (bag rows) := by
  induction ds generalizing rows with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    cases d with
    | append x => exact SpaceKindTheories.coe_append_singleton rows x
    | erase x => exact (Multiset.coe_erase rows x).symm

theorem bag_carries (h : E.BagLaws) : Carries E bag := by
  intro s ds
  rw [edits_bag]
  exact Engine.rows_perform_bag h s ds

theorem Carries.one (h : Carries E view) (P : Plan α) (s : E.State) (cmd : Command α) :
    view (E.rows ((P.over E).step s cmd)) = view (edit P (E.rows s) cmd) := by
  cases cmd <;> exact h s _

/-- A reader and an edit are separate obligations. For example, an
unordered read can still be followed by an order-sensitive edit. -/
structure StepLaw (P R : Plan α) (view : List α → S) (domain : Set S) (read : List α → O) :
    Prop where
  reads : ∀ xs ys, view xs ∈ domain → view xs = view ys → read (P.read xs) = read (R.read ys)
  edits : ∀ xs ys, view xs ∈ domain → view xs = view ys → ∀ cmd,
    view (edit P xs cmd) ∈ domain ∧ view (edit P xs cmd) = view (edit R ys cmd)

/-- The same invariant supports switching back, even when the sequence
of engine operations to implement a command differs. -/
theorem StepLaw.symm (h : StepLaw P R view domain read) :
    StepLaw R P view domain read := by
  constructor
  · intro xs ys valid same
    exact (h.reads ys xs (same ▸ valid) same.symm).symm
  · intro xs ys valid same cmd
    obtain ⟨next,eq⟩ := h.edits ys xs (same ▸ valid) same.symm cmd
    exact ⟨eq ▸ next,eq.symm⟩

theorem StepLaw.trans {T : Plan α} (first : StepLaw P R view domain read)
    (second : StepLaw R T view domain read) : StepLaw P T view domain read := by
  constructor
  · intro xs ys valid same
    exact (first.reads _ _ valid rfl).trans (second.reads _ _ valid same)
  · intro xs ys valid same cmd
    obtain ⟨next,eq⟩ := first.edits _ _ valid rfl cmd
    exact ⟨next,eq.trans (second.edits _ _ valid same cmd).2⟩

theorem StepLaw.observe {B : Type*} (h : StepLaw P R view domain read) (f : O → B) :
    StepLaw P R view domain (f ∘ read) :=
  ⟨fun _ _ ok same => congrArg f (h.reads _ _ ok same),h.edits⟩

/-- Agreement is required on every future edit history and includes
the state invariant for subsequent switches. -/
def Preserves (P R : Plan α) (view : List α → S) (domain : Set S) (read : List α → O)
    (E : Engine.{u, v} α) (F : Engine.{u, w} α) :=
  ∀ (s : E.State) (t : F.State),
    view (E.rows s) ∈ domain → view (E.rows s) = view (F.rows t) →
    ∀ history : List (Command α),
      let a := history.foldl (P.over E).step s
      let b := history.foldl (R.over F).step t
      view (E.rows a) ∈ domain ∧ view (E.rows a) = view (F.rows b) ∧
        read ((P.over E).behaviourFrom s history) = read ((R.over F).behaviourFrom t history)

theorem StepLaw.next (h : StepLaw P R view domain read)
    (left : Carries E view) (right : Carries F view) {s : E.State} {t : F.State}
    (valid : view (E.rows s) ∈ domain) (same : view (E.rows s) = view (F.rows t)) (cmd : Command α) :
    view (E.rows ((P.over E).step s cmd)) ∈ domain ∧
      view (E.rows ((P.over E).step s cmd)) = view (F.rows ((R.over F).step t cmd)) := by
  rw [left.one,right.one]
  exact h.edits _ _ valid same cmd

theorem StepLaw.preserves (h : StepLaw P R view domain read)
    (left : Carries E view) (right : Carries F view) :
    Preserves P R view domain read E F := by
  intro s t valid same history
  induction history generalizing s t with
  | nil => exact ⟨valid,same,h.reads _ _ valid same⟩
  | cons cmd rest ih =>
    obtain ⟨ok,eq⟩ := h.next left right valid same cmd
    exact ih _ _ ok eq

/-- Empty and single-command continuations on the list engine are
complete tests, quantified over all related starting rows. -/
theorem reference_iff :
    Preserves P R view domain read (listEngine α) (listEngine α) ↔
      StepLaw P R view domain read := by
  have law := log_carries (listEngine_logLaws (α := α)) view
  constructor
  · intro all
    constructor
    · exact fun xs ys valid same => (all xs ys valid same []).2.2
    · intro xs ys valid same cmd
      have result := all xs ys valid same [cmd]
      have one (A : Plan α) (zs : List α) :
          view ((listEngine α).rows ((A.over (listEngine α)).step zs cmd)) =
            view (edit A zs cmd) := law.one A zs cmd
      rw [← one P xs,← one R ys]
      exact ⟨result.1,result.2.1⟩
  · exact fun h => h.preserves law law

/-- The order-independent basis. A list is itself a bag engine, so
the local criterion is also necessary for unrestricted engine choice. -/
theorem bags_iff {domain : Set (Multiset α)} :
    (∀ E F : Engine.{u, u} α, E.BagLaws → F.BagLaws →
      Preserves P R bag domain read E F) ↔ StepLaw P R bag domain read :=
  ⟨fun all => reference_iff.mp (all _ _ listEngine_logLaws.bagLaws listEngine_logLaws.bagLaws),
    fun h _ _ e f => h.preserves (bag_carries e) (bag_carries f)⟩

/-- For a log, the common view can retain the complete list. -/
theorem logs_iff {domain : Set (List α)} :
    (∀ E F : Engine.{u, u} α, E.LogLaws → F.LogLaws →
      Preserves P R id domain read E F) ↔ StepLaw P R id domain read :=
  ⟨fun all => reference_iff.mp (all _ _ listEngine_logLaws listEngine_logLaws),
    fun h _ _ e f => h.preserves (log_carries e id) (log_carries f id)⟩

theorem StepLaw.matches {domain : Set (Multiset α)} (h : StepLaw P R bag domain read)
    (left : E.BagLaws) (right : F.BagLaws) {s : E.State} {t : F.State}
    (valid : bag (E.rows s) ∈ domain) (same : bag (E.rows s) = bag (F.rows t))
    (history : List (Command α)) {β : Type*} (answers : α → List β) :
    matchView answers (bag ((P.over E).behaviourFrom s history)) =
      matchView answers (bag ((R.over F).behaviourFrom t history)) := by
  have future := h.preserves (bag_carries left) (bag_carries right) s t valid same history
  exact congrArg (matchView answers) ((P.read_perm _).trans (future.2.1.trans (R.read_perm _).symm))

/-- The control state can remember prior answers and select the next
edit from the current observation. -/
def advance (P : Plan α) (E : Engine.{u, v} α) (read : List α → O)
    (choose : C → O → C × Command α) (x : C × E.State) : C × E.State :=
  let step := choose x.1 (read ((P.over E).observe x.2))
  (step.1,(P.over E).step x.2 step.2)

theorem StepLaw.adaptive (h : StepLaw P R view domain read)
    (left : Carries E view) (right : Carries F view) {s : E.State} {t : F.State}
    (valid : view (E.rows s) ∈ domain) (same : view (E.rows s) = view (F.rows t))
    (choose : C → O → C × Command α) (c : C) (n : Nat) :
    let a := (advance P E read choose)^[n] (c,s)
    let b := (advance R F read choose)^[n] (c,t)
    a.1 = b.1 ∧ view (E.rows a.2) ∈ domain ∧ view (E.rows a.2) = view (F.rows b.2) ∧
      read ((P.over E).observe a.2) = read ((R.over F).observe b.2) := by
  induction n generalizing c s t with
  | zero => exact ⟨rfl,valid,same,h.reads _ _ valid same⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have answer : read ((P.over E).observe s) = read ((R.over F).observe t) :=
      h.reads _ _ valid same
    simp only [advance,answer]
    let choice := choose c (read ((R.over F).observe t))
    obtain ⟨ok,eq⟩ := h.next left right valid same choice.2
    exact ih ok eq choice.1

end Mettapedia.Languages.MeTTa.SpacePlanBasis
