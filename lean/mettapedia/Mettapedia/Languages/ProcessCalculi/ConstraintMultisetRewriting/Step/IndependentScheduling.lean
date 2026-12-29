module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Independence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RaceReadouts
public import Mettapedia.Logic.Relation.IndependentNormalization

/-!
# Scheduling on state classes of the higher-order step

A plan marks each actual firing as selected or assigns it a visible
event. Marks are invariant under transport, and an admitted residual
retains its mark. Two selected firings can have the same effect or
be independent. Across the boundary, both orders have to be admitted,
and a visible action cannot introduce the first selected firing.

These are obligations on firings with their captured terms, occurrences
and frame changes. They imply the interchange laws on state classes and
justify finishing selected work before collecting the other answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Transport

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.StrategyNeed (results Terminates)
open Mettapedia.Logic.Relation.IndependentNormalization (joint Cyclic)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search
namespace Scheduling

universe uO uT uH uOcc uS uF uI uE

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {P : Step X O State Firing}
  (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P)

/-- Selected firings are marked none. Visible marks can carry the site,
an input, or any data preserved when the firing is moved. -/
structure Plan (Event : Type uE) where
  mark : {s : State} → Firing s → Option Event
  moved : ∀ {s t : State} (i : T.Iso s t) (f : Firing s), mark (T.move i f) = mark f
  retained : ∀ {s : State} (f : Firing s) (h : P.Admits f) (g : Firing s),
    P.Admits g → P.Admits (T.residual f h g) → mark (T.residual f h g) = mark g

namespace Plan

variable {T} {Event : Type uE} (D : Plan T Event)

structure Valid : Prop where
  selected : ∀ {s : State} (f g : Firing s) (a : P.Admits f) (b : P.Admits g),
    D.mark f = none → D.mark g = none →
      T.Same (P.result f a) (P.result g b) ∨ T.Independent s f g
  mixed : ∀ {s : State} (f g : Firing s), P.Admits f → P.Admits g →
    D.mark f = none → D.mark g ≠ none → T.Independent s f g
  prior : ∀ {s : State} (f : Firing s) (a : P.Admits f), D.mark f ≠ none →
    ∀ g : Firing (P.result f a), P.Admits g → D.mark g = none →
      ∃ old : Firing s, P.Admits old ∧ D.mark old = none

/-- A labelled edge on classes, witnessed by an actual firing. -/
def edge (x : T.StateClass) (label : Option Event) (y : T.StateClass) : Prop :=
  ∃ (s : State) (f : Firing s) (a : P.Admits f), StateClass.mk T s = x ∧
    D.mark f = label ∧ StateClass.mk T (P.result f a) = y

def early (x y : T.StateClass) := D.edge x none y
def late (x : T.StateClass) (e : Event) (y : T.StateClass) := D.edge x (some e) y
def remaining := Mettapedia.Logic.Relation.IndependentNormalization.residual D.late

/-- Every representative realizes the same labelled edges. -/
theorem edge_at {s : State} {e : Option Event} {y : T.StateClass} :
    D.edge (StateClass.mk T s) e y ↔
      ∃ (f : Firing s) (a : P.Admits f), D.mark f = e ∧ StateClass.mk T (P.result f a) = y := by
  constructor
  · rintro ⟨t, f, admitted, eq, label, rfl⟩
    obtain ⟨i⟩ := (StateClass.mk_eq_mk_iff T).mp eq
    exact ⟨T.move i f, (T.admits_move i f).mpr admitted, (D.moved i f).trans label,
      (StateClass.mk_eq_mk_iff T).mpr ⟨T.symm (T.result_move i f admitted)⟩⟩
  · rintro ⟨f, admitted, label, rfl⟩
    exact ⟨s, f, admitted, rfl, label, rfl⟩

theorem joint_at {s : State} {y : T.StateClass} :
    joint D.early D.late (StateClass.mk T s) y ↔
      ∃ (f : Firing s) (a : P.Admits f), StateClass.mk T (P.result f a) = y := by
  constructor
  · rintro (first | ⟨e, last⟩)
    · obtain ⟨f, a, _, dest⟩ := D.edge_at.mp first
      exact ⟨f, a, dest⟩
    · obtain ⟨f, a, _, dest⟩ := D.edge_at.mp last
      exact ⟨f, a, dest⟩
  · rintro ⟨f, a, rfl⟩
    cases mark : D.mark f with
    | none => exact .inl (D.edge_at.mpr ⟨f, a, mark, rfl⟩)
    | some e => exact .inr ⟨e, D.edge_at.mpr ⟨f, a, mark, rfl⟩⟩

theorem halted_iff {s : State} :
    Halted P s ↔ IsNormal (joint D.early D.late) (StateClass.mk T s) := by
  constructor
  · intro terminal y edge
    obtain ⟨f, a, _⟩ := D.joint_at.mp edge
    exact terminal f a
  · intro normal f a
    exact normal _ (D.joint_at.mpr ⟨f, a, rfl⟩)

theorem run_path {s : State} (r : P.Run s) :
    ReflTransGen (joint D.early D.late) (StateClass.mk T s) (StateClass.mk T r.last) := by
  induction r with
  | nil => exact .refl
  | cons f a _ ih => exact .head (D.joint_at.mpr ⟨f, a, rfl⟩) ih

theorem path_run {s : State} {y : T.StateClass}
    (path : ReflTransGen (joint D.early D.late) (StateClass.mk T s) y) :
    ∃ r : P.Run s, StateClass.mk T r.last = y := by
  generalize start : StateClass.mk T s = x at path
  induction path using ReflTransGen.head_induction_on generalizing s with
  | refl => exact ⟨.nil s, start⟩
  | head first _ ih =>
    rw [← start] at first
    obtain ⟨f, a, eq⟩ := D.joint_at.mp first
    obtain ⟨rest, dest⟩ := ih eq
    exact ⟨.cons f a rest, dest⟩

theorem complete_classes (s : State) :
    completeClasses T s = results (joint D.early D.late) (StateClass.mk T s) := by
  ext y
  constructor
  · rintro ⟨r, stopped, rfl⟩
    exact ⟨D.run_path r, D.halted_iff.mp stopped⟩
  · rintro ⟨path, done⟩
    obtain ⟨r, rfl⟩ := D.path_run path
    exact ⟨r, D.halted_iff.mpr done, rfl⟩

private theorem square {s : State} (f g : Firing s) (a : P.Admits f) (b : P.Admits g)
    {u v : Option Event} (hf : D.mark f = u) (hg : D.mark g = v) (commute : T.Independent s f g) :
    ∃ z, D.edge (StateClass.mk T (P.result f a)) v z ∧
      D.edge (StateClass.mk T (P.result g b)) u z := by
  obtain ⟨_, _, afterF, afterG, close⟩ := commute
  exact ⟨_, D.edge_at.mpr ⟨T.residual f a g, afterF, (D.retained f a g b afterF).trans hg, rfl⟩,
    D.edge_at.mpr ⟨T.residual g b f, afterG, (D.retained g b f a afterG).trans hf,
      ((StateClass.mk_eq_mk_iff T).mpr close).symm⟩⟩

/-- Firing obligations suffice to commute labelled transitions on classes. -/
theorem independent (ok : D.Valid) :
    Mettapedia.Logic.Relation.IndependentNormalization.Independent D.early D.late where
  diamond := by
    rintro x y z ⟨s, f, a, rfl, hf, rfl⟩ second
    obtain ⟨g, b, hg, rfl⟩ := D.edge_at.mp second
    rcases ok.selected f g a b hf hg with same | commute
    · exact .inl ((StateClass.mk_eq_mk_iff T).mpr same)
    · exact .inr (D.square f g a b hf hg commute)
  commute := by
    rintro x y z e ⟨s, f, a, rfl, hf, rfl⟩ other
    obtain ⟨g, b, hg, rfl⟩ := D.edge_at.mp other
    exact D.square f g a b hf hg (ok.mixed f g a b hf (by simp [hg]))
  stable := by
    rintro x y e normal ⟨s, f, a, rfl, hf, rfl⟩ z step
    obtain ⟨g, b, hg, _⟩ := D.edge_at.mp step
    obtain ⟨old, admitted, chosen⟩ := ok.prior f a (by simp [hf]) g b hg
    exact normal _ (D.edge_at.mpr ⟨old, admitted, chosen, rfl⟩)

open Mettapedia.Logic.Relation.IndependentNormalization (Run Normalizes Path)

variable {s : State}

/-- Erase the selected firings, retaining the order of the others. -/
def events (r : P.Run s) : List Event :=
  r.word.filterMap fun f => D.mark f.2

/-- Count the erased firings, including any repeated occurrences. -/
def selectedCount (r : P.Run s) : ℕ :=
  r.word.countP fun f => (D.mark f.2).isNone

theorem read_run (r : P.Run s) :
    Run D.early D.late (StateClass.mk T s) (D.selectedCount r) (D.events r)
      (StateClass.mk T r.last) := by
  induction r with
  | nil => exact .nil
  | cons f admitted rest ih =>
    cases label : D.mark f with
    | none =>
      simpa [selectedCount, events, Step.Run.word, Step.Run.last, label] using
        Run.selected (A := D.early) (D.edge_at.mpr ⟨f, admitted, label, rfl⟩) ih
    | some e =>
      simpa [selectedCount, events, Step.Run.word, Step.Run.last, label] using
        Run.residual (B := D.late) (e := e) (D.edge_at.mpr ⟨f, admitted, label, rfl⟩) ih

theorem realize {y : T.StateClass} {n : ℕ} {es : List Event}
    (execution : Run D.early D.late (StateClass.mk T s) n es y) :
    ∃ r : P.Run s, D.selectedCount r = n ∧ D.events r = es ∧ StateClass.mk T r.last = y := by
  generalize start : StateClass.mk T s = x at execution
  induction execution generalizing s with
  | nil => exact ⟨.nil s, rfl, rfl, start⟩
  | selected step _ ih =>
    rw [← start] at step
    obtain ⟨f, a, label, eq⟩ := D.edge_at.mp step
    obtain ⟨rest, rfl, rfl, last⟩ := ih eq
    refine ⟨.cons f a rest, ?_, ?_, last⟩ <;> simp [events, selectedCount, Step.Run.word, label]
  | residual step _ ih =>
    rw [← start] at step
    obtain ⟨f, a, label, eq⟩ := D.edge_at.mp step
    obtain ⟨rest, rfl, rfl, last⟩ := ih eq
    refine ⟨.cons f a rest, ?_, ?_, last⟩ <;> simp [events, selectedCount, Step.Run.word, label]

def Exhausted (s : State) : Prop :=
  ∀ f : Firing s, P.Admits f → D.mark f ≠ none

theorem exhausted_iff : D.Exhausted s ↔ IsNormal D.early (StateClass.mk T s) := by
  constructor
  · intro exhausted y step
    obtain ⟨f, admitted, selected, _⟩ := D.edge_at.mp step
    exact exhausted f admitted selected
  · intro normal f admitted selected
    exact normal _ (D.edge_at.mpr ⟨f, admitted, selected, rfl⟩)

/-- One actual run suffices to select an entire prefix. -/
theorem normalizes (before : P.Run s) (chosen : D.events before = [])
    (done : D.Exhausted before.last) :
    Normalizes D.early (StateClass.mk T s) (D.selectedCount before) (StateClass.mk T before.last) := by
  induction before with
  | nil => exact .stop (D.exhausted_iff.mp done)
  | cons f admitted rest ih =>
    cases label : D.mark f with
    | none =>
      have tail : D.events rest = [] := by simpa [events, Step.Run.word, label] using chosen
      simpa [selectedCount, Step.Run.word, Step.Run.last, label] using
        Normalizes.move (A := D.early) (D.edge_at.mpr ⟨f, admitted, label, rfl⟩) (ih tail done)
    | some e => simp [events, Step.Run.word, label] at chosen

/-- Precisely the visible words ending in each answer class survive.
The residual path also fixes the number of selected firings for every
complete execution. No identity between the firing proofs is required. -/
theorem terminal_iff (ok : D.Valid) (before : P.Run s) (chosen : D.events before = [])
    (done : D.Exhausted before.last) (y : T.StateClass) (n : ℕ) (es : List Event) :
    (∃ r : P.Run s, Halted P r.last ∧ D.selectedCount r = n ∧ D.events r = es ∧
        StateClass.mk T r.last = y) ↔
      n = D.selectedCount before ∧ Path D.late (StateClass.mk T before.last) es y ∧
        IsNormal D.remaining y := by
  refine Iff.trans ?_ ((D.independent ok).terminal_iff (D.normalizes before chosen done))
  constructor
  · rintro ⟨r, halted, rfl, rfl, rfl⟩
    exact ⟨D.read_run r, D.halted_iff.mp halted⟩
  · rintro ⟨run, halted⟩
    obtain ⟨r, count, trace, rfl⟩ := D.realize run
    exact ⟨r, D.halted_iff.mpr halted, count, trace, rfl⟩

/-- Any number of alternatives, including infinite residual behaviour,
is allowed. The observables are classes, cycles on classes and termination. -/
theorem observations (ok : D.Valid) (before : P.Run s) (chosen : D.events before = [])
    (done : D.Exhausted before.last) :
    completeClasses T s = results D.remaining (StateClass.mk T before.last) ∧
      (Cyclic (joint D.early D.late) (StateClass.mk T s) ↔
        Cyclic D.remaining (StateClass.mk T before.last)) ∧
      (Terminates (joint D.early D.late) (StateClass.mk T s) ↔
        Terminates D.remaining (StateClass.mk T before.last)) := by
  rw [D.complete_classes]
  have schedule := D.normalizes before chosen done
  exact (D.independent ok).observations ⟨schedule.reduces, schedule.irreducible⟩

/-- At every finished budget the ordinary search has exactly the class set
computed by exploring the remaining relation after the chosen prefix. -/
theorem classSet_after (ok : D.Valid) (before : P.Run s) (chosen : D.events before = [])
    (done : D.Exhausted before.last) (R : Representatives T) {n : ℕ}
    (finished : (R.space.run n (.inr s)).status = .finished) :
    classSet (StateClass.mk T) (R.space.approx n (.inr s)) =
      results D.remaining (StateClass.mk T before.last) := by
  rw [classSet_of_finished R finished]
  exact (D.observations ok before chosen done).1

end Plan
end Scheduling
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Transport
