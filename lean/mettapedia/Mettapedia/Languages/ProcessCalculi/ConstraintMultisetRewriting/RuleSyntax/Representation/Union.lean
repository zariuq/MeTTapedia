module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Congruence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.DependentEq
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleInstanceSets

/-!
# The step of a program is the least step of its rules

A firing of the step of a program uses one site of the program, and so one rule. So the step of a program
is assembled from the steps of its rules, and from nothing else. For every frame action, every type of
identities and every extension:

* **Moving a firing to another site of its rule** (`firing_mono`, `succ_mono`): a firing of `P` is a firing
  of every program with a site of its rule (`Firing.relocate`), admitted exactly when it was, with the same
  result; so a transition of the step of `P` is a transition of the step of every program in which the rules
  of `P` occur.
* **The firings of a program are the firings of its sites, one site at a time** (`firingsBySite`): an
  equivalence between the firings of `P` at a frame and the pairs of a site of `P` and a firing of the
  one-site program of its rule; it keeps admission and results (`firingsBySite_admits`,
  `firingsBySite_result`).
* **The step of a sum is the union of the steps** (`succ_add`): on transition relations.
* **The step of the empty program has no transition** (`succ_empty`).
* **The union over the rules** (`succ_iff_rule`): the transition relation of the step of `P` is the union over
  the rules of `P` of the transition relations of the steps of one rule.
* **Least** (`succ_least`): a relation on states contains the transitions of the step of `P` exactly when it
  contains the transitions of the step of each rule of `P`.

## A rule stated twice is two occurrences

A program is a bag of rule occurrences, so `P + P` holds every rule of `P` twice. Then

* the step of `P + P` has the transitions of the step of `P` (`succ_add_self`): the transition relation does
  not count, and
* it has the firings of `P` twice (`firingsAddSelf`, an equivalence with two copies of the firings of `P`
  that keeps admission and results: `firingsAddSelf_admits`, `firingsAddSelf_result`).

The index of `firingsBySite` is the sites of the program, so these two equivalences count firings by site, as
`AnswerCounts` counts answers; the other statements of this module are about transition relations and count
nothing.

## Upward: the program of all rules

Every program's rules are rules of the program of all rules (`Program.ofSet Set.univ`), and the step of `P` is
the step of all rules restricted to the firings whose rule is in `P` (`succ_iff_restrict`). The step of all
rules is, through the maps of `FirstOrderEq` and `DependentEq`, the older first-order step and the dependent
full step restricted to the firings that open some rule freshly (`firstOrder_all`, `dependent_all`: the
instances of `OneFrame.firstOrder_eq` and `Dependent.dependent_eq` at the program of all rules).

What the unrestricted older steps have beyond the step of all rules is stated in `DependentEq`: their firings
are rule instances at the state's frame, which may mention the state's own unknowns (an instance that captures a
caller's unknown is refused by the step of a program, `Examples.capture_refused`, and fires as an instance,
`OneFrame.Controls.instanceSet_captures`), and their predicate queries are arbitrary regions with arbitrary
answers.

## Controls

* The union is not empty: the token firing is a transition of the demonstration program and of the program of
  its one rule (`Controls.consume_of_rule`).
* Monotonicity needs the inclusion: that transition is not a transition of the program of another rule
  (`Controls.consume_not_absent`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open LogicOverTheStep.StepSpan (Succ)

universe uO uT uH uE uOcc

section Generic

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH} {X : Frames Tm Hom}
  {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}

/-! ## Moving a firing to another site of its rule -/

/-- **A firing of a program is a firing of every program with a site of its rule**, admitted exactly when it
was, with the same result. -/
theorem firing_mono {P Q : Program Tm} {s : State Tm O} (f : Firing O E P s.frame)
    (occurrence : Q.Occurrences f.rule) :
    ((step X O E Q).Admits (s := s) (f.relocate occurrence) ↔ (step X O E P).Admits (s := s) f) ∧
      (f.relocate occurrence).result X s = f.result X s :=
  ⟨Iff.rfl, rfl⟩

/-- **The step is monotone in the rules of the program**: a transition of the step of `P` is a transition of
the step of every program in which the rules of `P` occur. -/
theorem succ_mono {P : Program Tm} {Q : Program Tm} (sub : P.support ⊆ Q.support) {s t : State Tm O}
    (reached : Succ (step X O E P).toStep s t) : Succ (step X O E Q).toStep s t := by
  obtain ⟨f, admitted, rfl⟩ := reached
  obtain ⟨j, atSite⟩ := sub f.member
  exact ⟨f.relocate ⟨j, atSite⟩, admitted, rfl⟩

/-! ## A firing uses one site -/

/-- **The firings of a program are the firings of its sites, one site at a time.** -/
def firingsBySite (P : Program Tm) (a : Obj) :
    Firing O E P a ≃ Σ i : P.Site, Firing O E ({P.rule i} : Program Tm) a where
  toFun f := ⟨f.site, f.relocate ⟨PUnit.unit, f.rule_site⟩⟩
  invFun x := x.2.relocate ⟨x.1, x.2.singleton_rule.symm⟩
  left_inv f := by
    obtain ⟨rule, ⟨i, same⟩, ext, opening, selection, seen⟩ := f
    rfl
  right_inv := by
    rintro ⟨i, ⟨rule, ⟨u, same⟩, ext, opening, selection, seen⟩⟩
    rfl

/-- The equivalence keeps admission. -/
theorem firingsBySite_admits (P : Program Tm) {s : State Tm O} (f : Firing O E P s.frame) :
    (step X O E ({P.rule f.site} : Program Tm)).Admits (s := s) (firingsBySite (O := O) (E := E) P s.frame f).2 ↔
      (step X O E P).Admits (s := s) f :=
  Iff.rfl

/-- The equivalence keeps results. -/
theorem firingsBySite_result (P : Program Tm) {s : State Tm O} (f : Firing O E P s.frame) :
    (firingsBySite (O := O) (E := E) P s.frame f).2.result X s = f.result X s :=
  rfl

/-! ## Sums, the empty program, and the union over the rules -/

/-- **The step of a sum is the union of the steps.** -/
theorem succ_add (P Q : Program Tm) (s t : State Tm O) :
    Succ (step X O E (P + Q)).toStep s t ↔
      Succ (step X O E P).toStep s t ∨ Succ (step X O E Q).toStep s t := by
  constructor
  · rintro ⟨⟨rule, ⟨i | j, same⟩, ext, opening, selection, seen⟩, admitted, rfl⟩
    · exact Or.inl ⟨⟨rule, ⟨i, same⟩, ext, opening, selection, seen⟩, admitted, rfl⟩
    · exact Or.inr ⟨⟨rule, ⟨j, same⟩, ext, opening, selection, seen⟩, admitted, rfl⟩
  · rintro (⟨f, admitted, rfl⟩ | ⟨f, admitted, rfl⟩)
    · exact ⟨f.inl, admitted, rfl⟩
    · exact ⟨f.inr, admitted, rfl⟩

/-- **The step of the empty program has no transition.** -/
theorem succ_empty (s t : State Tm O) : ¬ Succ (step X O E (∅ : Program Tm)).toStep s t := by
  rintro ⟨f, -, -⟩
  exact Program.notMem_empty f.member

/-- **The transition relation of the step of a program is the union over its rules** of the transition
relations of the steps of one rule. -/
theorem succ_iff_rule (P : Program Tm) (s t : State Tm O) :
    Succ (step X O E P).toStep s t ↔ ∃ r ∈ P, Succ (step X O E ({r} : Program Tm)).toStep s t :=
  transition_iff_exists_mem P s t

/-- **Least**: a relation on states contains the transitions of the step of a program exactly when it contains
the transitions of the step of each of its rules. -/
theorem succ_least (P : Program Tm) (R : State Tm O → State Tm O → Prop) :
    (∀ s t, Succ (step X O E P).toStep s t → R s t) ↔
      ∀ r ∈ P, ∀ s t, Succ (step X O E ({r} : Program Tm)).toStep s t → R s t := by
  constructor
  · intro below r member s t reached
    have sub : ({r} : Program Tm).support ⊆ P.support := fun r' inside => by
      rw [Program.mem_support, Program.mem_singleton] at inside
      exact Program.mem_support.mpr (inside ▸ member)
    exact below s t (succ_mono sub reached)
  · intro each s t reached
    obtain ⟨r, member, single⟩ := (succ_iff_rule P s t).mp reached
    exact each r member s t single

/-! ## A rule stated twice is two occurrences -/

/-- **The step of `P + P` has the transitions of the step of `P`**: the transition relation does not
count. -/
theorem succ_add_self (P : Program Tm) (s t : State Tm O) :
    Succ (step X O E (P + P)).toStep s t ↔ Succ (step X O E P).toStep s t := by
  rw [succ_add]
  exact or_self_iff

/-- **The firings of `P + P` are the firings of `P`, twice**: one copy at the sites of each summand. -/
def firingsAddSelf (P : Program Tm) (a : Obj) : Firing O E (P + P) a ≃ Firing O E P a ⊕ Firing O E P a where
  toFun
    | ⟨rule, ⟨.inl i, same⟩, ext, opening, selection, seen⟩ => .inl ⟨rule, ⟨i, same⟩, ext, opening, selection, seen⟩
    | ⟨rule, ⟨.inr i, same⟩, ext, opening, selection, seen⟩ => .inr ⟨rule, ⟨i, same⟩, ext, opening, selection, seen⟩
  invFun
    | .inl f => f.inl
    | .inr f => f.inr
  left_inv
    | ⟨_, ⟨.inl _, _⟩, _, _, _, _⟩ => rfl
    | ⟨_, ⟨.inr _, _⟩, _, _, _, _⟩ => rfl
  right_inv
    | .inl ⟨_, ⟨_, _⟩, _, _, _, _⟩ => rfl
    | .inr ⟨_, ⟨_, _⟩, _, _, _, _⟩ => rfl

/-- The equivalence keeps admission, in either copy. -/
theorem firingsAddSelf_admits (P : Program Tm) {s : State Tm O} (f : Firing O E (P + P) s.frame) :
    (step X O E P).Admits (s := s) (Sum.elim id id (firingsAddSelf (O := O) (E := E) P s.frame f)) ↔
      (step X O E (P + P)).Admits (s := s) f := by
  obtain ⟨rule, ⟨i | i, same⟩, ext, opening, selection, seen⟩ := f <;> exact Iff.rfl

/-- The equivalence keeps results, in either copy. -/
theorem firingsAddSelf_result (P : Program Tm) {s : State Tm O} (f : Firing O E (P + P) s.frame) :
    (Sum.elim id id (firingsAddSelf (O := O) (E := E) P s.frame f)).result X s = f.result X s := by
  obtain ⟨rule, ⟨i | i, same⟩, ext, opening, selection, seen⟩ := f <;> rfl

/-! ## Upward: the program of all rules -/

/-- **The step of a program is the step of all rules restricted to its rules.** -/
theorem succ_iff_restrict (P : Program Tm) (s t : State Tm O) :
    Succ (step X O E P).toStep s t ↔
      Succ (Spaces.restrict (step X O E (Program.ofSet Set.univ : Program Tm)).toStep
        (fun {_s} f => f.rule ∈ P)) s t := by
  constructor
  · rintro ⟨f, admitted, rfl⟩
    exact ⟨f.relocate (Program.ofSetOccurrence (Set.mem_univ _)), ⟨admitted, f.member⟩, rfl⟩
  · rintro ⟨f, ⟨admitted, ⟨i, atSite⟩⟩, rfl⟩
    exact ⟨f.relocate ⟨i, atSite⟩, admitted, rfl⟩

end Generic

/-! ## The older steps restricted to fresh openings of rules are the step of all rules -/

section FirstOrder

universe u v w

variable {T : Type u} {S : Type v} (A : SubstitutionAction T S) {O : Type w} [DecidableEq O]

/-- **The first-order step restricted to the firings that open some rule freshly is the label-keeping step of
the program of all rules**, through `OneFrame.embed`: the instance of `OneFrame.firstOrder_eq` at the program
of all rules. -/
theorem firstOrder_all (label : O → T) (C C' : Configuration T O) :
    Succ (OneFrame.firstOrderOn A label (Program.ofSet Set.univ)) C C' ↔
      Succ (OneFrame.keeping A (Program.ofSet Set.univ)) (OneFrame.embed label C) (OneFrame.embed label C') :=
  OneFrame.firstOrder_eq C C'

end FirstOrder

section DependentFull

open _root_.CategoryTheory
open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization TypedContextual
open ContextualDependentEta

variable {Head : Type} {rules : Rules Head} {O : Type} [DecidableEq O] {L : Type} [UniverseLevel.LevelOrder L]

/-- **The dependent full step restricted to the firings that open some rule freshly is the step of the program
of all rules**, through `Dependent.toState`: the instance of `Dependent.dependent_eq` at the program of all
rules. -/
theorem dependent_all (levels : LevelModel rules L) (s s' : Interface.DependentFull.State rules O) :
    Succ (Dependent.dependentOn levels (Program.ofSet Set.univ : Program (Dependent.Terms rules))) s s' ↔
      Succ (step (frames levels) O Dependent.helperExtensions
        (Program.ofSet Set.univ : Program (Dependent.Terms rules))).toStep (Dependent.toState s)
          (Dependent.toState s') :=
  Dependent.dependent_eq s s'

end DependentFull

/-! ## Controls -/

namespace Controls

open Examples (Tm X E demo consume absentNine tokenState consumeFiring consume_admitted consume_result_present)

/-- **The union is not empty**: the token firing is a transition of the demonstration program, hence of the
program of one of its rules. -/
theorem consume_of_rule :
    ∃ t, Succ (step X ℕ E demo).toStep tokenState t ∧
      ∃ r ∈ demo, Succ (step X ℕ E ({r} : Program Tm)).toStep tokenState t :=
  ⟨consumeFiring.result X tokenState, ⟨consumeFiring, consume_admitted, rfl⟩,
    (succ_iff_rule demo _ _).mp ⟨consumeFiring, consume_admitted, rfl⟩⟩

/-- **Monotonicity needs the inclusion**: the token transition of the demonstration program is not a transition
of the program of the absence rule alone, which takes and makes nothing. -/
theorem consume_not_absent :
    ∃ t, Succ (step X ℕ E demo).toStep tokenState t ∧
      ¬ Succ (step X ℕ E ({absentNine} : Program Tm)).toStep tokenState t := by
  refine ⟨consumeFiring.result X tokenState, ⟨consumeFiring, consume_admitted, rfl⟩, ?_⟩
  rintro ⟨f, admitted, reached⟩
  have isRule : f.rule = absentNine := f.singleton_rule
  obtain ⟨-, ⟨-, -, takeLength, -, produceLength, -⟩, -⟩ := (admits_iff f).mp admitted
  rw [isRule] at takeLength produceLength
  have noneTaken : f.selection.taken = [] := List.eq_nil_of_length_eq_zero takeLength.symm
  have noneMade : f.selection.made = [] := List.eq_nil_of_length_eq_zero produceLength.symm
  have fired : fire tokenState.present (f.selection.commit (T := Unit)) = {0} := by
    simp [fire, Selection.commit, noneTaken, noneMade, tokenState]
  have present : fire tokenState.present (f.selection.commit (T := Unit)) = {1} :=
    (congrArg State.present reached).trans consume_result_present
  exact absurd (fired.symm.trans present) (by decide)

end Controls

#print axioms firing_mono
#print axioms succ_mono
#print axioms firingsBySite
#print axioms firingsBySite_admits
#print axioms succ_add
#print axioms succ_empty
#print axioms succ_iff_rule
#print axioms succ_least
#print axioms succ_add_self
#print axioms firingsAddSelf
#print axioms firingsAddSelf_admits
#print axioms succ_iff_restrict
#print axioms firstOrder_all
#print axioms dependent_all
#print axioms Controls.consume_of_rule
#print axioms Controls.consume_not_absent

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation
