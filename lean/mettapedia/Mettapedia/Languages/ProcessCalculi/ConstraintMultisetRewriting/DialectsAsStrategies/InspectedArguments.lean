module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctions

/-!
# What to write down of the arguments of an inspected call

A later clause may be refuted by a call in it that is only inspected (`Refuted` in
`CallsAsFunctions`). The inspection follows the leeway of values: what they may be, and what they may
become while everything stays as it is that is fixed without being known.

A machine does not hold such a relation. This module says what it may write down instead: one of
three marks for each argument, and for each variable of a clause.

* `known x`: the value is `x`;
* `unbound`: it may become anything, whatever the others are;
* `fixed`: nobody knows what it is, but it stays so.

## What is proved

* `leeway_marks`: where exactly the values of some variables are known, each variable is known or
  unbound.
* **`passes_marks`**: how to mark the arguments of a call. An argument is known if its variables are.
  It is unbound only if it is a variable that is unbound and that no other argument contains. **Every
  other argument is fixed**: a term of which a part is known, and a variable that occurs twice.
* **`receives_marks`**: how to mark the variables of a clause that the call enters. What the known
  arguments give is known. A variable that occurs in the head at the place of a fixed argument is
  fixed. The others are unbound.
* `narrows_marks`: after an equation that one side decides, more is known, and all other marks stay.
* **`possible_unbound`**: a test on a variable that is marked as unbound may be decided by this
  (`Decides`), since the variable may become anything. `possible_known`: a test on known arguments is
  decided by their values.

So with these marks every step of an inspection is one that `Refuted` allows. An equation between two
unbound variables is not covered by the marks: afterwards the two are one, and `Refuted.unify` allows
to go on, but three marks for single variables cannot say so.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (TemplateLanguage StoreAlgebra)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)

/-! ## Marks -/

section Marks

variable {Ω Value : Type}

/-- **What is written down of a value**: what it is; that it may become anything; or only that it is
fixed. -/
inductive Mark (Ω Value : Type) : Type where
  | known (x : Ω → Value)
  | unbound
  | fixed

/-- Whether the value may be `y`, and may become `y'` then. -/
def Mark.Allows (ω : Ω) (y y' : Value) : Mark Ω Value → Prop
  | .known x => y = x ω ∧ y' = x ω
  | .unbound => True
  | .fixed => y' = y

/-- What it may become it may be. -/
theorem Mark.Allows.next {ω : Ω} {y y' : Value} {mark : Mark Ω Value} (allows : mark.Allows ω y y') :
    mark.Allows ω y' y' := by
  cases mark with
  | known x => exact ⟨allows.2, allows.2⟩
  | _ => trivial

/-- **The leeway that marks leave the variables of a clause.** -/
def ofVariables {k : ℕ} (marks : Fin k → Mark Ω Value) : Leeway Ω (Fin k → Value) :=
  fun ω f f' => ∀ i, (marks i).Allows ω (f i) (f' i)

/-- **The leeway that marks leave the arguments of a call.** -/
inductive OfArguments (ω : Ω) : List (Mark Ω Value) → List Value → List Value → Prop
  | nil : OfArguments ω [] [] []
  | cons {mark : Mark Ω Value} {marks : List (Mark Ω Value)} {y y' : Value} {l l' : List Value} :
      mark.Allows ω y y' → OfArguments ω marks l l' →
        OfArguments ω (mark :: marks) (y :: l) (y' :: l')

/-- The marks where exactly these values are known: every other variable is unbound. -/
def marksOf {k : ℕ} (values : Fin k → Option (Ω → Value)) : Fin k → Mark Ω Value :=
  fun i => match values i with
    | some x => .known x
    | none => .unbound

theorem leeway_marks {k : ℕ} (values : Fin k → Option (Ω → Value)) :
    (Knowledge.of values).leeway = ofVariables (marksOf values) := by
  funext ω f f'
  refine propext ⟨fun both i => ?_, fun all =>
    ⟨fits_of.mpr fun i x same => ?_, fits_of.mpr fun i x same => ?_⟩⟩
  · simp only [marksOf]
    split
    · next x same => exact ⟨fits_of.mp both.1 i x same, fits_of.mp both.2 i x same⟩
    · trivial
  · have here := all i
    simp only [marksOf, same] at here
    exact here.1
  · have here := all i
    simp only [marksOf, same] at here
    exact here.2

/-- The known arguments of a call, and nothing of the others. -/
def knownOf (marks : List (Mark Ω Value)) : Pattern Ω Value :=
  marks.map fun mark => match mark with
    | .known x => some x
    | _ => none

/-- The arguments have the values that are known. -/
theorem OfArguments.meets {ω : Ω} {marks : List (Mark Ω Value)} {l l' : List Value}
    (allowed : OfArguments ω marks l l') :
    Meets (knownOf marks) ω l ∧ Meets (knownOf marks) ω l' := by
  induction allowed with
  | nil => exact ⟨.nil, .nil⟩
  | @cons mark marks y y' l l' allows _ ih =>
      refine ⟨.cons (fun x same => ?_) ih.1, .cons (fun x same => ?_) ih.2⟩
      · cases mark with
        | known x' =>
            obtain rfl := Option.some.inj same
            exact allows.1
        | _ => cases same
      · cases mark with
        | known x' =>
            obtain rfl := Option.some.inj same
            exact allows.2
        | _ => cases same

end Marks

/-! ## How marks are passed on -/

section Passing

variable {Term Store Op Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (D : Set Ω) {k : ℕ}

/-- The value of a template does not depend on the variables `us`. -/
def Without (us : Set (Fin k)) (t : L.Tmpl k) : Prop :=
  ∀ f f' : Fin k → V.Value, (∀ i, i ∉ us → f' i = f i) → V.inst t f' = V.inst t f

/-- **How the arguments of a call are marked**, if the variables have the marks `marks`. `us` are the
variables that are arguments marked as unbound.

* `known`: the value is known if those of its variables are.
* `unbound`: a variable that is unbound, and that no other argument contains.
* `fixed`: everything else. -/
inductive MarksArguments (marks : Fin k → Mark Ω V.Value) :
    List (L.Tmpl k) → List (Mark Ω V.Value) → Set (Fin k) → Prop
  | nil : MarksArguments marks [] [] ∅
  | known {t : L.Tmpl k} {ts : List (L.Tmpl k)} {x : Ω → V.Value} {ms : List (Mark Ω V.Value)}
      {us : Set (Fin k)} : (∀ ω ∈ D, ∀ f, ofVariables marks ω f f → V.inst t f = x ω) →
        MarksArguments marks ts ms us → MarksArguments marks (t :: ts) (.known x :: ms) us
  | unbound {t : L.Tmpl k} {ts : List (L.Tmpl k)} {i : Fin k} {ms : List (Mark Ω V.Value)}
      {us : Set (Fin k)} : (∀ f, V.inst t f = f i) → marks i = .unbound →
        (∀ q ∈ ts, Without V {i} q) → MarksArguments marks ts ms us →
          MarksArguments marks (t :: ts) (.unbound :: ms) (insert i us)
  | fixed {t : L.Tmpl k} {ts : List (L.Tmpl k)} {ms : List (Mark Ω V.Value)} {us : Set (Fin k)} :
      Without V us t → MarksArguments marks ts ms us →
        MarksArguments marks (t :: ts) (.fixed :: ms) us

variable {V D} {marks marks' : Fin k → Mark Ω V.Value}

/-- **The arguments of a call have the leeway that their marks say.** -/
theorem passes_marks {ts : List (L.Tmpl k)} {ms : List (Mark Ω V.Value)} {us : Set (Fin k)}
    (marked : MarksArguments V D marks ts ms us) :
    Passes V D (ofVariables marks) ts fun ω => OfArguments ω ms := by
  intro ω inside f possible
  constructor
  · induction marked with
    | nil => exact .nil
    | known value _ ih => exact .cons ⟨value ω inside f possible, value ω inside f possible⟩ ih
    | unbound _ _ _ _ ih => exact .cons trivial ih
    | fixed _ _ ih => exact .cons rfl ih
  · intro l next
    suffices ∃ f', ofVariables marks ω f f' ∧ (∀ i, i ∉ us → f' i = f i) ∧ valuesAt V ts f' = l from
      let ⟨f', reached, _, values⟩ := this
      ⟨f', reached, values⟩
    induction marked generalizing l with
    | nil =>
        cases next
        exact ⟨f, possible, fun _ _ => rfl, rfl⟩
    | known value _ ih =>
        cases next with
        | cons allows later =>
            obtain ⟨f', reached, others, values⟩ := ih _ later
            refine ⟨f', reached, others, List.cons_eq_cons.mpr ⟨?_, values⟩⟩
            exact (value ω inside f' fun i => (reached i).next).trans allows.2.symm
    | @unbound t ts i ms us slot free apart _ ih =>
        cases next with
        | @cons _ _ _ y' _ l' _ later =>
            obtain ⟨f', reached, others, values⟩ := ih _ later
            refine ⟨Function.update f' i y', fun j => ?_, fun j outside => ?_,
              List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩
            · by_cases same : j = i
              · subst same
                rw [free]
                trivial
              · rw [Function.update_of_ne same]
                exact reached j
            · have other : j ≠ i := fun same => outside (same ▸ Set.mem_insert _ _)
              rw [Function.update_of_ne other]
              exact others j fun member => outside (Set.mem_insert_of_mem _ member)
            · exact (slot _).trans (Function.update_self ..)
            · refine Eq.trans (List.map_congr_left fun q member => ?_) values
              exact apart q member f' _ fun j outside => Function.update_of_ne outside _ _
    | fixed apart _ ih =>
        cases next with
        | cons allows later =>
            obtain ⟨f', reached, others, values⟩ := ih _ later
            refine ⟨f', reached, others, List.cons_eq_cons.mpr ⟨?_, values⟩⟩
            exact (apart f f' others).trans (Eq.symm allows)

/-- **How the variables of a clause are marked** that a call enters whose arguments have the marks
`ms`: `values` are what the known arguments give; and the head `ps` contains no variable that is
marked as unbound where the argument is fixed. -/
structure MarksVariables (ms : List (Mark Ω V.Value)) (ps : List (L.Tmpl k))
    (values : Fin k → Option (Ω → V.Value)) (marks : Fin k → Mark Ω V.Value) : Prop where
  enters : Enters V D (knownOf ms) ps (.of values)
  known : ∀ i x, marks i = .known x ↔ values i = some x
  fixed : List.Forall₂ (fun m p => m = .fixed → Without V {i | marks i = .unbound} p) ms ps

/-- **The variables of a clause have the leeway that their marks say.** -/
theorem receives_marks {ms : List (Mark Ω V.Value)} {ps : List (L.Tmpl k)}
    {values : Fin k → Option (Ω → V.Value)}
    (marked : MarksVariables (D := D) ms ps values marks) :
    Receives V D (fun ω => OfArguments ω ms) ps (ofVariables marks) := by
  intro ω inside f possible
  have fits := (marked.enters ω inside f).mpr possible.meets.1
  constructor
  · intro i
    cases mark : marks i with
    | known x =>
        have here := fits_of.mp fits i x ((marked.known i x).mp mark)
        exact ⟨here, here⟩
    | unbound => trivial
    | fixed => rfl
  · intro f' next
    have fits' : Fits (.of values) ω f' := fits_of.mpr fun i x same => by
      have here := next i
      rw [(marked.known i x).mpr same] at here
      exact here.2
    have meets := (marked.enters ω inside f').mp fits'
    have agree : ∀ i, i ∉ {i | marks i = .unbound} → f' i = f i := by
      intro i outside
      have here := next i
      cases mark : marks i with
      | known x =>
          rw [mark] at here
          exact here.2.trans here.1.symm
      | unbound => exact absurd mark outside
      | fixed =>
          rw [mark] at here
          exact here
    clear next fits fits'
    have columns := marked.fixed
    clear marked
    induction columns with
    | nil => exact .nil
    | @cons m p ms ps column _ ih =>
        obtain ⟨-, later⟩ := List.forall₂_cons.mp possible.meets.1
        cases possible with
        | cons allows rest =>
            obtain ⟨first, meets⟩ := List.forall₂_cons.mp meets
            refine .cons ?_ (ih rest meets)
            cases m with
            | known x => exact ⟨allows.1, first x rfl⟩
            | unbound => trivial
            | fixed => exact column rfl f f' agree

/-- **After an equation that is decided more is known**, and all marks stay that say nothing of a
value. -/
theorem narrows_marks {values values' : Fin k → Option (Ω → V.Value)}
    {E : (Fin k → V.Value) → Prop} (adds : Adds V D (.of values) (fun _ => E) (.of values'))
    (before : ∀ i x, marks i = .known x ↔ values i = some x)
    (after : ∀ i x, marks' i = .known x ↔ values' i = some x)
    (same : ∀ i, (∀ x, marks' i ≠ .known x) → marks' i = marks i) :
    Narrows D (ofVariables marks) E (ofVariables marks') := by
  have fits : ∀ {marks : Fin k → Mark Ω V.Value} {values : Fin k → Option (Ω → V.Value)} {ω : Ω}
      {f f' : Fin k → V.Value}, (∀ i x, marks i = .known x ↔ values i = some x) →
        ofVariables marks ω f f' → Fits (.of values) ω f ∧ Fits (.of values) ω f' := by
    intro marks values ω f f' agrees all
    refine ⟨fits_of.mpr fun i x known => ?_, fits_of.mpr fun i x known => ?_⟩
    · have here := all i
      rw [(agrees i x).mpr known] at here
      exact here.1
    · have here := all i
      rw [(agrees i x).mpr known] at here
      exact here.2
  intro ω inside f possible holds
  have now : Fits (.of values') ω f := (adds ω inside f).mpr ⟨(fits before possible).1, holds⟩
  refine ⟨fun i => ?_, fun f' next => ?_⟩
  · cases mark : marks' i with
    | known x =>
        have here := fits_of.mp now i x ((after i x).mp mark)
        exact ⟨here, here⟩
    | unbound => trivial
    | fixed => rfl
  · obtain ⟨-, fits'⟩ := fits after next
    obtain ⟨old, holds'⟩ := (adds ω inside f').mp fits'
    refine ⟨fun i => ?_, holds'⟩
    cases mark : marks i with
    | known x =>
        have known := (before i x).mp mark
        exact ⟨fits_of.mp (fits before possible).1 i x known, fits_of.mp old i x known⟩
    | unbound => trivial
    | fixed =>
        by_cases some_ : ∃ x, marks' i = .known x
        · obtain ⟨x, now_⟩ := some_
          have here := next i
          rw [now_] at here
          exact here.2.trans here.1.symm
        · have here := next i
          rw [same i fun x is => some_ ⟨x, is⟩, mark] at here
          exact here

/-! ## What the marks decide -/

/-- **A variable that is marked as unbound may become anything.** So a test on it is decided if it comes
to the same on every unbound variable (`Decides`). -/
theorem possible_unbound {t : L.Tmpl k} {i : Fin k} (slot : ∀ f, V.inst t f = f i)
    (free : marks i = .unbound) :
    Possible V D (ofVariables marks) [t] ⊆ {{l | ∃ y : V.Value, l = [y]}} := by
  rintro _ ⟨ω, -, f, possible, rfl⟩
  refine Set.ext fun l => ⟨?_, ?_⟩
  · rintro ⟨f', -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨Function.update f i y, fun j => ?_, ?_⟩
    · by_cases same : j = i
      · subst same
        rw [free]
        trivial
      · rw [Function.update_of_ne same]
        exact possible j
    · exact congrArg (· :: []) ((slot _).trans (Function.update_self ..))

/-- **Known arguments have only the values that are known.** -/
theorem possible_known {ts : List (L.Tmpl k)} {xs : List (Ω → V.Value)}
    (values : ∀ ω ∈ D, ∀ f, ofVariables marks ω f f → valuesAt V ts f = xs.map fun x => x ω) :
    Possible V D (ofVariables marks) ts ⊆ Set.range fun ω => {xs.map fun x => x ω} := by
  rintro _ ⟨ω, inside, f, possible, rfl⟩
  refine ⟨ω, Set.ext fun l => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨f, possible, values ω inside f possible⟩
  · rintro ⟨f', next, rfl⟩
    exact values ω inside f' fun i => (next i).next

end Passing

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.leeway_marks
#print axioms ISOProlog.ClausesWithControl.passes_marks
#print axioms ISOProlog.ClausesWithControl.receives_marks
#print axioms ISOProlog.ClausesWithControl.narrows_marks
#print axioms ISOProlog.ClausesWithControl.possible_unbound
#print axioms ISOProlog.ClausesWithControl.possible_known

end Axioms
