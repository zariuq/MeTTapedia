module

public import Mettapedia.GSLT.LanguageDef.Conformance

/-!
# Controls: the entry admits exactly the closed terms of the sort

A language of one sort `T` with a constant `Z`, a successor `S` and a binder `L`. A closed term of `T` is admitted at
`T`; a term with a metavariable, a loose bound variable, or an authored binder name is refused as ill-formed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConformanceControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.Conformance
open Mettapedia.GSLT.LanguageDef.WellSorted (ClosedTermWellSorted)

/-- One sort `T`: `Z`, `S(T)` and `L(^x. T)`. -/
def language : LanguageDef.Source :=
  { name := "Tally", types := [{ name := "T" }],
    terms :=
      [{ label := "Z", category := "T", params := [], syntaxPattern := [.terminal "Z"] },
       { label := "S", category := "T", params := [.simple "n" (.base "T")],
         syntaxPattern := [.terminal "S", .nonTerminal "n"] },
       { label := "L", category := "T", params := [.abstraction "body" (.arrow (.base "T") (.base "T"))],
         syntaxPattern := [.terminal "L", .nonTerminal "body"] }],
    equations := [], rewrites := [] }

/-- The sort `T`. -/
def sortT : LangSort language := ⟨"T", by decide⟩

/-- `S(Z)` -/
def successor : Pattern := .apply "S" [.apply "Z" []]

/-- `L(^x. S(x))` -/
def bound : Pattern := .apply "L" [.lambda none (.apply "S" [.bvar 0])]

/-- `S(n)`, with a metavariable. -/
def withMetavariable : Pattern := .apply "S" [.fvar "n"]

/-- `S(#0)`, with a loose bound variable. -/
def withLooseVariable : Pattern := .apply "S" [.bvar 0]

/-- `L(^x. S(x))` with the authored binder name `x`. -/
def withBinderName : Pattern := .apply "L" [.lambda (some "x") (.apply "S" [.bvar 0])]

/-! ## Positive -/

theorem successor_closed : ClosedTermWellSorted language sortT successor := by decide +kernel

theorem bound_closed : ClosedTermWellSorted language sortT bound := by decide +kernel

/-- **A conforming term is admitted at its sort.** -/
theorem successor_admitted : ∃ admitted, admit language sortT successor = .ok admitted :=
  admit_eq_ok_iff.mpr (checkClosedTerm_eq_true_iff.mp (by decide +kernel))

theorem bound_admitted : ∃ admitted, admit language sortT bound = .ok admitted :=
  admit_eq_ok_iff.mpr (checkClosedTerm_eq_true_iff.mp (by decide +kernel))

/-! ## Negative -/

/-- **A term with a metavariable is refused as ill-formed.** -/
theorem withMetavariable_refused : admit language sortT withMetavariable = .error (.illFormed withMetavariable) :=
  admit_eq_error_iff.mpr (by rw [← checkClosedTerm_eq_true_iff]; decide +kernel)

/-- **A term with a loose bound variable is refused as ill-formed.** -/
theorem withLooseVariable_refused :
    admit language sortT withLooseVariable = .error (.illFormed withLooseVariable) :=
  admit_eq_error_iff.mpr (by rw [← checkClosedTerm_eq_true_iff]; decide +kernel)

/-- **A term carrying an authored binder name is refused as ill-formed**: conformance asks for canonical binder
metadata, so raw comparison of conforming values is comparison up to renaming of bound variables. -/
theorem withBinderName_refused : admit language sortT withBinderName = .error (.illFormed withBinderName) :=
  admit_eq_error_iff.mpr (by rw [← checkClosedTerm_eq_true_iff]; decide +kernel)

theorem withMetavariable_not_closed : ¬ ClosedTermWellSorted language sortT withMetavariable := by decide +kernel

theorem withLooseVariable_not_closed : ¬ ClosedTermWellSorted language sortT withLooseVariable := by decide +kernel

section Queries

open Mettapedia.OSLF.MeTTaIL Engine ReferenceStep

def probe : LanguageDef.Source :=
  let check : RewriteRule := {
    name := "Query"
    typeContext := [("x",.base "T")]
    premises := [.relationQuery "observe" [.fvar "x"]]
    left := .fvar "x"
    right := .apply "Z" [] }
  {language with rewrites := [check]}

def answer : RelationEnv := ⟨fun _ _ => [[withBinderName]]⟩
def test : Witness := .rule 0 [("x",bound)] [.base [("x",bound)]]

theorem profile : ReferenceProfile probe :=
  fun r mem => List.all_eq_true.mp (show probe.rewrites.all ruleAligned from by decide +kernel) r mem

theorem scoped_answer : StepValid answer probe bound test (.apply "Z" []) :=
  (checkStep_eq_some_iff _ _ _).mp (by decide +kernel)

/-- Renaming a binder preserves the supplied term up to alpha.
An aligned rule by itself cannot justify literal comparison. -/
theorem needs_local_agreement : ¬ LocalReading answer probe bound := by
  intro same
  have hit := (Fixed.checkStep_eq_some_iff _ _ _).mpr (same.iff.mpr scoped_answer)
  have miss : Inputs.literal.checkStep answer probe bound test = none := by decide +kernel
  rw [miss] at hit
  contradiction

def echo : RelationEnv := ⟨fun _ asked => [asked]⟩

theorem echo_agrees : LocalReading echo probe bound := by
  refine RootQueries.reading (by decide +kernel) ?_ _
  intro _ asked answered seen
  have same : answered = asked := List.mem_singleton.mp seen
  subst answered
  clear seen
  induction asked with
  | nil => exact fun _ _ h => by cases h
  | cons p _ ih => exact RootQueries.Preserves.copy ih

theorem echoed_answer : Fixed.StepValid echo probe bound test (.apply "Z" []) :=
  echo_agrees.iff.mpr ((checkStep_eq_some_iff _ _ _).mp (by decide +kernel))

end Queries

#print axioms needs_local_agreement
#print axioms echoed_answer

end Mettapedia.GSLT.LanguageDef.ConformanceControls

#print axioms Mettapedia.GSLT.LanguageDef.Conformance.checkClosedTerm_eq_true_iff
#print axioms Mettapedia.GSLT.LanguageDef.Conformance.admit_eq_ok_iff
#print axioms Mettapedia.GSLT.LanguageDef.Conformance.admit_eq_error_iff
#print axioms Mettapedia.GSLT.LanguageDef.WellSorted.ClosedTermWellSorted.of_sortedStep
#print axioms Mettapedia.GSLT.LanguageDef.WellSorted.ClosedTermWellSorted.of_step
#print axioms Mettapedia.GSLT.LanguageDef.WellSorted.ClosedTermWellSorted.of_alignedStep
#print axioms Mettapedia.GSLT.LanguageDef.WellSorted.ClosedTermWellSorted.of_referenceStep
#print axioms Mettapedia.GSLT.LanguageDef.WellSorted.ClosedTermWellSorted.of_directStep
#print axioms Mettapedia.GSLT.LanguageDef.Conformance.sorted_of_matchRule
#print axioms Mettapedia.GSLT.LanguageDef.Conformance.declaredReduct?_of_matchRule
#print axioms Mettapedia.GSLT.LanguageDef.ConformanceControls.successor_admitted
#print axioms Mettapedia.GSLT.LanguageDef.ConformanceControls.withMetavariable_refused
