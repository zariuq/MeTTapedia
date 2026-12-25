module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Files
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.TheoryAgreement

/-!
# What the kernel page answers for a theory of the logic's page

A theory on the page of the logic adds constants with their types and equations. Such a theory is a signature, and a
file can declare it: a constant with its type, an equation as a rewrite rule, and associativity and commutativity of a
symbol by one word. What the kernel page then answers about terms of the calculus, the page of the logic derives from
the theory.

* `typed_on_page`: a term that the kernel page checks has its type on the page of the logic.
* `equal_on_page`: two terms that it compares with success are equal there.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Facts)
open FamilyFormation (equation)
open FamilyFormation.WrittenOut (T)
open DeduktiLogicSource (InScope scopeOf Theories.page)
open DeduktiLogicSource.Theories (Text closedBodies closedTypes)

variable {V : Type} [DecidableEq V] {X : Text} {rules : List (Scheme DeduktiLogicSource.H ParametricDecode.Rule)}
  (proper : X.Proper) (read : FamilyFormation.readings (Theories.page X.declared rules) = .ok (X.inferences rules))
  {C : GuardedPremises.Interpretation (names (V := V))}
  (D : GuardedPremises.Interpretation (DeduktiLogicSource.Theories.names (V := V) X.declared))
  {Δ : Ctx} {hs : Facts Judged (names (V := V)) (scopeIn Δ)} (declared : HasContext Δ hs) (context : InScope Δ)
  {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A)
include proper read declared context term type

set_option smartUnfolding false in
/-- **What the kernel page checks, the page of the logic derives with the theory.** -/
theorem typed_on_page {v : T names (scopeIn Δ) expr}
    (checked : Answered C X.theory ⟨scopeIn Δ, hs, checks v (expression Δ A) (expression Δ t)⟩) :
    X.Derives rules D ⟨scopeOf Δ, DeduktiLogicSource.Theories.hypotheses Δ, DeduktiLogicSource.Theories.typed
      (DeduktiLogicSource.Theories.expression Δ t) (DeduktiLogicSource.Theories.expression Δ A)⟩ :=
  (DeduktiLogicSource.Theories.agreement proper read D context term type).mpr
    (typed_of_file (C := C) (told := Tells X.theory) (t := v) (closedBodies X) (closedTypes proper) (fun _ _ => id)
      declared context term type checked)

set_option smartUnfolding false in
/-- **What it compares is equal there.** -/
theorem equal_on_page
    (compared : Answered C X.theory ⟨scopeIn Δ, hs, same (expression Δ t) (expression Δ A)⟩) :
    X.Derives rules D ⟨scopeOf Δ, DeduktiLogicSource.Theories.hypotheses Δ, equation
      (DeduktiLogicSource.Theories.expression Δ t) (DeduktiLogicSource.Theories.expression Δ A)⟩ :=
  (DeduktiLogicSource.Theories.agreement_equal proper read D context term type).mpr
    (convertible_of_file (C := C) (told := Tells X.theory) (closedBodies X) (closedTypes proper) (fun _ _ => id)
      declared context term type compared)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
