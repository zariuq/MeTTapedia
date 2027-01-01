module

public import Mettapedia.OSLF.Framework.ObserverScopedTyping
public import Mettapedia.OSLF.Framework.ObserverScopedControls

/-!
# The rho instruments on typed open data

A PInput inside a PInput shadows the outside binder's display name. The
open name supplied to the outside binder must pass under the inner one,
and the free ambient process must move down exactly one index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Mettapedia.GSLT.LanguageDef.WellSorted

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {opened bags : List String} {free : FreeTypeContext} {Γ : List TypeExpr}

namespace Rho.Typed

abbrev scope := [TypeExpr.name,TypeExpr.proc]
abbrev freeNames := FreeTypeContext.empty
def inputRule := rhoCalc.terms[5]
def outputRule := rhoCalc.terms[4]

theorem input_member : inputRule ∈ rhoCalc.terms := List.getElem_mem (by decide)
theorem output_member : outputRule ∈ rhoCalc.terms := List.getElem_mem (by decide)

def payload := Pattern.apply "POutput" [.bvar 1,.bvar 3]
def continuation := input (.bvar 0) (some "x") payload
def args := [Pattern.bvar 0,Pattern.lambda (some "x") continuation]
def result := input (.bvar 0) (some "x") (.apply "POutput" [.bvar 1,.bvar 2])

theorem typed_output :
    HasType rhoCalc freeNames (TypeExpr.name :: TypeExpr.name :: scope) payload TypeExpr.proc := by
  refine HasType.constructor (rule := outputRule) output_member ?_
    (.cons trivial rfl (.bvar rfl) (.cons trivial rfl (.bvar rfl) .nil))
  rintro ⟨_,_,_,h⟩
  cases h

theorem typed_continuation :
    HasType rhoCalc freeNames (TypeExpr.name :: scope) continuation TypeExpr.proc := by
  refine HasType.constructor (rule := inputRule) input_member ?_
    (.cons trivial rfl (.bvar rfl) (.cons trivial rfl (.lambda typed_output) .nil))
  rintro ⟨_,_,_,h⟩
  cases h

theorem typed_args :
    ArgumentsHaveTypes rhoCalc freeNames scope args inputRule.params :=
  .cons trivial rfl (.bvar rfl) (.cons trivial rfl (.lambda typed_continuation) .nil)

theorem typed_input :
    HasType rhoCalc freeNames scope (.apply "PInput" args) TypeExpr.proc := by
  refine HasType.constructor (rule := inputRule) input_member ?_ typed_args
  rintro ⟨_,_,_,h⟩
  cases h

theorem typed_instrument :
    HasType extended freeNames scope
      (site.invoke (site.store (.lambda (some "x") continuation)) (.bvar 0)) TypeExpr.proc :=
  Site.invocation_typed (lang := rhoCalc) (cut := .hashBag) (opened := opened) (bags := bags)
    (s := site) (by rw [selected]; exact .head _) typed_continuation (.bvar rfl)

theorem typed_result (base : BasePremiseEvaluator) :
    Site.Applied base extended .hashBag site (.apply "PInput" args) (.bvar 0) result ∧
      HasType rhoCalc freeNames scope result TypeExpr.proc := by
  have observed : Site.Applied base extended .hashBag site (.apply "PInput" args) (.bvar 0) result := by
    refine (instantiate base (.bvar 0) (some "x") continuation (.bvar 0) result).mpr ?_
    simp [result,continuation,input,payload,Substitution.instantiateBVar,
      Substitution.instantiateBVarAt,Substitution.liftBVars]
  exact ⟨observed,Site.answer_typed (lang := rhoCalc) (cut := .hashBag)
    (opened := opened) (bags := bags) (r := inputRule) (i := ⟨1,by decide⟩)
    available rfl typed_args (.bvar rfl) observed⟩

theorem process_is_not_a_name : ¬ HasType rhoCalc freeNames scope (.bvar 1) TypeExpr.name := by
  intro h
  cases h with
  | bvar found => exact (by decide : TypeExpr.proc ≠ TypeExpr.name) (Option.some.inj found)

theorem preserves_two_occurrences (base : BasePremiseEvaluator) :
    let xs := [Pattern.bvar 1,.bvar 1]
    let out := Bag.reply "Proc" (.bvar 1) [.bvar 1]
    Step base extended (Bag.request "Proc" xs) out ∧
      HasType extended freeNames scope out (.base (Bag.pairSort "Proc")) := by
  intro xs out
  have actual : Step base extended (Bag.request "Proc" xs) out :=
    Bag.generated (lang := rhoCalc) (cut := .hashBag) (opened := opened) (bags := bags)
      (sort := "Proc") (.head _) xs 0 (by decide)
  exact ⟨actual,Bag.answer_typed (lang := rhoCalc) (cut := .hashBag)
    (opened := opened) (bags := bags) (free := freeNames) (Γ := scope) (.head _) cut
    (.cons (.bvar rfl) (.cons (.bvar rfl) (.nil _ _))) actual⟩

end Rho.Typed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

