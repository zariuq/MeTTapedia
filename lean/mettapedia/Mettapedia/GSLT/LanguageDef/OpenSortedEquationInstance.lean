module

public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance

/-!
# Sorted authored equation instances at the root of a free-variable context

The disciplined equation theory reads its instances at typed places of terms
closed in free atoms (`SortedEquationInstance`).  An instance at the root of a
term with free atoms needs the bindings discipline in an explicit context: the
one `SortedBindings` judgment, read with the free context of the instance, each
value under no binder of the equation.  This relation feeds the generated
equation theory; it changes neither the authored equation matcher nor the
disciplined theory.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationSemantics

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted

/-- A sorted equation instance with an explicit free-variable context.
The matcher and premise derivation are exactly the canonical authored ones;
the extra premise checks only the final schema substitution. -/
inductive OpenSortedEquationInstanceAt
    (free : FreeTypeContext) (base : BasePremiseEvaluator)
    (language : LanguageDef.Source) : Nat → Pattern → Pattern → Prop where
  | forward
      {fuel : Nat} {equation : Equation} {source target : Pattern}
      {initialBindings finalBindings : Bindings} :
      List.Mem equation language.equations → readsRaw equation = true →
      initialBindings ∈ matchPattern equation.left source →
      PremisesAt base language fuel initialBindings equation.premises
        finalBindings →
      SortedBindings language free [] BinderScope.empty equation.typeContext finalBindings →
      applyBindings finalBindings equation.right = target →
      (plain : keepsPlace equation = true := by decide +kernel) →
      OpenSortedEquationInstanceAt free base language fuel source target
  | reverse
      {fuel : Nat} {equation : Equation} {source target : Pattern}
      {initialBindings finalBindings : Bindings} :
      List.Mem equation language.equations → readsRaw equation = true →
      initialBindings ∈ matchPattern equation.right source →
      PremisesAt base language fuel initialBindings equation.premises
        finalBindings →
      SortedBindings language free [] BinderScope.empty equation.typeContext finalBindings →
      applyBindings finalBindings equation.left = target →
      (plain : keepsPlace equation = true := by decide +kernel) →
      OpenSortedEquationInstanceAt free base language fuel source target

def OpenSortedEquationInstance
    (free : FreeTypeContext) (base : BasePremiseEvaluator)
    (language : LanguageDef.Source) (source target : Pattern) : Prop :=
  ∃ fuel, OpenSortedEquationInstanceAt free base language fuel source target

/-- Explicit typing narrows the existing raw instance relation. -/
theorem equationInstance_of_openSortedEquationInstance
    {free : FreeTypeContext} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {source target : Pattern}
    (sorted : OpenSortedEquationInstance free base language source target) :
    EquationInstance base language source target := by
  obtain ⟨fuel, instance'⟩ := sorted
  refine ⟨fuel, ?_⟩
  cases instance' with
  | forward member raw matched premises _ applied plain =>
      exact EquationInstanceAt.forward member raw matched premises applied plain
  | reverse member raw matched premises _ applied plain =>
      exact EquationInstanceAt.reverse member raw matched premises applied plain

/-- A type-checked open instance is a generator of the canonical authored
equation theory; this is inclusion, not an identification of the relations. -/
theorem equationEquiv_of_openSortedEquationInstance
    {free : FreeTypeContext} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {source target : Pattern}
    (sorted : OpenSortedEquationInstance free base language source target) :
    EquationEquiv base language source target :=
  equationInstance_equivalent
    (equationInstance_of_openSortedEquationInstance sorted)

#print axioms equationInstance_of_openSortedEquationInstance
#print axioms equationEquiv_of_openSortedEquationInstance

end Mettapedia.GSLT.LanguageDef.EquationSemantics
