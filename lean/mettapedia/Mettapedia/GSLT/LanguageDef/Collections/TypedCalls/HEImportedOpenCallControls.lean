module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# A repeated parameter type at an imported call

The first type of the first operand is incompatible with the imported second
operand. The next type of the first operand must be tried in its original
frame. If it is absent instead, the diagnostic shows the instantiated
parameter at the failing position.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedOpenCallControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open HEImportedPullControls (a b f x source thread)
open HEPullApplicability (PlanResult)

def y : Atom := .symbol "y"
def param : Atom := .var "t"
def arrow : Atom := .expression [.symbol "->", param, param, param]
def decl (subject type : Atom) : Atom := .expression [.symbol ":", subject, type]

def snapshot (firstOperandTypes : List Atom) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList (decl f arrow :: firstOperandTypes.map (decl x)), [7]⟩,
    fun _ => Space.ofList [decl y b]⟩, 1⟩

def site : CallSite where
  live := []
  scope := ["t"]
  operator := .ofAtom f
  arguments := [.ofAtom x, .ofAtom y]
  expected := b
  caller := Frame.empty

def result (types : List Atom) : PlanResult :=
  let ports := HEImportedPullApplicability.ports source site (HEPullClassComparison.comparison Policy.ready)
  (run (snapshot types).read (HEPullApplicability.plan Policy.ready site ports 50 thread)).answer.1

def resolvedSignature : PlanResult → Option (List Atom × Atom)
  | .decided [.invoke signature frame] =>
    let read := fun type => (frame.read Policy.ready (.ofAtom type)).erase
    some (signature.argumentTypes.map read, read signature.returnType)
  | _ => none

def diagnostics : PlanResult → Option (List Atom)
  | .decided offers => some (offers.filterMap fun | .diagnostic atom _ => some atom | _ => none)
  | _ => none

theorem incompatible_prefix_retries_the_original_frame :
    resolvedSignature (result [a, b]) = some ([b, b], b) := by
  cbv

theorem removing_the_second_candidate_exposes_the_reached_type :
    diagnostics (result [a]) = some [mkError site.expression (.badArgType 2 a b)] := by
  cbv

def represented : Bindings := ⟨[("y", .symbol "T")], [("x", "y")]⟩

theorem represented_agrees : BindingSourceAgreement Controls.argumentCastFrame.bindings represented := by
  constructor
  · intro valuation
    simp [Controls.argumentCastFrame, Controls.argumentCastBindings, Entry.Value.Controls.aliasBindings,
      represented, Bindings.assign, Bindings.isBound, Bindings.lookup, TypeBindingSatisfied, applyTypeValuation]
    constructor
    · intro satisfies
      refine ⟨?_, ?_⟩
      · simpa only [applyTypeValuation] using satisfies _ _ (Or.inr ⟨rfl, rfl⟩)
      · simpa only [applyTypeValuation] using satisfies _ _ (Or.inl ⟨rfl, rfl⟩)
    · rintro ⟨stored, agrees⟩ name value (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simpa only [applyTypeValuation] using agrees
      · simpa only [applyTypeValuation] using stored
  · intro name
    simp [Controls.argumentCastFrame, Controls.argumentCastBindings, Entry.Value.Controls.aliasBindings,
      represented, Bindings.assign, Bindings.isBound, Bindings.lookup, specBindingVars, TypeSubst.typeVars]
    tauto

def boundAlias : Frame := Controls.argumentCastFrame.represent represented represented_agrees

theorem stored_value_at_an_alias_is_preserved_or_rejected :
    HEPullClassComparison.family Policy.ready boundAlias (.var "x") (.symbol "T") = some [boundAlias] ∧
    HEPullClassComparison.family Policy.ready boundAlias (.symbol "Other") (.var "x") = some [] := by
  constructor <;> rfl

theorem wildcard_does_not_bind_the_parameter :
    HEPullClassComparison.family Policy.ready Frame.empty param Atom.atomType = some [Frame.empty] := by
  cbv

def aliasesAfter (family : Option (List Frame)) : Option (Bindings × Atom × Atom) :=
  match family with
  | some [frame] => some (frame.bindings, (frame.read Policy.ready (.var "x")).erase,
      (frame.read Policy.ready (.var "y")).erase)
  | _ => none

theorem constraining_a_free_alias_reaches_both_names :
    aliasesAfter (HEPullClassComparison.family Policy.ready Controls.representedAliasFrame (.var "x") (.symbol "T")) =
      some (Controls.representedAliasFrame.bindings.assign "x" (.symbol "T"), .symbol "T", .symbol "T") := by
  let start := Controls.representedAliasFrame
  have ordinary : HEPullSymbolComparison.closedFamily start (.var "x") (.symbol "T") = none := rfl
  have unvalued : start.bindings.classValues "x" = [] := by decide
  have representative : Entry.Value.resolve start.environment "x" = .var "y" := rfl
  rw [HEPullClassComparison.family, ordinary]
  change aliasesAfter (HEPullClassComparison.variableFamily Policy.ready start "x" (.symbol "T")) = _
  unfold HEPullClassComparison.variableFamily
  split
  next typed =>
    split
    next empty =>
      split
      next name resolved =>
        have same := Entry.Value.var.inj (resolved.symm.trans representative)
        subst name
        let reached := HEPullClassComparison.constrainFreeClass Policy.ready start "x" "y" (.symbol "T")
          typed.1 typed.2.1 typed.2.2 empty resolved
        change some (reached.val.bindings, (reached.val.read Policy.ready (.var "x")).erase,
          (reached.val.read Policy.ready (.var "y")).erase) = _
        have context : reached.val.environment = [("y", .symbol "T"), ("x", .symbol "T")] := by
          change Entry.Value.bind Policy.ready.rebuilding [("x", .var "y")] "y" (.ofAtom (.symbol "T")) = _
          simp [Entry.Value.bind, Entry.Value.ofAtom, Entry.Value.substitute, Entry.Value.resolve, List.lookup]
        simp [Frame.read, reached.property.2.2, context, Entry.Value.substitute, Entry.Value.resolve,
          Entry.Value.erase, start, List.lookup]
      all_goals first | contradiction | rename_i noMatch; exact (noMatch "y" representative).elim
    next prior rest hasValue => rw [unvalued] at hasValue; cases hasValue
  next denied => exact (denied (by decide)).elim

/-! The absence of a direct class value does not imply the variable is free.
An equality between two compound values can pin it indirectly. -/

def boxed (value : Atom) : Atom := .expression [.symbol "Box", value]

def indirectBindings : Bindings :=
  ⟨[("left", boxed (.var "t")), ("right", boxed a)], [("left", "right")]⟩

def indirectEnvironment : Entry.Value.Environment :=
  [("left", .ofAtom (boxed a)), ("right", .ofAtom (boxed a)), ("t", .ofAtom a)]

theorem indirect_certificate :
    ReadoutCertificate indirectBindings (Entry.Value.eraseEnvironment indirectEnvironment) := by
  apply ReadoutCertificate.of_normal_theory
  · simp [indirectEnvironment, Entry.Value.eraseEnvironment, TypeSubst.Normal, TypeSubst.keys,
      TypeSubst.typeVars, TypeSubst.typeVarsList, boxed, a, or_imp, and_imp, forall_and]
  · intro valuation
    simp [indirectEnvironment, Entry.Value.eraseEnvironment,
      Spec.Type.Presentation.Theory.TypeSubstSatisfied, indirectBindings, TypeBindingSatisfied,
      boxed, a, applyTypeValuation, or_imp, and_imp, forall_and]
    constructor
    · rintro ⟨left, right, value⟩
      exact ⟨⟨by rw [value]; exact left, right⟩, left.trans right.symm⟩
    · rintro ⟨⟨left, right⟩, same⟩
      have components := Atom.expression.inj (left.symm.trans (same.trans right))
      exact ⟨same.trans right, right, (List.cons.inj (List.cons.inj components).2).1⟩

def indirectFrame : Frame := ⟨indirectBindings, indirectEnvironment, indirect_certificate⟩
def indirectTrial : Bindings := indirectBindings.assign "t" b

theorem acyclic_raw_binding_can_be_inconsistent :
    indirectTrial.hasLoop = false ∧
      Spec.Type.TypeMatchRel param b indirectFrame.bindings indirectTrial := by
  refine ⟨by decide, ?_⟩
  have absent : indirectBindings.classValues "t" = [] := by decide
  have actual := (ClassTypeComparison.source_iff indirectBindings "t" b (by decide) (by decide) (by decide)
    (by simp [absent]) indirectTrial).1
  exact actual.mpr (by simp [ClassTypeComparison.compare, indirectTrial, absent])

theorem no_valuation_can_override_the_indirect_constraint :
    ¬ ∃ valuation, TypeBindingSatisfied valuation indirectFrame.bindings ∧
      Spec.Type.MatchModels.Fits valuation param b := by
  rintro ⟨valuation, before, fits⟩
  have refined := (indirectFrame.certified.theory valuation).mpr before
    "t" a (by simp [indirectFrame, indirectEnvironment, Entry.Value.eraseEnvironment])
  have agrees : valuation "t" = a := by simpa [a, applyTypeValuation] using refined
  have different : valuation "t" = b := by
    simpa [Spec.Type.MatchModels.Fits, Spec.Type.MatchModels.Widens, param, b,
      Atom.undefinedType, Atom.atomType, applyTypeValuation] using fits
  exact (by decide : a ≠ b) (agrees.symm.trans different)

theorem raw_comparison_cannot_treat_the_conflict_as_an_answer_or_rejection :
    HEPullClassComparison.family Policy.ready indirectFrame param b = none ∧
      ¬ ∃ answer, TypeCheckRel Policy.ready param indirectFrame b answer := by
  constructor
  · have unvalued : indirectFrame.bindings.classValues "t" = [] := by decide
    have ordinary : HEPullSymbolComparison.closedFamily indirectFrame param b = none := rfl
    have resolved : Entry.Value.resolve indirectFrame.environment "t" = .symbol "A" := by
      simp [indirectFrame, indirectEnvironment, Entry.Value.resolve, Entry.Value.ofAtom, List.lookup, a]
    rw [HEPullClassComparison.family, ordinary]
    change HEPullClassComparison.variableFamily Policy.ready indirectFrame "t" b = none
    unfold HEPullClassComparison.variableFamily
    split
    next typed =>
      split
      next empty => split <;> first | rfl | rename_i name different; rw [resolved] at different; cases different
      next prior rest hasValue => rw [unvalued] at hasValue; cases hasValue
    next _ => rfl
  · rintro ⟨answer, checked⟩
    cases checked with
    | rejected missing => exact missing indirectTrial acyclic_raw_binding_can_be_inconsistent.2
    | @accepted after reached =>
      obtain ⟨valuation, model⟩ := after.certified.satisfiable
      exact no_valuation_can_override_the_indirect_constraint
        ⟨valuation, (Spec.Type.MatchModels.solutions reached.source valuation).mp model⟩

#print axioms incompatible_prefix_retries_the_original_frame
#print axioms removing_the_second_candidate_exposes_the_reached_type
#print axioms stored_value_at_an_alias_is_preserved_or_rejected
#print axioms wildcard_does_not_bind_the_parameter
#print axioms constraining_a_free_alias_reaches_both_names
#print axioms raw_comparison_cannot_treat_the_conflict_as_an_answer_or_rejection

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedOpenCallControls

end
