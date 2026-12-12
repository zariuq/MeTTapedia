module

public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardControls

/-! # Constructed arguments of a scoped rule occurrence

A declared source occurrence may apply a captured body to a constructed
name. The directional backend currently transports indices. This witnesses
a semantic gap at a use site with a perfectly ordinary capture site.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Uniform.DeclaredTriples (RenamedOccurrence producedOccurrences)
open DeclaredRewriteRuleControls (start)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest)

/-- A constructed argument at any produced occurrence excludes the
index-only table whenever the rule genuinely uses the declaration. -/
theorem excludes_directional {r : RewriteRule} {d : RuleBindingSpec} (given : r.bindings = some d)
    (direction : ReferenceStep.readsByCapture r = false) {u : RenamedOccurrence}
    (used : u ∈ (producedOccurrences r).2.1) {xs : List Pattern} {ctor : String} {fields : List Pattern}
    (actual : RuleBinding.arguments? r d u.name .right u.path = some xs) (made : Pattern.apply ctor fields ∈ xs) :
    directionalRowCheck r = false := by
  cases h : directionalRowCheck r with
  | false => rfl
  | true =>
    cases (directionalRowCheck_iff r).mp h with
    | capture compat _ _ _ _ =>
      have same : ReferenceStep.readsByCapture r = true := by
        simpa [given] using (Bool.and_eq_true_iff.mp compat).2
      rw [direction] at same
      cases same
    | declaredUse spec assigned _ _ _ _ _ _ _ _ _ law =>
      obtain rfl : spec = d := Option.some.inj (assigned.symm.trans given)
      obtain ⟨_,ids,_,eq,_,_,_⟩ := law u used
      obtain rfl := Option.some.inj (actual.symm.trans eq)
      obtain ⟨i,_,absurd⟩ := List.mem_map.mp made
      cases absurd

/-- The rejection also occurs in the actual clause compiler, before any
target clause can be emitted for this non-capture rule. -/
theorem no_directional_clause {r : RewriteRule} {d : RuleBindingSpec} (given : r.bindings = some d)
    (direction : ReferenceStep.readsByCapture r = false) {u : RenamedOccurrence}
    (used : u ∈ (producedOccurrences r).2.1) {xs : List Pattern} {ctor : String} {fields : List Pattern}
    (actual : RuleBinding.arguments? r d u.name .right u.path = some xs) (made : Pattern.apply ctor fields ∈ xs) :
    Uniform.DeclaredRewriteRules.lower? r = none := by
  have failed := excludes_directional given direction used actual made
  have cap : Uniform.StepPremises.captureCompatible r = false := by
    simp [Uniform.StepPremises.captureCompatible,direction,given]
  simp only [directionalRowCheck,cap,Bool.false_eq_true,↓reduceIte,given,Option.any_some] at failed
  simp [Uniform.DeclaredRewriteRules.lower?,Uniform.StepPremises.captureReadable,cap,given,failed]

protected def namePair (x y : Pattern) := Pattern.apply "Join" [x,y]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse (namePair)
protected def joinCtor := constructorRow "Join" "Name" [baseParam "a" "Name",baseParam "b" "Name"]

protected def applyToPair (r : RewriteRule) : RewriteRule :=
  {r with bindings := r.bindings.map fun d => {d with occurrences := d.occurrences.map fun use =>
    if use.site == .right then {use with arguments := [namePair (.bvar 0) (.bvar 1),.bvar 0]} else use}}

open CompoundUse (joinCtor applyToPair)

protected def language := {guest with terms := guest.terms ++ [joinCtor], «rewrites» := guest.rewrites.map applyToPair}
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse (language)

protected def result (x y : Pattern) : Pattern := .apply "Result" [.apply "Nu" [.lambda none
  (.apply "Nu" [.lambda none (.apply "Out" [x,y])])]]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse (result)

protected def cases_ : Bool × List Bool × List Pattern :=
  let step := (ReferenceStep.stepsAt Engine.RelationEnv.empty language 1 start).map Prod.snd
  (language.validate.isEmpty,language.rewrites.map directionalRowCheck,step)

open CompoundUse (cases_)

set_option maxHeartbeats 1500000 in
/-- Actual reference evaluation produces exactly the constructed name.
Removing this argument's constructor, or falling back to capture order,
changes the returned body. -/
theorem compound_source : cases_ = (true,[false],[result (namePair (.bvar 0) (.bvar 1)) (.bvar 0)]) := by decide_cbv

set_option maxHeartbeats 1500000 in
theorem backend_refuses : (Uniform.DeclaredRewriteRules.compile? language).isNone = true ∧
    LanguageDef.WellSorted.checkOpenPatternWellSorted language
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Proc") start = true ∧
    LanguageDef.WellSorted.checkOpenPatternWellSorted language
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Proc") (result (namePair (.bvar 0) (.bvar 1)) (.bvar 0)) = true := by
  decide_cbv

set_option maxHeartbeats 1500000 in
theorem reference_outputs : (ReferenceStep.stepsAt Engine.RelationEnv.empty language 1 start).map Prod.snd =
    [result (namePair (.bvar 0) (.bvar 1)) (.bvar 0)] := congrArg (fun x => x.2.2) compound_source

#print axioms excludes_directional
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.CompoundUse
