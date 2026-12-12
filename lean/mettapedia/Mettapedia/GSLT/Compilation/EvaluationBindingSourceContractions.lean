module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
public import Mettapedia.GSLT.Compilation.EvaluationRuleBindings
public import Mettapedia.GSLT.Compilation.EvaluationScopedContraction
import all Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # Forward declared occurrences in a generated contraction

Adding the machine constructor and its fresh continuation shifts each
guest path by one edge. The first binding and its capture depth remain the
same. The resulting renaming is identical on every locally nameless body.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

open Mettapedia.OSLF.MeTTaIL
open Syntax DeclaredInstantiation RuleBinding
open ReferenceStep (captureSitesOf)
open Match (captureDepth)
open Uniform.DeclaredTriples
open private same_capture from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

private theorem binding_args (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat)
    (sort k x : String) (apart : k ≠ x) (depth : Nat) :
    bindingArguments? (contractionRule n r i sort k) (completedBindings k d) depth x =
      bindingArguments? r d depth x := by
  let w := contractionRule n r i sort k
  have shape : w.left = .apply (n.reduce sort) [r.left,.fvar k] := rfl
  change bindingArguments? w _ depth x = _
  unfold bindingArguments?
  rw [shape]
  cases h : firstOccurrence? x r.left with
  | none => simp [firstOccurrence?,firstOccurrenceList?,h,apart]
  | some path =>
    simp only [firstOccurrence?,firstOccurrenceList?,h]
    exact contraction_arguments n r i sort k d x .left path apart

private theorem wrapper_apart (n : Layout) (r : RewriteRule) {use : RenamedOccurrence}
    (member : use ∈ (producedOccurrences r).2.1) : n.wrapperName r ≠ use.name := by
  have names := (rewriteOccurrences_occurrences _ _ [] 0 0 r.right use member).1
  change use.name ∈ Uniform.OrderedMatching.names r.left at names
  rw [←Uniform.DeclaredTripleInstances.freeFvarNames_eq_names] at names
  have fresh := n.wrapperName_fresh r
  intro eq
  apply fresh
  simp [eq,ruleNames,names]

/-- Every old right-hand use, including a nonidentity permutation, keeps
the exact same forward renaming in the emitted contraction. The temporary
register name used by the target occurrence may vary. -/
theorem contraction_renaming (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat) (sort : String)
    {use : RenamedOccurrence} (member : use ∈ (producedOccurrences r).2.1) (held : String) :
    let k := n.wrapperName r
    let w := contractionRule n r i sort k
    occurrenceRenaming? w (completedBindings k d) (captureSitesOf w.left [])
      {use with fresh := held, path := 0 :: use.path} =
    occurrenceRenaming? r d (captureSitesOf r.left []) use := by
  dsimp only
  let k := n.wrapperName r
  let w := contractionRule n r i sort k
  have apart := wrapper_apart n r member
  have depth : captureDepth use.name 0 (captureSitesOf w.left []) = captureDepth use.name 0 (captureSitesOf r.left []) :=
    same_capture (n.reduce sort) r.left k use.name apart
  have useArgs : arguments? w (completedBindings k d) use.name .right (0::use.path) =
      arguments? r d use.name .right use.path := contraction_arguments n r i sort k d use.name .right use.path apart
  change occurrenceRenaming? w (completedBindings k d) (captureSitesOf w.left [])
    {use with fresh := held, path := 0 :: use.path} = _
  have bindArgs (j : Nat) : bindingArguments? w (completedBindings k d) j use.name =
      bindingArguments? r d j use.name := binding_args n r d i sort k use.name apart j
  simp only [occurrenceRenaming?,depth,bindArgs,useArgs]

/-- The wrapper instantiates a held guest value by the source forward map
at every ambient context that contains the value's free indices. -/
theorem contraction_uses_source_renaming (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat)
    (sort : String) {use : RenamedOccurrence} (member : use ∈ (producedOccurrences r).2.1)
    {ρ : Uniform.RenamingClauses.Renaming}
    (renamed : occurrenceRenaming? r d (captureSitesOf r.left []) use = some ρ)
    (held : String) {bs : Match.Bindings} {ambient : Nat} {key : String} {v : Pattern}
    (found : bs.find? (·.1 == use.name) = some (key,v))
    (fits : v.looseBVarRange - (captureDepth use.name 0 (captureSitesOf r.left [])).getD 0 ≤ ambient) :
    let k := n.wrapperName r
    let w := contractionRule n r i sort k
    ScopedRuleMatching.instantiateWith? Substitution.instantiateBVar w (completedBindings k d) ambient .right
      (0::use.path) use.depth (assignment w (completedBindings k d) (captureSitesOf w.left []) ambient bs)
      (.fvar use.name) = some (LanguageDef.ContextSubstitution.renameAmbientBVarsAt ρ.apply 0 v) := by
  have forward := (contraction_renaming n r d i sort member held).trans renamed
  apply occurrenceRenaming?_value forward found
  exact (same_capture (n.reduce sort) r.left (n.wrapperName r) use.name (wrapper_apart n r member)).symm ▸ fits

/-- The actual public emitter contains the contraction at the declared source
index and sort, with its binding declaration installed on the raw row.
Each guest output occurrence computes exactly its original renaming. -/
theorem emitted_directional_contraction (m : Control.AuthoredEvaluation.Machine) (base : BaseSlots m)
    (located : LocatedRoots m) {r : RewriteRule} {d : RuleBindingSpec}
    (declared : r.bindings = some d) {i : Nat} (index : m.language.rewrites[i]? = some r)
    {sort : String} (root : .base sort ∈ Uniform.WellFormedCheck.ruleSorts m.language r) :
    let n := layout m.language
    let k := n.wrapperName r
    ∃ c w, emit m = .ok c ∧ w ∈ Administration.rawRows c ∧ w = contractionRule n r i sort k ∧
      w.bindings = some (completedBindings k d) ∧ ∀ use ∈ (producedOccurrences r).2.1, ∀ held,
        occurrenceRenaming? w (completedBindings k d) (captureSitesOf w.left [])
          {use with fresh := held, path := 0 :: use.path} =
        occurrenceRenaming? r d (captureSitesOf r.left []) use := by
  obtain ⟨c,em⟩ := (emission_coverage m).mpr ⟨base,located⟩
  refine ⟨c,_,em,Administration.emitted_contraction em index root,rfl,?_,?_⟩
  · simp [contractionRule,declared]
  · exact fun _ mem held => contraction_renaming _ _ _ _ _ mem held

#print axioms emitted_directional_contraction
#print axioms contraction_renaming
#print axioms contraction_uses_source_renaming
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
