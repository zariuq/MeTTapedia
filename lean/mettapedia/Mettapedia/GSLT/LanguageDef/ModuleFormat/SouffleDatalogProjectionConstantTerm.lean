module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogProjectionConstants

/-! Conditional term projection uses the actual retained child-step premise.
Its reference steps are exactly the successful constant projections, with the
projected value wrapped as an argument. Other term rules cannot fire here. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.ProgramProjection.ConstantTerm

open Mettapedia.OSLF.MeTTaIL Syntax Match

def rule : RewriteRule := language.rewrites[36]'(by rw [authored_rule_count]; decide)
def call (source : Pattern) : Pattern := .apply "ProjectTerm" [.apply "dl-src:term-constant" [source]]
def result (value : Pattern) : Pattern := .apply "ValueArgument" [value]
def initial (source : Pattern) : Bindings := [("source", source)]
def extended (source value : Pattern) : Bindings := [("value", value), ("source", source)]
def premiseSource : Pattern := .apply "ProjectConstant" [.fvar "source"]
def premise : Premise := .congruence premiseSource (.fvar "value")

theorem rule_at : language.rewrites[36]? = some rule := by simp [rule]
theorem rule_left : rule.left =
    .apply "ProjectTerm" [.apply "dl-src:term-constant" [.fvar "source"]] := by decide +kernel
theorem rule_right : rule.right = .apply "ValueArgument" [.fvar "value"] := by decide +kernel
theorem rule_premises : rule.premises = [premise] := by decide +kernel

theorem match_call (source : Pattern) : matchPattern rule.left (call source) = [initial source] := by
  rw [rule_left]
  simp [call, initial, matchPattern, matchArgs, mergeBindings]

theorem source_instantiated (sites source : Pattern) :
    applyBindingsScoped sites (initial source) 0 premiseSource = .apply "ProjectConstant" [source] := by
  simp [premiseSource, initial, applyBindingsScoped_apply, applyBindingsScoped_fvar_zero, applyBindings]

/-- The rule captures every metavariable at the root. -/
theorem rule_sites_root :
    ReferenceStep.RootCalls.Rooted (ReferenceStep.Inputs.schematic.sites rule) :=
  captures (List.mem_of_getElem? rule_at)

theorem result_instantiated (sites source value : Pattern) :
    applyBindingsScoped sites (extended source value) 0 rule.right = result value := by
  rw [rule_right]
  simp [result, extended, applyBindingsScoped_apply, applyBindingsScoped_fvar_zero, applyBindings]

theorem step (environment : Engine.RelationEnv) {source value : Pattern}
    (projected : Reference.constant? source = some value) :
    ReferenceStep.Step environment language (call source) (result value) := by
  apply step_of_applier
  refine ⟨36,rule,rule_at,initial source,?_,extended source value,?_,result_instantiated ..⟩
  · simp [match_call]
  · rw [rule_premises,ReferenceStep.premises_cons_iff]
    refine ⟨extended source value,?_,⟨[],.nil _⟩⟩
    rw [premise,ReferenceStep.RootCalls.call environment language _ _ _ _ _ rule_sites_root]
    · refine ⟨value,[("value",value)],?_,by simp [matchPattern],?_⟩
      · rw [source_instantiated];exact (Constants.reference_exact ..).mpr projected
      · simp [initial,extended,mergeBindings]
    · rfl

private theorem variable_rule_left :
    (language.rewrites[34]'(by rw [authored_rule_count]; decide)).left =
      .apply "ProjectTerm" [.apply "dl-src:term-variable" [.fvar "identifier"]] := by decide +kernel

private theorem anonymous_rule_left :
    (language.rewrites[35]'(by rw [authored_rule_count]; decide)).left =
      .apply "ProjectTerm" [.apply "dl-src:term-anonymous" []] := by decide +kernel

theorem step_readback (environment : Engine.RelationEnv) {source target : Pattern}
    (stepped : ReferenceStep.Step environment language (call source) target) :
    ∃ value, Reference.constant? source = some value ∧ target = result value := by
  obtain ⟨ruleIndex,candidate,selected,found,start,matched,final,premises,reduced⟩ :=
    (step_candidates_iff environment "ProjectTerm" _ target (by decide +kernel)).mp stepped
  rw [term_candidates] at candidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at candidate
  rcases candidate with rfl | rfl | rfl
  · have atRule : language.rewrites[34]? =
        some (language.rewrites[34]'(by rw [authored_rule_count]; decide)) := by simp
    rw [atRule] at found
    cases Option.some.inj found
    simp only [variable_rule_left] at matched
    simp [matchPattern, matchArgs] at matched
  · have atRule : language.rewrites[35]? =
        some (language.rewrites[35]'(by rw [authored_rule_count]; decide)) := by simp
    rw [atRule] at found
    cases Option.some.inj found
    simp only [anonymous_rule_left] at matched
    simp [matchPattern, matchArgs] at matched
  · rw [rule_at] at found
    cases Option.some.inj found
    change start ∈ matchPattern rule.left (call source) at matched
    simp only [match_call, List.mem_singleton] at matched
    subst start
    rw [rule_premises] at premises
    rw [ReferenceStep.premises_cons_iff] at premises
    obtain ⟨b,child,remaining⟩ := premises
    have same := (ReferenceStep.premises_nil_iff ..).mp remaining
    subst final
    rw [premise,ReferenceStep.RootCalls.call environment language _ _ _ _ _ rule_sites_root] at child
    · obtain ⟨v,m,step,hit,used⟩ := child
      rw [source_instantiated] at step
      simp only [matchPattern,List.mem_singleton] at hit
      subst m
      have actual : b = extended source v := by
        exact (Option.some.inj used).symm
      subst b
      exact ⟨v,(Constants.reference_exact ..).mp step,reduced.symm.trans (result_instantiated ..)⟩
    · rfl

theorem reference_exact (environment : Engine.RelationEnv) (source target : Pattern) :
    ReferenceStep.Step environment language (call source) target ↔
      ∃ value, Reference.constant? source = some value ∧ target = result value := by
  constructor
  · exact step_readback environment
  · rintro ⟨value, projected, rfl⟩
    exact step environment projected

#print axioms match_call
#print axioms source_instantiated
#print axioms result_instantiated
#print axioms step
#print axioms step_readback
#print axioms reference_exact

end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.ProgramProjection.ConstantTerm
