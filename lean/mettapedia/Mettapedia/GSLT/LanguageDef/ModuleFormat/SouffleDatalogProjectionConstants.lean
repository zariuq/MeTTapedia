module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogProjectionRules
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogProjectionReference

/-! The four authored constant projections preserve the literal payload
exactly. Every reference step from such a call has the declared result;
matching another constructor or returning another value is impossible. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.ProgramProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match

namespace Constants

inductive Kind where
  | symbol | integer | unsigned | floating
  deriving DecidableEq, Repr

def index : Kind → Nat
  | .symbol => 37
  | .integer => 38
  | .unsigned => 39
  | .floating => 40

def sourceHead : Kind → String
  | .symbol => "dl-src:constant-symbol"
  | .integer => "dl-src:constant-integer"
  | .unsigned => "dl-src:constant-unsigned"
  | .floating => "dl-src:constant-float"

def targetHead : Kind → String
  | .symbol => "SymbolValue"
  | .integer => "IntegerValue"
  | .unsigned => "UnsignedValue"
  | .floating => "FloatValue"

def rule (kind : Kind) : RewriteRule :=
  language.rewrites[index kind]'(by cases kind <;> rw [authored_rule_count] <;> decide)

def call (kind : Kind) (payload : Pattern) : Pattern :=
  .apply "ProjectConstant" [.apply (sourceHead kind) [payload]]

def result (kind : Kind) (payload : Pattern) : Pattern := .apply (targetHead kind) [payload]

def bindings (payload : Pattern) : Bindings := [("source", payload)]

theorem rule_at (kind : Kind) : language.rewrites[index kind]? = some (rule kind) := by
  simp [rule]

theorem rule_left (kind : Kind) :
    (rule kind).left = .apply "ProjectConstant" [.apply (sourceHead kind) [.fvar "source"]] := by
  cases kind <;> decide +kernel

theorem rule_right (kind : Kind) :
    (rule kind).right = .apply (targetHead kind) [.fvar "source"] := by
  cases kind <;> decide +kernel

theorem rule_premises (kind : Kind) : (rule kind).premises = [] := by
  cases kind <;> decide +kernel

theorem cross_match (selected actual : Kind) (payload : Pattern) :
    matchPattern (rule selected).left (call actual payload) =
      if selected = actual then [bindings payload] else [] := by
  rw [rule_left]
  cases selected <;> cases actual <;>
    simp [call, sourceHead, bindings, matchPattern, matchArgs, mergeBindings]

theorem result_instantiated (sites : Pattern) (kind : Kind) (payload : Pattern) :
    applyBindingsScoped sites (bindings payload) 0 (rule kind).right = result kind payload := by
  rw [rule_right]
  simp [applyBindingsScoped_apply, applyBindingsScoped_fvar_zero, bindings, applyBindings, result]

theorem step (environment : Engine.RelationEnv) (kind : Kind) (payload : Pattern) :
    ReferenceStep.Step environment language (call kind payload) (result kind payload) := by
  apply step_of_applier
  refine ⟨index kind,rule kind,rule_at kind,bindings payload,?_,
    bindings payload,?_,result_instantiated ..⟩
  · simp [cross_match]
  · rw [rule_premises]; exact ⟨[],.nil _⟩

private theorem from_candidates {n : Nat} (h : n ∈ candidates "ProjectConstant") :
    ∃ k, n = index k := by
  rw [constant_candidates] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with m | m | m | m
  · exact ⟨.symbol,m⟩
  · exact ⟨.integer,m⟩
  · exact ⟨.unsigned,m⟩
  · exact ⟨.floating,m⟩

theorem step_only_result (environment : Engine.RelationEnv) (kind : Kind) (payload : Pattern)
    {target : Pattern} (stepped : ReferenceStep.Step environment language (call kind payload) target) :
    target = result kind payload := by
  obtain ⟨n,candidate,r,found,bs,matched,out,children,result⟩ :=
    (step_candidates_iff environment "ProjectConstant" _ target (by decide +kernel)).mp stepped
  obtain ⟨selected,rfl⟩ := from_candidates candidate
  obtain rfl := Option.some.inj (found.symm.trans (rule_at selected))
  change bs ∈ matchPattern (rule selected).left (call kind payload) at matched
  rw [cross_match] at matched
  split at matched
  · subst selected
    obtain rfl := List.mem_singleton.mp matched
    rw [rule_premises] at children
    obtain rfl := (ReferenceStep.premises_nil_iff ..).mp children
    exact result.symm.trans (result_instantiated ..)
  · contradiction

theorem step_exact (environment : Engine.RelationEnv) (kind : Kind) (payload target : Pattern) :
    ReferenceStep.Step environment language (call kind payload) target ↔ target = result kind payload := by
  constructor
  · exact step_only_result environment kind payload
  · rintro rfl
    exact step environment kind payload

theorem reference_agreement (kind : Kind) (payload : Pattern) :
    Reference.constant? (.apply (sourceHead kind) [payload]) = some (result kind payload) := by
  cases kind <;> rfl

theorem match_payload (kind : Kind) {source : Pattern} {initial : Bindings}
    (matched : initial ∈ matchPattern (rule kind).left (.apply "ProjectConstant" [source])) :
    ∃ payload, source = .apply (sourceHead kind) [payload] ∧ initial = bindings payload := by
  rw [rule_left] at matched
  have related := MatchSpec.matchPattern_sound matched
  cases related with
  | apply arguments _ =>
    cases arguments with
    | cons inside tail outerMerge =>
      cases tail
      cases inside with
      | apply payloads _ =>
        cases payloads with
        | cons payloadMatch rest payloadMerge =>
          cases rest
          cases payloadMatch with
          | fvar =>
            refine ⟨_, rfl, ?_⟩
            simp [mergeBindings] at payloadMerge outerMerge
            cases payloadMerge
            cases outerMerge
            rfl

theorem source_readback (environment : Engine.RelationEnv) {source target : Pattern}
    (stepped : ReferenceStep.Step environment language (.apply "ProjectConstant" [source]) target) :
    ∃ kind payload, source = .apply (sourceHead kind) [payload] := by
  obtain ⟨n,candidate,r,found,_,matched,_⟩ :=
    (step_candidates_iff environment "ProjectConstant" [source] target (by decide +kernel)).mp stepped
  obtain ⟨k,rfl⟩ := from_candidates candidate
  obtain rfl := Option.some.inj (found.symm.trans (rule_at k))
  obtain ⟨payload,m,_⟩ := match_payload k matched
  exact ⟨k,payload,m⟩

private theorem reference_source {source target : Pattern}
    (projected : Reference.constant? source = some target) :
    ∃ kind payload, source = .apply (sourceHead kind) [payload] ∧ target = result kind payload := by
  unfold Reference.constant? at projected
  split at projected
  · cases Option.some.inj projected
    exact ⟨.symbol, _, rfl, rfl⟩
  · cases Option.some.inj projected
    exact ⟨.integer, _, rfl, rfl⟩
  · cases Option.some.inj projected
    exact ⟨.unsigned, _, rfl, rfl⟩
  · cases Option.some.inj projected
    exact ⟨.floating, _, rfl, rfl⟩
  · cases projected

theorem reference_exact (environment : Engine.RelationEnv) (source target : Pattern) :
    ReferenceStep.Step environment language (.apply "ProjectConstant" [source]) target ↔
      Reference.constant? source = some target := by
  constructor
  · intro stepped
    obtain ⟨kind, payload, rfl⟩ := source_readback environment stepped
    have same : target = result kind payload := step_only_result environment kind payload stepped
    rw [same]
    exact reference_agreement kind payload
  · intro projected
    obtain ⟨kind, payload, rfl, rfl⟩ := reference_source projected
    exact step environment kind payload

#print axioms cross_match
#print axioms result_instantiated
#print axioms step
#print axioms step_only_result
#print axioms step_exact
#print axioms reference_agreement
#print axioms match_payload
#print axioms source_readback
#print axioms reference_exact

end Constants
end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.ProgramProjection
