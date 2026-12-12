module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews

/-! Source-independent fact enumeration. The two authored rules enumerate an
ordered vector; a compiled clause filters their results with its own atom
pattern, sharing the clause's variable bindings across premises. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat

namespace DatalogLookupAuthoring
open DatalogAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/module/DatalogIRLookup.module"
#module_roundtrip DatalogIRLookup
end DatalogLookupAuthoring

namespace DatalogIR.Lookup

open Mettapedia.OSLF.MeTTaIL Syntax Match
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def language? : Option LanguageDef := DatalogLookupAuthoring.DatalogIRLookup.language.toOption
def language : LanguageDef := module_language_view% language?
theorem language_exact : language? = some language := by decide +kernel

def here : RewriteRule := language.rewrites[0]'(by decide +kernel)
def later : RewriteRule := language.rewrites[1]'(by decide +kernel)
def vector (facts : List Pattern) : Pattern := .collection .vec facts none
def call (facts : List Pattern) : Pattern := .apply "LookupFact" [vector facts]
def initial (fact : Pattern) (rest : List Pattern) : Bindings := [("rest",vector rest),("fact",fact)]
def extended (fact : Pattern) (rest : List Pattern) (result : Pattern) : Bindings :=
  ("result",result) :: initial fact rest

def childSource : Pattern := .apply "LookupFact" [.fvar "rest"]
def premise : Premise := .congruence childSource (.fvar "result")

theorem here_at : language.rewrites[0]? = some here := by simp [here]
theorem later_at : language.rewrites[1]? = some later := by simp [later]
theorem here_left : here.left = .apply "LookupFact" [.collection .vec [.fvar "fact"] (some "rest")] := by decide +kernel
theorem later_left : later.left = here.left := by decide +kernel
theorem here_right : here.right = .fvar "fact" := by decide +kernel
theorem later_right : later.right = .fvar "result" := by decide +kernel
theorem here_premises : here.premises = [] := by decide +kernel
theorem later_premises : later.premises = [premise] := by decide +kernel

theorem here_byCapture : ReferenceStep.leftByCapture here = true := by decide +kernel
theorem later_byCapture : ReferenceStep.leftByCapture later = true := by decide +kernel

theorem match_here (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.matchRule here (call (fact :: rest)) = [initial fact rest] := by
  rw [ReferenceStep.matchRule_eq_matchPattern here_byCapture, here_left]
  simp [call,vector,initial,matchPattern,matchArgs,mergeBindings]

theorem match_later (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.matchRule later (call (fact :: rest)) = [initial fact rest] := by
  rw [ReferenceStep.matchRule_eq_matchPattern later_byCapture, later_left,
    ← ReferenceStep.matchRule_eq_matchPattern here_byCapture]
  exact match_here fact rest

theorem rest_captured : captureDepth "rest" 0 (ReferenceStep.captureSites later) = some 0 := by decide +kernel

theorem premise_depth :
    ReferenceStep.stepDepth (ReferenceStep.captureSites later) (.congruence childSource (.fvar "result")) = 0 := by
  kernel_reflexivity

theorem child_instantiated (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.applyBindingsMoved? (ReferenceStep.captureSites later) (initial fact rest)
      (ReferenceStep.stepDepth (ReferenceStep.captureSites later) (.congruence childSource (.fvar "result")))
      childSource = some (call rest) := by
  rw [premise_depth, childSource, ReferenceStep.applyBindingsMoved?_apply, ReferenceStep.applyBindingsMovedList?_cons,
    ReferenceStep.applyBindingsMovedList?_nil]
  simp [ReferenceStep.applyBindingsMoved?, initial, rest_captured, ReferenceStep.moveBVars,
    Substitution.liftBVars_zero, call]

theorem here_instantiated (sites fact : Pattern) (rest : List Pattern) :
    applyBindingsScoped sites (initial fact rest) 0 here.right = fact := by
  rw [here_right]
  simp [initial,applyBindingsScoped_fvar_zero,applyBindings]

theorem later_instantiated (sites fact result : Pattern) (rest : List Pattern) :
    applyBindingsScoped sites (extended fact rest result) 0 later.right = result := by
  rw [later_right]
  simp [extended,applyBindingsScoped_fvar_zero,applyBindings]

theorem here_reduct (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.ruleReduct? here (initial fact rest) = some fact := by
  rw [ReferenceStep.ruleReduct?_of_readsByCapture (by decide +kernel), here_instantiated]

theorem later_reduct (fact result : Pattern) (rest : List Pattern) :
    ReferenceStep.ruleReduct? later (extended fact rest result) = some result := by
  rw [ReferenceStep.ruleReduct?_of_readsByCapture (by decide +kernel), later_instantiated]

theorem here_step (environment : Engine.RelationEnv) (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.Step environment language (call (fact :: rest)) fact := by
  apply (ReferenceStep.step_rule_iff environment language _ _).mpr
  refine ⟨0,here,here_at,initial fact rest,?_,initial fact rest,?_,here_reduct _ _⟩
  · rw [match_here]; exact List.mem_singleton_self _
  · rw [here_premises]; exact ⟨[],.nil _⟩

theorem later_step (environment : Engine.RelationEnv) (fact result : Pattern) (rest : List Pattern)
    (child : ReferenceStep.Step environment language (call rest) result) :
    ReferenceStep.Step environment language (call (fact :: rest)) result := by
  apply (ReferenceStep.step_rule_iff environment language _ _).mpr
  refine ⟨1,later,later_at,initial fact rest,?_,extended fact rest result,?_,later_reduct _ _ _⟩
  · rw [match_later]; exact List.mem_singleton_self _
  · rw [later_premises,ReferenceStep.premises_cons_iff]
    refine ⟨extended fact rest result,?_,⟨[],.nil _⟩⟩
    rw [premise,ReferenceStep.congruence_iff]
    refine ⟨call rest,result,[("result",result)],child_instantiated fact rest,child,by simp [matchPattern],?_⟩
    simp [initial,extended,mergeBindings]

theorem member_step (environment : Engine.RelationEnv) {facts : List Pattern} {result : Pattern}
    (member : result ∈ facts) : ReferenceStep.Step environment language (call facts) result := by
  induction facts with
  | nil => cases member
  | cons fact rest ih =>
    rcases List.mem_cons.mp member with rfl | present
    · exact here_step environment result rest
    · exact later_step environment fact result rest (ih present)

theorem step_member (environment : Engine.RelationEnv) (facts : List Pattern) (result : Pattern)
    (stepped : ReferenceStep.Step environment language (call facts) result) : result ∈ facts := by
  induction facts generalizing result with
  | nil =>
    obtain ⟨index,rule,found,bindings,matched,rest⟩ :=
      (ReferenceStep.step_rule_iff environment language _ _).mp stepped
    have bound := (List.getElem?_eq_some_iff.mp found).1
    change index < 2 at bound
    have cases : index = 0 ∨ index = 1 := by omega
    rcases cases with rfl | rfl
    · rw [here_at] at found
      cases Option.some.inj found
      rw [ReferenceStep.matchRule_eq_matchPattern here_byCapture] at matched
      simp [here_left,call,vector,matchPattern,matchArgs] at matched
    · rw [later_at] at found
      cases Option.some.inj found
      rw [ReferenceStep.matchRule_eq_matchPattern later_byCapture] at matched
      simp [later_left,here_left,call,vector,matchPattern,matchArgs] at matched
  | cons fact rest ih =>
    obtain ⟨index,rule,found,bindings,matched,final,holds,output⟩ :=
      (ReferenceStep.step_rule_iff environment language _ _).mp stepped
    have bound := (List.getElem?_eq_some_iff.mp found).1
    change index < 2 at bound
    have cases : index = 0 ∨ index = 1 := by omega
    rcases cases with rfl | rfl
    · rw [here_at] at found
      cases Option.some.inj found
      have initialEqual : bindings = initial fact rest := by
        simpa only [match_here,List.mem_singleton] using matched
      subst bindings
      rw [here_premises] at holds
      have finalEqual := (ReferenceStep.premises_nil_iff environment language _ _ _).mp holds
      subst final
      rw [here_reduct] at output
      cases output
      exact List.mem_cons_self
    · rw [later_at] at found
      cases Option.some.inj found
      have initialEqual : bindings = initial fact rest := by
        simpa only [match_later,List.mem_singleton] using matched
      subst bindings
      rw [later_premises,ReferenceStep.premises_cons_iff] at holds
      obtain ⟨middle,child,remaining⟩ := holds
      have finalEqual := (ReferenceStep.premises_nil_iff environment language _ _ _).mp remaining
      subst final
      rw [premise,ReferenceStep.congruence_iff] at child
      obtain ⟨instantiated,candidate,extension,moved,childStep,candidateMatched,merged⟩ := child
      rw [child_instantiated, Option.some.injEq] at moved
      subst moved
      have present := ih candidate childStep
      simp only [matchPattern,List.mem_singleton] at candidateMatched
      subst extension
      simp [initial,mergeBindings] at merged
      cases merged
      have reduct : ReferenceStep.ruleReduct? later [("result", candidate), ("rest", vector rest), ("fact", fact)] =
          some candidate := later_reduct fact candidate rest
      rw [reduct] at output
      cases output
      exact List.mem_cons_of_mem _ present

theorem reference_exact (environment : Engine.RelationEnv) (facts : List Pattern) (result : Pattern) :
    ReferenceStep.Step environment language (call facts) result ↔ result ∈ facts :=
  ⟨step_member environment facts result,member_step environment⟩

#guard language.rewrites.length == 2
#guard language.validate.isEmpty

#print axioms member_step
#print axioms reference_exact

end DatalogIR.Lookup
end Mettapedia.GSLT.LanguageDef.ModuleFormat
