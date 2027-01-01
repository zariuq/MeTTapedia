module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews
public import Mettapedia.OSLF.MeTTaIL.NewReplies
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

def language? : Option LanguageDef.Source := DatalogLookupAuthoring.DatalogIRLookup.language.toOption
def language : LanguageDef.Source := module_language_view% language?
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

open ReferenceStep

theorem read_here (x : Pattern) :
    Inputs.schematic.matchLeft here x = matchPattern here.left x :=
  (MatchedOccurrences.identical (.inr here_byCapture) (.inr (by decide +kernel)) _).trans
    (ReferenceStep.matchRule_eq_matchPattern here_byCapture x)

theorem read_later (x : Pattern) :
    Inputs.schematic.matchLeft later x = matchPattern here.left x :=
  (MatchedOccurrences.identical (.inr later_byCapture) (.inr (by decide +kernel)) _).trans
    ((ReferenceStep.matchRule_eq_matchPattern later_byCapture x).trans
      (congrArg (matchPattern · x) later_left))

theorem match_here (fact : Pattern) (rest : List Pattern) :
    Inputs.schematic.matchLeft here (call (fact :: rest)) = [initial fact rest] := by
  rw [read_here,here_left]
  simp [call,vector,initial,matchPattern,matchArgs,mergeBindings]

theorem match_later (fact : Pattern) (rest : List Pattern) :
    Inputs.schematic.matchLeft later (call (fact :: rest)) = [initial fact rest] := by
  rw [read_later,← read_here,match_here]

def frame := Inputs.schematic.start later

theorem rest_captured : captureDepth "rest" 0 frame.sites = some 0 := by decide +kernel

theorem premise_depth : Inputs.schematic.level frame premise = 0 := by kernel_reflexivity

theorem child_instantiated (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.applyBindingsMoved? frame.sites (initial fact rest)
      (Inputs.schematic.level frame premise) childSource = some (call rest) := by
  rw [premise_depth, childSource, ReferenceStep.applyBindingsMoved?_apply, ReferenceStep.applyBindingsMovedList?_cons,
    ReferenceStep.applyBindingsMovedList?_nil]
  simp [ReferenceStep.applyBindingsMoved?, initial, rest_captured, ReferenceStep.moveBVars,
    Substitution.liftBVars_zero, call]

/-- The suffix is already bound. The answer introduces the only new
name, at the root of the receiving pattern. -/
theorem later_call (env : Engine.RelationEnv) (fact : Pattern) (rest : List Pattern) (out : Bindings) :
    (∃ w, ReferenceStep.PremiseValid env language frame (initial fact rest) premise w out) ↔
      ∃ result, ReferenceStep.Step env language (call rest) result ∧ out = extended fact rest result := by
  let bs := initial fact rest
  have known : Inputs.missing bs childSource = [] := by rfl
  have free : ReferenceStep.NewReplies.Unbound bs (.fvar "result") := by
    intro x h
    obtain rfl : x = "result" := List.mem_singleton.mp h
    rfl
  obtain ⟨sent,reply,done⟩ := ReferenceStep.NewReplies.call
    (d := Inputs.schematic.level frame premise) frame known
    (by decide +kernel) (by decide +kernel) free out
  have request := sent.trans (child_instantiated fact rest)
  rw [premise,ReferenceStep.congruence_iff]
  constructor
  · rintro ⟨u,v,b,ask,used,found,merged⟩
    obtain rfl := Option.some.inj (ask.symm.trans request)
    have actual := (reply v) ▸ found
    rw [done v b actual] at merged
    rw [matchPattern,List.mem_singleton] at actual
    subst b
    exact ⟨v,used,(Option.some.inj merged).symm⟩
  · rintro ⟨v,used,h⟩
    have found : [("result",v)] ∈ matchPattern (.fvar "result") v := by simp [matchPattern]
    refine ⟨call rest,v,[("result",v)],request,used,(reply v).symm ▸ found,?_⟩
    rw [done _ _ found,h]
    rfl

theorem here_reduct (fact : Pattern) (rest : List Pattern) :
    ReferenceStep.ruleReduct? here (initial fact rest) .schematic = some fact := by
  rw [ReferenceStep.ruleReduct?,show here.bindings = none from by decide +kernel,here_right]
  simp [ReferenceStep.applyBindingsMoved?,initial,ReferenceStep.moveBVars,
    show captureDepth "fact" 0 (Inputs.schematic.sites here) = some 0 from by decide +kernel,
    Substitution.liftBVars_zero]

theorem later_reduct (fact result : Pattern) (rest : List Pattern) :
    ReferenceStep.ruleReduct? later (extended fact rest result) .schematic = some result := by
  rw [ReferenceStep.ruleReduct?,show later.bindings = none from by decide +kernel,later_right]
  simp [ReferenceStep.applyBindingsMoved?,extended,ReferenceStep.moveBVars,
    show captureDepth "result" 0 (Inputs.schematic.sites later) = some 0 from by decide +kernel,
    Substitution.liftBVars_zero]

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
  refine ⟨1,later,later_at,initial fact rest,?_,extended fact rest result,?_,later_reduct fact result rest⟩
  · rw [match_later]; exact List.mem_singleton_self _
  · rw [later_premises,ReferenceStep.premises_cons_iff]
    refine ⟨extended fact rest result,?_,⟨[],.nil _⟩⟩
    exact (later_call ..).mpr ⟨result,child,rfl⟩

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
      rw [read_here] at matched
      simp [here_left,call,vector,matchPattern,matchArgs] at matched
    · rw [later_at] at found
      cases Option.some.inj found
      rw [read_later] at matched
      simp [here_left,call,vector,matchPattern,matchArgs] at matched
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
      obtain ⟨candidate,step,rfl⟩ := (later_call ..).mp child
      rw [later_reduct] at output
      cases output
      exact List.mem_cons_of_mem _ (ih _ step)

theorem reference_exact (environment : Engine.RelationEnv) (facts : List Pattern) (result : Pattern) :
    ReferenceStep.Step environment language (call facts) result ↔ result ∈ facts :=
  ⟨step_member environment facts result,member_step environment⟩

#guard language.rewrites.length == 2
#guard language.validate.isEmpty

#print axioms member_step
#print axioms reference_exact

end DatalogIR.Lookup
end Mettapedia.GSLT.LanguageDef.ModuleFormat
