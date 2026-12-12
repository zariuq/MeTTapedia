module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.GSLT.LanguageDef.SortedStepInclusion
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInclusion

/-! # Static evidence at theory application

An application may use nominal provenance or, when explicitly selected,
an identity inclusion of closed formation signatures or positive programs. The inclusion is
checked without adding a purported instance to the provenance of the
actual argument. The hypotheses here describe which source metadata can
be used as a formation-only interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication

open Mettapedia.OSLF.MeTTaIL.Syntax

structure Metadata (formal : String) (required supplied : Value) : Prop where
  noEquations : (flattenRaw formal required).equations = []
  noOperations : required.operations = []
  noLexical : required.lexical = []
  exports : required.exports ⊆ supplied.exports
  noEvaluator : ∀ r ∈ (flattenRaw formal required).terms, r.evalPolicy? = none
  closedSignature : ({ flattenRaw formal required with «rewrites» := [], «equations» := [] } : LanguageDef).validate = []

theorem metadata_iff (formal : String) (required supplied : Value) :
    interfaceMetadata formal required supplied = true ↔ Metadata formal required supplied := by
  simp only [interfaceMetadata,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,List.contains_iff_mem,
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨⟨⟨⟨equations,ops⟩,lex⟩,exports⟩,eval⟩,valid⟩
    exact ⟨equations,ops,lex,fun {_} h => exports _ h,eval,valid⟩
  · rintro ⟨equations,ops,lex,exports,eval,valid⟩
    exact ⟨⟨⟨⟨⟨equations,ops⟩,lex⟩,fun _ h => exports h⟩,eval⟩,valid⟩

structure Realizes (formal : String) (required supplied : Value) : Prop where
  noRewrites : (flattenRaw formal required).rewrites = []
  metadata : Metadata formal required supplied
  signature : StaticInterface.Inclusion (represent formal required) (represent formal supplied)

theorem realizes_iff (formal : String) (required supplied : Value) :
    staticRealizes formal required supplied = true ↔ Realizes formal required supplied := by
  simp only [staticRealizes,Bool.and_eq_true,List.isEmpty_iff,metadata_iff,StaticInterface.check_iff]
  exact ⟨fun ⟨⟨r,m⟩,s⟩ => ⟨r,m,s⟩, fun ⟨r,m,s⟩ => ⟨⟨r,m⟩,s⟩⟩

/-- Positive inclusion transports the required reductions. Extra rules in
the supplied theory may introduce other reductions. -/
def PreservesRules (formal : String) (required supplied : Value) : Prop :=
  Metadata formal required supplied ∧ ∃ a b : LogicExtension.layer.Total,
    elaborateValue formal required = .ok a ∧ elaborateValue (supplied.instanceOf.head?.getD "") supplied = .ok b ∧
    a.2.1.relationDeclarations ⊆ b.2.1.relationDeclarations ∧ a.1.isEquationFree = true ∧ DeclarationInclusion a.1 b.1

theorem positive_iff (formal : String) (required supplied : Value) :
    positiveRealizes formal required supplied = .ok true ↔ PreservesRules formal required supplied := by
  unfold PreservesRules
  rw [← metadata_iff]
  cases metadataOk : interfaceMetadata formal required supplied with
  | false => simp [positiveRealizes,metadataOk,pure,Except.pure]
  | true =>
    cases req : elaborateValue formal required with
    | error e => simp [positiveRealizes,metadataOk,req,bind,Except.bind]
    | ok a =>
      cases sup : elaborateValue (supplied.instanceOf.head?.getD "") supplied with
      | error e => simp [positiveRealizes,metadataOk,req,sup,bind,Except.bind]
      | ok b =>
        simp [positiveRealizes,metadataOk,req,sup,bind,Except.bind,pure,Except.pure,
          List.all_eq_true,PositiveInterface.check_iff, List.subset_def]

def Satisfies (policy : ApplicationPolicy) (formal : String) (required supplied : Value) : Prop :=
  match policy with
  | .nominal => False
  | .staticInclusion => Realizes formal required supplied
  | .positiveInclusion => PreservesRules formal required supplied

theorem policy_iff (policy : ApplicationPolicy) (formal : String) (required supplied : Value) :
    policy.realizes formal required supplied = .ok true ↔ Satisfies policy formal required supplied := by
  cases policy with
  | nominal => simp [ApplicationPolicy.realizes,Satisfies]
  | staticInclusion => simp [ApplicationPolicy.realizes,Satisfies,realizes_iff]
  | positiveInclusion => exact positive_iff ..

/-- A nonnominal success evaluates the nullary formal and certifies its
value under the selected interface policy. -/
theorem admit_iff (policy : ApplicationPolicy) (owner param : String) (expected : Closure) (arg : Value) :
    admitArgument policy owner param expected arg = .ok () ↔
      expected.name ∈ arg.instanceOf ∨
      expected.params = [] ∧ ∃ required, (expected.run []).run' 0 = .ok required ∧
        Satisfies policy expected.name required arg := by
  by_cases nominal : expected.name ∈ arg.instanceOf
  · simp [admitArgument,nominal,pure,Except.pure]
  · by_cases ordinary : policy = .nominal
    · subst policy
      simp [admitArgument,nominal,Satisfies,throw,throwThe,MonadExceptOf.throw]
    · have diff : (policy != .nominal) = true := by simpa using ordinary
      cases ps : expected.params with
      | cons p tail => simp [admitArgument,nominal,ps,throw,throwThe,MonadExceptOf.throw]
      | nil =>
        cases actual : expected.run [] 0 with
        | error e => simp [admitArgument,nominal,ps,diff,StateT.run',actual,bind,Except.bind]
        | ok pair =>
          obtain ⟨required,next⟩ := pair
          simp only [nominal,false_or,true_and,StateT.run',actual]
          simp only [Functor.map,Except.map,Except.ok.injEq,exists_eq_left']
          rw [← policy_iff]
          cases fit : policy.realizes expected.name required arg with
          | error e => simp [admitArgument,nominal,ps,diff,StateT.run',actual,bind,Except.bind,fit]
          | ok pass => cases pass <;>
              simp [admitArgument,nominal,ps,diff,StateT.run',actual,bind,Except.bind,fit,
                pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

/-- A nonnominal positive application preserves each reference rewrite
and each sorted rewrite of the evaluated formal at its original sort,
scope and fuel. The same relation environment is used in the two
languages. -/
theorem positive_argument_steps {owner param : String} {expected : Closure} {arg : Value}
    (unrelated : expected.name ∉ arg.instanceOf)
    (accepted : admitArgument .positiveInclusion owner param expected arg = .ok ()) :
    ∃ required a b, (expected.run []).run' 0 = .ok required ∧
      elaborateValue expected.name required = .ok a ∧ elaborateValue (arg.instanceOf.head?.getD "") arg = .ok b ∧
      (∀ {env s t}, Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step env a.1 s t →
        Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step env b.1 s t) ∧
      (∀ {env free fuel scope ty s t}, SortedRewriting.SortedStepAt
          (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises env) a.1 free fuel scope ty s t →
        SortedRewriting.SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises env)
          b.1 free fuel scope ty s t) := by
  obtain ⟨_,required,computed,proof⟩ := ((admit_iff ..).mp accepted).resolve_left unrelated
  obtain ⟨_,a,b,ha,hb,_,_,inc⟩ := proof
  exact ⟨required,a,b,computed,ha,hb,
    fun step => Mettapedia.OSLF.MeTTaIL.ReferenceStep.step_of_rewrite_inclusion inc.rewrites step,
    fun step => SortedRewriting.sortedAt_of_inclusion inc.terms inc.rewrites step⟩

/-- Inspecting a formal signature cannot consume an instance identifier
from the actual program, even when evaluating the formal creates its own
local identifiers. -/
theorem check_keeps_supply {policy : ApplicationPolicy} {owner param : String} {expected : Closure} {arg : Value}
    (ok : admitArgument policy owner param expected arg = .ok ()) (next : Nat) :
    (liftExcept (admitArgument policy owner param expected arg)).run next = .ok ((),next) := by
  rw [ok]
  rfl

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication
