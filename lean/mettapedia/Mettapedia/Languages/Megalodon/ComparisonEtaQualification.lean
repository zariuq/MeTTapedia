module

public import Mettapedia.Languages.Megalodon.AuthoredTheory
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.OSLF.MeTTaIL.ClosedCaptures

/-! # Freshness of the two authored eta equations

The comparison expands the neutral side beneath a binder. Contraction of
a proposed body is the partial inverse of that expansion. Lifting moves
ambient indices out of the way, and lowering fails when the captured term
uses the newly introduced variable. Both declarations are also exercised
through the premised, scoped reference matcher of the source module.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.AuthoredConversion.EtaQualification
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep ScopedEquationExecution
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars lowerBVars? lowerBVars?_eq_some_iff)
open Mettapedia.GSLT.Compilation.EvaluationComparison (Theory Key)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment matchRuleAt reduct?)

inductive Family where | term | type
  deriving DecidableEq, Repr

def Family.application : Family → String | .term => "App" | .type => "TypeApp"
def Family.key (axis : Family) (domain : Pattern) : Key := match axis with
  | .term => ⟨"Lam",[.fixed domain,.part (some none)],none⟩
  | .type => ⟨"TypeLam",[.part (some none)],none⟩

def expand (axis : Family) (f : Pattern) := Pattern.apply axis.application [liftBVars 0 1 f,.bvar 0]

def contract? (axis : Family) : Pattern → Option Pattern
  | .apply op [g,.bvar 0] => if op = axis.application then lowerBVars? 0 1 g else none
  | _ => none

theorem contract_iff (axis : Family) (body f : Pattern) : contract? axis body = some f ↔ body = expand axis f := by
  constructor
  · intro hit
    unfold contract? at hit; split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i op
    rw [op,←(lowerBVars?_eq_some_iff.mp hit)]
    rfl
  · rintro rfl
    simp [expand,contract?,Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?_liftBVars]

/-- Every recognized body, including open bodies, is exactly the one the
authored comparison presents when it looks through this binder. -/
theorem inverse_of_view {S : Theory} (qualified : Reads S) (axis : Family) (domain body f : Pattern) :
    contract? axis body = some f ↔ S.view (axis.key domain) f = some [body] := by
  rw [contract_iff]
  cases axis with
  | term => simp [Family.key,expand,Family.application,view_lam qualified,eq_comm]
  | type => simp [Family.key,expand,Family.application,view_typeLam qualified,eq_comm]

def prop_ := Pattern.apply "Prop" []
def wrapped (axis : Family) (i : Nat) : Pattern :=
  let b := Pattern.lambda none (.apply axis.application [.bvar i,.bvar 0])
  match axis with | .term => .apply "Lam" [prop_,b] | .type => .apply "TypeLam" [b]

def declaration (axis : Family) : Equation := match axis with
  | .term => Authored.extension.equations[0]'(by decide)
  | .type => Authored.extension.equations[1]'(by decide)

private def spec (axis : Family) := (declaration axis).bindings.getD ⟨[],[]⟩
private def assignment (axis : Family) : Assignment :=
  [("f",⟨[],1,.bvar 0⟩)] ++ (match axis with | .term => [("domain",⟨[],1,prop_⟩)] | .type => [])

/-- At ambient depth one, the function beneath the lambda is the outer
variable (index 1). The reference equation returns index 0 and checks
the actual declaration's freshness premise. -/
theorem ambient_reference (axis : Family) :
    AuthoredEquation Engine.RelationEnv.empty Authored.extension (wrapped axis 1) (.bvar 0) := by
  let e := declaration axis
  let initial := closedRoot (assignment axis)
  refine .premised (equation := e) (orientation := .forward) (ambient := 1) (witnesses := [.base initial])
    (by cases axis <;> decide +kernel) (by cases axis <;> decide +kernel) (by cases axis <;> decide +kernel) ?_
  refine ⟨spec axis,assignment axis,initial,?_,?_,?_,?_,?_,?_,?_⟩
  · cases axis <;> decide +kernel
  · cases axis <;> decide +kernel
  · cases axis <;> decide +kernel
  · cases axis <;> decide +kernel
  · cases axis <;> exact .cons (.base (by decide +kernel) (by decide +kernel)) (.nil _)
  · cases axis <;> decide +kernel
  · rfl

private theorem withheld (ambient : Nat) : RuleBinding.recoverValue? [] ambient 1 [] (.bvar 0) = none := by
  cases found : RuleBinding.recoverValue? [] ambient 1 [] (.bvar 0) with
  | none => rfl
  | some v =>
    have lifted := (ScopedRuleMatching.recovered_closed_iff.mp found).2.2.symm
    have impossible := lowerBVars?_eq_some_iff.mpr lifted
    contradiction

private def functionPath : Family → List Nat | .term => [1,0,0] | .type => [0,0,0]

private theorem capture_local (axis : Family) (ambient : Nat) (bindings : Assignment) :
    ScopedRuleMatching.capture? (orientedRule (declaration axis) .forward)
      (spec axis) ambient 1 .left (functionPath axis) bindings "f" (.bvar 0) = none := by
  have deps : RuleBinding.dependencies? (spec axis) "f" = some [] := by cases axis <;> decide +kernel
  have args : RuleBinding.arguments? (orientedRule (declaration axis) .forward) (spec axis) "f" .left
      (functionPath axis) = some [] := by cases axis <;> decide +kernel
  simp [ScopedRuleMatching.capture?,deps,args,withheld]

private def leftTemplate : Family → Pattern
  | .term => .apply "Lam" [.fvar "domain",.lambda (some "x") (.apply "App" [.fvar "f",.bvar 0])]
  | .type => .apply "TypeLam" [.lambda (some "a") (.apply "TypeApp" [.fvar "f",.bvar 0])]

private theorem left_template (axis : Family) :
    (orientedRule (declaration axis) .forward).left = leftTemplate axis := by cases axis <;> decide +kernel

open ScopedRuleMatching in
private theorem no_capture (axis : Family) (ambient : Nat) :
    matchRuleAt (orientedRule (declaration axis) .forward) (spec axis) ambient (wrapped axis 0) = [] := by
  cases axis <;>
    simp [matchRuleAt,matchRuleWithAt,left_template,leftTemplate,wrapped,Family.application,matchAtWith,matchArgsAtWith,
      List.flatMap_eq_nil_iff]
  · intro x _; exact capture_local .term ambient x
  · exact capture_local .type ambient []

/-- Changing only the occurrence from the outer index 1 to the local
index 0 defeats every forward premised instance, at every ambient depth. -/
theorem captured_reference (axis : Family) (ambient : Nat) (target : Pattern) (witnesses : List Witness) :
    ¬ DeclaredPremised Engine.RelationEnv.empty Authored.extension (declaration axis) .forward ambient witnesses (wrapped axis 0) target := by
  rintro ⟨s,a,_,decl,_,_,found,_,_,_⟩
  have identified : s = spec axis := by
    cases axis <;> exact Option.some.inj decl.symm
  subst s
  rw [no_capture] at found
  exact List.not_mem_nil found

end Mettapedia.Languages.Megalodon.AuthoredConversion.EtaQualification
