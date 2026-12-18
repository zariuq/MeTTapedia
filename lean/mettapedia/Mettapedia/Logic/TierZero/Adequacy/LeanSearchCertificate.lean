module

public import Mettapedia.Logic.TierZero.Adequacy.LeanSourceAgreement

/-!
# Replaying ordered Transform answers on Tier-0

Translate the proof tree that search actually found, recovering explicit
contexts at the binder premises. The resulting program is a proposal.
Independent replay checks it against the original goal and environment.
Failure to translate a particular proof does not reject the judgment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanSearchCertificate

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Logic.TierZero.LogicalFramework (Frame)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec
open Lean4Lean LeanHypothetical LeanExt LeanExt.Owner
open Certificate.Proposal
open LeanLogicSearch (callSignature sourceRules Goal)
open LeanSourceAgreement (coreClaim)
open _root_.Lean (DefinitionSafety)

variable {v : VEnv} {U : ℕ}

abbrev Tree (v : VEnv) (U : ℕ) := JudgmentCalls.Tree (callSignature v U sourceRules)

/-- Both sides of a binder extend the context by the left domain.
The beta body is the first premise. The lambda and Pi bodies are second. -/
def childContext (Γ : List LocalDecl) (p : Goal) (rule : String) (i : ℕ) : List LocalDecl :=
  match rule, i, (p.concl.2 : List LVal) with
  | "Lam", 1, .expr (.lam a _) :: _
  | "Pi", 1, .expr (.forallE a _) :: _
  | "Beta", 0, .expr (.app (.lam a _) _) :: _ => .cdecl (ofV a) :: Γ
  | _, _, _ => Γ

def core (Γ : List LocalDecl) (rule : String) (ks : List Kid) : Build Kid := do
  match rule with
  | "SortEq" => applyRule (.core "lean:sort") ((← cite (context Γ)) :: ks)
  | "ProofIrrel" => applyRule (.core "lean:proof-irrel") ks
  | "Var" | "Symm" | "Trans" | "App" | "Lam" | "Pi" | "Conv" | "Beta" | "Eta" =>
    applyRule (.core ("lean:" ++ rule.toLower)) ks
  | _ => failure

variable (eqs : Equation → Prop) [DecidablePred eqs] (s : DefinitionSafety)

/-- An equation may have been stored explicitly or introduced by unfolding.
An unfolding proposal still has to match its declaration on replay. -/
def equationRule (df : VDefEq) : Option RuleNameX := do
  let d : Equation := ⟨df.uvars,ofV df.lhs,ofV df.rhs,ofV df.type,false⟩
  if eqs d then return .extra d
  let u := {d with isUnsafe := true}
  if s = .unsafe ∧ eqs u then return .extra u
  let .const c _ := df.lhs | failure
  return .delta c

def environment (Γ : List LocalDecl) (o : EnvOp) (x : o.Data) (ks : List Kid) : Build Kid := do
  match o, x with
  | .level, (l,m) => applyRule (.level l m) ks
  | .const c _, _ => applyRule (.const c) ((← cite (context Γ)) :: ks)
  | .defeq _, (df,_) =>
    let some r := equationRule eqs s df | failure
    applyRule r ((← cite (context Γ)) :: ks)

/-- Search depth bounds tree depth. Child indices select where a fresh
assumption is in scope. Explicit lookup chains are built at the leaves. -/
def visit : Nat → List LocalDecl → Tree v U → Build Kid
  | 0, _, _ => failure
  | n+1, Γ, .node p r children => do
    match r with
    | .inl _ =>
      let [.expr (.bvar i),_] := (p.concl.2 : List LVal) | failure
      Certificate.Proposal.lookup Γ i
    | .inr ⟨.inl i,_⟩ =>
      let rule := (sourceRules.get i).name
      let ks ← children.zipIdx.mapM fun (t,k) =>
        visit n (childContext Γ p rule k) t
      core Γ rule ks
    | .inr ⟨.inr o,u⟩ =>
      environment eqs s Γ o u.val (← children.mapM (visit n Γ))

def translate (n : Nat) (Γ : List VExpr) (t : Tree v U) : Option Certificate := do
  let (k,b) ← (visit eqs s n (ctxOfV Γ) t).run {}
  return ⟨b.cited.toList,b.nodes.toList,k⟩

variable (pg : ProjGuardPolicy) (E : Spec.Env) (fr : Frame)
  [DecidablePred v.defeqs] (closed : LeanCore.EnvClosed v)
  (hints : LeanLogicSearch.Hints) (Γ : List VExpr) (a b T : VExpr)

def candidates (U : Nat) (n : Nat) : List Certificate :=
  (LeanLogicSearch.trees closed U hints n ⟨Γ.length,hyps Γ,eqJ a b T⟩).filterMap
    (translate eqs s n Γ)

/-- A finite search, followed by direct translation and verification.
Even unrelated environments cannot cause an unchecked result to escape. -/
def tryReplay (U : Nat) (n : Nat) :
    Option {c // Certificate.replay false pg E eqs fr (coreClaim s U Γ a b T) c = true} :=
  let check := Certificate.replay false pg E eqs fr (coreClaim s U Γ a b T)
  match h : (candidates eqs s closed hints Γ a b T U n).find? check with
  | none => none
  | some c => some ⟨c,List.find?_some h⟩

/-- A proof-producing interface for a successful logical search. Try the
specific trees first. If their translations fail, use completeness of
replay on the shared fragment to justify the general certificate producer. -/
def certifyHit (U : Nat) (n : Nat) (ec : Spec.EnvClosed E eqs) (er : IsErasure E eqs s v)
    (hit : (LeanLogicSearch.compare closed U hints Γ a b T).run n = true) :
    {c // Certificate.replay false pg E eqs fr (coreClaim s U Γ a b T) c = true} :=
  match tryReplay eqs s pg E fr closed hints Γ a b T U n with
  | some c => c
  | none =>
    have ok := (LeanLogicSearch.compare closed U hints Γ a b T).sound n hit
    have logical := (LeanLogicSource.transform_iff v U closed Γ a b T).mpr ok
    have replay := (LeanSourceAgreement.certificate_iff_logic (pg := pg) ec er fr).mpr logical
    Certificate.produce (Certificate.accepted_iff_replay.mpr replay)

#print axioms certifyHit
#print axioms tryReplay
end Mettapedia.Logic.TierZero.Adequacy.LeanSearchCertificate
