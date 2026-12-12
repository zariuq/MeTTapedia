module

public import Mettapedia.OSLF.Syntax.ContextualValueComparison
public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestInstantiationLaws

/-! # Capture and re-use of a residual by the existing authored rule matcher
The executable capture records one contextual collection. At use its
members are instantiated separately but at the *same* occurrence assignment.
The untouched caller ambient segment is carried under both local prefixes.
The declaration may reorder variables or supply compound actual arguments.
Nothing in this comparison represents an unresolved rest as an empty list. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AuthoredRestTransport
open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open RuleBinding ScopedRuleMatching
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.PatternPresentation

abbrev Member (n : Nat) := Term patSig (ctxOf n) PatSrt.pat

def fields {Γ : Ctx patSig} :
    (vs : List (Term patSig Γ PatSrt.pat)) → Args patSig (List.replicate vs.length ([],PatSrt.pat)) Γ
  | [] => .nil
  | t::ts => .cons t (fields ts)

def wrap (k : CollType) (vs : List (Term patSig Γ PatSrt.pat)) : Term patSig Γ PatSrt.pat :=
  .op (.collOp k vs.length none) (fields vs)

private theorem field_read (vs : List (Term patSig Γ PatSrt.pat)) : eraseArgs (fields vs) = vs.map erase := by
  induction vs with | nil => rfl | cons t ts ih => exact congrArg (erase t :: ·) ih

theorem wrapped (k : CollType) (vs : List (Term patSig Γ PatSrt.pat)) :
    erase (wrap k vs) = .collection k (vs.map erase) none :=
  congrArg (fun ts => Pattern.collection k ts none) (field_read vs)

def image (deps : List TypeExpr) (ambient depth : Nat) (args : Fin deps.length → Member (depth+ambient))
    (vs : List (Member (deps.length+ambient))) :=
  vs.map (fun v => erase (bind (occurrenceSub deps.length ambient depth args) v))

theorem as_substitution (deps : List TypeExpr) (ambient depth : Nat) (args : Fin deps.length → Member (depth+ambient))
    (vs : List (Member (deps.length+ambient))) (k : CollType) :
    ContextSubstitution.substitute (occurrenceAssignment deps.length depth (rawArguments args))
      (erase (wrap k vs)) = .collection k (image deps ambient depth args vs) none := by
  rw [wrapped,ContextSubstitution.substitute]
  simp only [ContextSubstitution.substituteList_eq_map,List.map_map,image]
  congr 1; apply List.map_congr_left; intro v _
  exact (erase_bind_occurrence ..).symm

theorem instantiate_members (deps : List TypeExpr) (ambient depth : Nat) (args : Fin deps.length → Member (depth+ambient))
    (vs : List (Member (deps.length+ambient))) (k : CollType) :
    instantiateValue? (erasedValue deps ambient (wrap k vs)) ambient depth (rawArguments args) =
      some (.collection k (image deps ambient depth args vs) none) := by
  rw [instantiateValue?_erase_bind,erase_bind_occurrence,as_substitution]

theorem recover_members (deps : List TypeExpr) (ambient depth : Nat) (args : Fin deps.length → Member (depth+ambient))
    (vs : List (Member (deps.length+ambient))) (k : CollType) {indices : List Nat}
    (spine : variableSpine? depth (rawArguments args) = some indices) (arity : indices.length = deps.length) :
    recoverValue? deps ambient depth (rawArguments args) (.collection k (image deps ambient depth args vs) none) =
      some (erasedValue deps ambient (wrap k vs)) := by
  rw [← as_substitution]
  apply recoverValue?_substitute spine arity
  simpa [ctxOf] using erase_isWellScopedAt (wrap k vs)

theorem captured_by_rule (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (path : List Nat)
    (name : String) (deps : List TypeExpr) (ambient depth : Nat) (args : Fin deps.length → Member (depth+ambient))
    (vs : List (Member (deps.length+ambient))) (k : CollType) {indices : List Nat}
    (decl : dependencies? spec name = some deps) (at_ : arguments? rule spec name site path = some (rawArguments args))
    (spine : variableSpine? depth (rawArguments args) = some indices) (arity : indices.length = deps.length) :
    captureRest? rule spec ambient depth site path [] name k (image deps ambient depth args vs) =
      some [(name,erasedValue deps ambient (wrap k vs))] := by
  simp [captureRest?,capture?,decl,at_,recover_members deps ambient depth args vs k spine arity,assign,lookup]

/-- Once a capture has succeeded, another occurrence obtains exactly this
memberwise substitution at its own depth, not the capture site's spelling. -/
theorem reuse_in_other_context (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite)
    (path : List Nat) (name : String) (deps : List TypeExpr) (ambient fromDepth toDepth : Nat)
    (cs : Fin deps.length → Member (fromDepth+ambient)) (us : Fin deps.length → Member (toDepth+ambient))
    (vs : List (Member (deps.length+ambient))) (k : CollType) {indices : List Nat}
    (decl : dependencies? spec name = some deps) (at_ : arguments? rule spec name site path = some (rawArguments cs))
    (spine : variableSpine? fromDepth (rawArguments cs) = some indices) (arity : indices.length = deps.length) :
    (do let env ← captureRest? rule spec ambient fromDepth site path [] name k (image deps ambient fromDepth cs vs)
        let v ← lookup env name
        instantiateValue? v ambient toDepth (rawArguments us)) =
      some (.collection k (image deps ambient toDepth us vs) none) := by
  rw [captured_by_rule rule spec site path name deps ambient fromDepth cs vs k decl at_ spine arity]
  simpa [lookup] using instantiate_members deps ambient toDepth us vs k

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AuthoredRestTransport
