module

public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-! # Presenting implicit capture to the typed scoped reader

An omitted binding specification uses the reference step's default capture
convention. When the source scope supplies a complete annotation with the
same left matches and right reconstruction, it may be materialized before
typed compilation. Attached specifications retain their original meaning.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationImplicitCapture
open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Uniform.WellFormedCheck (ruleScope ruleSorts)

def written (l : LanguageDef) (r : RewriteRule) (ty : TypeExpr) : RewriteRule :=
  {r with bindings := some (CaptureBindingSpec.captureBindingSpec r (ruleScope l r ty))}

def select (l : LanguageDef) (r : RewriteRule) : RewriteRule :=
  match r.bindings with
  | some _ => r
  | none =>
    match (ruleSorts l r).head? with
    | none => r
    | some ty =>
      let q := written l r ty
      if leftByCapture r && leftByCapture q && readsByCapture q then q else r

def language (l : LanguageDef) : LanguageDef := {l with «rewrites» := l.rewrites.map (select l)}

private theorem row_cases (l : LanguageDef) (r : RewriteRule) :
    select l r = r ∨ ∃ ty, r.bindings = none ∧ select l r = written l r ty ∧
      leftByCapture r = true ∧ leftByCapture (written l r ty) = true ∧ readsByCapture (written l r ty) = true := by
  cases b : r.bindings with
  | some spec => exact Or.inl (by simp [select,b])
  | none =>
    cases t : (ruleSorts l r).head? with
    | none => exact Or.inl (by simp [select,b,t])
    | some ty =>
      simp only [select,b,t]
      split
      · rename_i checks
        obtain ⟨⟨a,c⟩,d⟩ := (Bool.and_eq_true_iff.mp checks).imp_left Bool.and_eq_true_iff.mp
        exact Or.inr ⟨ty,trivial,rfl,a,c,d⟩
      · exact Or.inl rfl

theorem row_exact (l : LanguageDef) (r : RewriteRule) :
    (select l r).name = r.name ∧ (select l r).premises = r.premises ∧ (select l r).left = r.left ∧
    (select l r).right = r.right ∧ (∀ s,matchRule (select l r) s = matchRule r s) ∧
    (∀ b,ruleReduct? (select l r) b = ruleReduct? r b) := by
  rcases row_cases l r with eq | ⟨ty,none_,eq,old,new_,rebuild⟩
  · rw [eq]; exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · rw [eq]
    exact ⟨rfl,rfl,rfl,rfl,fun s => (matchRule_eq_matchPattern new_ s).trans (matchRule_eq_matchPattern old s).symm,
      fun b => (ruleReduct?_of_readsByCapture rebuild b).trans
        (ruleReduct?_of_undeclared none_ (keepsCaptures_of_readsByCapture (rule := written l r ty) rebuild) b).symm⟩

section Witnesses

variable (l : LanguageDef) (env : Engine.RelationEnv)

mutual

/-- Inferred capture declarations leave witness checking unchanged,
including the recursive proof at each premise. -/
theorem checkStep_eq (subject : Pattern) : ∀ proof : Witness,
    checkStep env (language l) subject proof = checkStep env l subject proof
  | .rule index initial children => by
    have lookup : (language l).rewrites[index]? = l.rewrites[index]?.map (select l) := by
      simp [language]
    cases found : l.rewrites[index]? with
    | none => simp [checkStep, lookup, found]
    | some rule =>
      obtain ⟨_, prems, left, _, matched, reduct⟩ := row_exact l rule
      have sites : captureSites (select l rule) = captureSites rule := by
        simp only [captureSites, left, prems]
      have reduced : ruleReduct? (select l rule) = ruleReduct? rule := funext reduct
      simp only [checkStep, lookup, found, Option.map_some, matched, sites, prems, reduced,
        checkPremises_eq (captureSites rule) initial rule.premises children]
  | .base _ => rfl
  | .premiseStep .. => rfl
  | .forAll _ => rfl
termination_by proof => sizeOf proof

theorem checkPremises_eq (sites : Pattern) (initial : Match.Bindings) :
    ∀ (premises : List Premise) (proofs : List Witness),
      checkPremises env (language l) sites initial premises proofs =
        checkPremises env l sites initial premises proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | premise :: rest, proof :: later => by
    simp only [checkPremises, checkPremise_eq sites initial premise proof]
    split
    · rfl
    · exact checkPremises_eq sites _ rest later
termination_by _ proofs => sizeOf proofs

theorem checkPremise_eq (sites : Pattern) (initial : Match.Bindings) (premise : Premise) :
    ∀ proof : Witness, checkPremise env (language l) sites initial premise proof =
      checkPremise env l sites initial premise proof
  | .base _ => by
    cases premise <;> simp [checkPremise, isBase, Engine.premiseStepWithEnv, Engine.relationQueryStep,
      Engine.builtinRelationTuples]
  | .premiseStep child _ _ _ => by
    simp only [checkPremise, checkStep_eq _ child]
  | .rule .. => by cases premise <;> rfl
  | .forAll children => by
    cases premise <;> simp only [checkPremise, checkForAll_eq _ initial _ _ _ children]
termination_by proof => sizeOf proof

theorem checkForAll_eq (sites : Pattern) (initial : Match.Bindings) (parameter : String) (body : Premise) :
    ∀ (elements : List Pattern) (proofs : List Witness),
      checkForAll env (language l) sites initial parameter body elements proofs =
        checkForAll env l sites initial parameter body elements proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: rest, proof :: later => by
    simp only [checkForAll, checkPremise_eq sites _ body proof, checkForAll_eq sites initial parameter body rest later]
termination_by _ proofs => sizeOf proofs

end

theorem witness_exact (s t : Pattern) (w : Witness) :
    StepValid env (language l) s w t ↔ StepValid env l s w t := by
  exact (checkStep_eq_some_iff env (language l) w).symm.trans
    ((congrArg (· = some t) (checkStep_eq l env s w)).to_iff.trans
      (checkStep_eq_some_iff env l w))

end Witnesses

/-- On premise-free modules every actual reference witness is retained,
including its ordinal and bindings. The observer may use any relation environment. -/
theorem witness_iff (l : LanguageDef) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (env : Engine.RelationEnv)
    (s t : Pattern) (w : Witness) :
    StepValid env (language l) s w t ↔ StepValid env l s w t := by
  constructor
  · intro step
    cases step with
    | rule found matched prem red =>
      change (l.rewrites.map (select l))[_]? = some _ at found
      rw [List.getElem?_map] at found
      obtain ⟨r,old,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨_,ps,_,_,m,v⟩ := row_exact l r
      have empty := quiet r (List.mem_iff_getElem?.mpr ⟨_,old⟩)
      rw [ps,empty] at prem
      cases prem
      exact .rule old (m _ ▸ matched) (empty ▸ .nil _) (v _ ▸ red)
  · intro step
    cases step with
    | rule found matched prem red =>
      rename_i idx r _ _ _
      obtain ⟨_,ps,_,_,m,v⟩ := row_exact l r
      have empty := quiet r (List.mem_iff_getElem?.mpr ⟨_,found⟩)
      rw [empty] at prem
      cases prem
      have placed : (language l).rewrites[idx]? = some (select l r) := by simp [language,found]
      exact .rule placed ((m _).symm ▸ matched) ((ps.trans empty) ▸ .nil _) ((v _).symm ▸ red)

#print axioms witness_iff
#print axioms witness_exact
end Mettapedia.GSLT.Compilation.EvaluationImplicitCapture
