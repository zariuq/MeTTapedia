module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode

/-!
# Transport of declarations along a module expression

An export can rename a sort. A replacement can rename a constructor
and move its arguments according to their declaration. Both actions
apply inside a hypothesis as well as a conclusion. They preserve the
tree of assumption scopes, the actual names introduced by fresh calls,
the arity of each judgment and the order of the inference sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern GrammarRule)

/-- An interpretation of sorts and constructor terms. -/
structure Change where
  name : String → String
  sort : TypeExpr → TypeExpr
  term : Pattern → Pattern

namespace Change

def identity : Change := ⟨id,id,id⟩

def thenDo (f g : Change) : Change := ⟨g.name ∘ f.name,g.sort ∘ f.sort,g.term ∘ f.term⟩

def exportSort (a b : String) : Change := ⟨renameName a b,renameType a b,id⟩

def replaceTerm {old new : GrammarRule}
    (plan : SignatureInterpretation.ReplacementPlan old new) : Change :=
  ⟨id, id, InterpretationAgreement.specPattern plan⟩

theorem under_binder {old new : GrammarRule}
    (plan : SignatureInterpretation.ReplacementPlan old new)
    (x : Option String) (p : Pattern) :
    (replaceTerm plan).term (.lambda x p) = .lambda x ((replaceTerm plan).term p) := by
  simp [replaceTerm, InterpretationAgreement.specPattern]

theorem at_constructor {old new : GrammarRule}
    (plan : SignatureInterpretation.ReplacementPlan old new) (ps : List Pattern) :
    (replaceTerm plan).term (.apply old.label ps) =
      .apply new.label (InterpretationAgreement.planArgAction plan (ps.map (replaceTerm plan).term)) := by
  simp [replaceTerm, InterpretationAgreement.specPattern]

variable (f g : Change)

def call (c : Judgments.Call) : Judgments.Call := ⟨c.head,c.args.map f.term⟩

def premise (f : Change) : Judgments.Premise → Judgments.Premise
  | .call c => .call (f.call c)
  | .fresh x a ps => .fresh x (f.sort a) (ps.map (premise f))
  | .assuming h ps => .assuming (f.call h) (ps.map (premise f))
  | .proving k a b x y => .proving k (f.sort a) (f.sort b) (f.term x) (f.term y)

def inference (i : Judgments.Inference) : Judgments.Inference :=
  ⟨i.name,i.context.map (Prod.map id f.sort),i.premises.map f.premise,f.call i.conclusion⟩

def statements (b : Judgments.Blocks) : Judgments.Blocks :=
  ⟨b.declarations.map (Judgments.Declaration.mapTypes f.sort),
    b.formation.map (Prod.map f.name id),b.inferences.map f.inference⟩

theorem call_comp (c : Judgments.Call) :
    (f.thenDo g).call c = g.call (f.call c) := by
  simp [thenDo,call]

theorem premise_id (p : Judgments.Premise) : identity.premise p = p := by
  induction p using premise.induct with
  | case1 => simp [premise,call,identity]
  | case2 _ _ body ih | case3 _ body ih =>
    have same := List.map_congr_left ih
    simp only [premise,same]
    simp [call,identity]
  | case4 => simp [premise,identity]

theorem premise_comp (p : Judgments.Premise) :
    (f.thenDo g).premise p = g.premise (f.premise p) := by
  induction p using premise.induct with
  | case1 => simp [premise,call_comp]
  | case2 _ _ body ih | case3 _ body ih =>
    have same : body.map (f.thenDo g).premise = body.map (g.premise ∘ f.premise) :=
      List.map_congr_left ih
    have ty (a : TypeExpr) : (f.thenDo g).sort a = g.sort (f.sort a) := rfl
    simp only [premise,same,call_comp,List.map_map,ty]
  | case4 => simp [premise,thenDo]

theorem identity_action (s : Judgments.Blocks) : identity.statements s = s := by
  obtain ⟨js,fs,is⟩ := s
  have decl : Judgments.Declaration.mapTypes identity.sort = id := by
    funext d
    simp [Judgments.Declaration.mapTypes,identity]
  have lift : identity.inference = id := by
    funext i
    have same : identity.premise = id := funext premise_id
    simp only [inference,same,List.map_id]
    simp [call,identity]
  simp only [statements,lift,decl,List.map_id]
  simp [identity]

theorem composition (s : Judgments.Blocks) :
    (f.thenDo g).statements s = g.statements (f.statements s) := by
  have decl : Judgments.Declaration.mapTypes (f.thenDo g).sort =
      Judgments.Declaration.mapTypes g.sort ∘ Judgments.Declaration.mapTypes f.sort := by
    funext d
    simp [Judgments.Declaration.mapTypes,thenDo]
  have lift : (f.thenDo g).inference = g.inference ∘ f.inference := by
    funext i
    have acts : (f.thenDo g).premise = g.premise ∘ f.premise := funext (premise_comp f g)
    simp only [Function.comp_apply,inference,call_comp,acts,List.map_map]
    rfl
  simp only [statements,lift,decl,List.map_map]
  rfl

inductive Scope where
  | call (judgment : String) (arity : Nat)
  | fresh (name : String) (body : List Scope)
  | assuming (judgment : String) (arity : Nat) (body : List Scope)
  | proving (claim : Judgments.Claim)
  deriving Repr

def scope : Judgments.Premise → Scope
  | .call c => .call c.head c.args.length
  | .fresh x _ ps => .fresh x (ps.map scope)
  | .assuming h ps => .assuming h.head h.args.length (ps.map scope)
  | .proving claim .. => .proving claim

theorem scope_preserved (p : Judgments.Premise) :
    scope (f.premise p) = scope p := by
  induction p using premise.induct with
  | case1 => simp [scope,premise,call]
  | case2 _ _ body ih | case3 _ body ih =>
    have same : body.map (scope ∘ f.premise) = body.map scope := List.map_congr_left ih
    simp only [scope,premise,List.map_map,same,call,List.length_map]
  | case4 => simp [premise,scope]

theorem positions (i : Judgments.Inference) :
    (f.inference i).context.map Prod.fst = i.context.map Prod.fst ∧
    (f.inference i).premises.map scope = i.premises.map scope ∧
    (f.inference i).conclusion.head = i.conclusion.head ∧
    (f.inference i).conclusion.args.length = i.conclusion.args.length := by
  have fixed : scope ∘ f.premise = scope := funext (scope_preserved f)
  simp [inference,call,List.map_map,fixed,Function.comp_def,Prod.map]

theorem order (b : Judgments.Blocks) :
    (f.statements b).inferences.map Judgments.Inference.name = b.inferences.map Judgments.Inference.name ∧
      (f.statements b).declarations.map Judgments.Declaration.name =
        b.declarations.map Judgments.Declaration.name := by
  simp [statements,inference,Judgments.Declaration.mapTypes,List.map_map,Function.comp_def]

end Change

end Mettapedia.GSLT.LanguageDef.ModuleSource
