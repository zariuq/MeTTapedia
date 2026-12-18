module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPositions
public import Mettapedia.GSLT.LanguageDef.StructuralCategory

/-!
# Transport of an authored formation rule
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Mettapedia.GSLT.LanguageDef (mapRewriteRule)

variable (s t : LanguageDefSymbolMap)

def declaration (d : Declaration) : Declaration :=
  {d.mapTypes (mapTypeExpr s) with name := s.relation d.name}

def call (c : Call) : Call := ⟨s.relation c.head,c.args.map (mapPattern s)⟩

def premise : Judgments.Premise → Judgments.Premise
  | .call c => .call (call s c)
  | .fresh x A ps => .fresh x (mapTypeExpr s A) (ps.map premise)
  | .assuming h ps => .assuming (call s h) (ps.map premise)
  | .proving c A B x y => .proving c (mapTypeExpr s A) (mapTypeExpr s B)
      (mapPattern s x) (mapPattern s y)

/-- The equation namespace includes the labels of its derived inferences.
Movement labels have their own action. -/
def inference (r : Inference) : Inference :=
  ⟨s.equation r.name,mapTypeContext s r.context,r.premises.map (premise s),call s r.conclusion⟩

def law (j : Nat → Nat) (r : Record) : Record :=
  ⟨j r.position,s.sort r.carrier,declaration s r.declaration,mapTypeContext s r.indices,
    {mapRewriteRule s r.rule with name := s.equation r.rule.name},r.guards.map (premise s)⟩

theorem declaration_id (d : Declaration) : declaration .id d = d := by
  simp [declaration,Judgments.Declaration.mapTypes,show mapTypeExpr .id = id from funext LanguageDef.mapTypeExpr_id]
  rfl

theorem declaration_comp (d : Declaration) :
    declaration (s.comp t) d = declaration t (declaration s d) := by
  simp [declaration,Judgments.Declaration.mapTypes,Function.comp_def]
  rfl

theorem call_id (c : Call) : call .id c = c := by
  simp [call,show mapPattern .id = id from funext LanguageDef.mapPattern_id]
  rfl

theorem call_comp (c : Call) : call (s.comp t) c = call t (call s c) := by
  simp [call,Function.comp_def]
  rfl

theorem premise_id (p : Judgments.Premise) : premise .id p = p := by
  induction p using premise.induct with
  | case1 => simp [premise,call_id]
  | case2 _ _ body ih | case3 _ body ih =>
    have same : body.map (premise .id) = body :=
      (List.map_congr_left (g := id) ih).trans (List.map_id _)
    simp [premise,same,call_id]
  | case4 => simp [premise]

theorem premise_comp (p : Judgments.Premise) :
    premise (s.comp t) p = premise t (premise s p) := by
  induction p using premise.induct with
  | case1 => simp [premise,call_comp]
  | case2 _ _ body ih | case3 _ body ih =>
    simp only [premise,List.map_map,LanguageDef.mapTypeExpr_comp,call_comp]
    exact congrArg _ (List.map_congr_left (g := premise t ∘ premise s) ih)
  | case4 => simp [premise]

theorem inference_id (r : Inference) : inference .id r = r := by
  simp [inference,call_id,show premise .id = id from funext premise_id]
  rfl

theorem inference_comp (r : Inference) :
    inference (s.comp t) r = inference t (inference s r) := by
  simp [inference,call_comp,Function.comp_def,premise_comp]
  rfl

theorem law_id (r : Record) : law .id id r = r := by
  simp [law,declaration_id,show premise .id = id from funext premise_id]
  rfl

theorem law_comp (i j : Nat → Nat) (r : Record) :
    law (s.comp t) (j ∘ i) r = law t j (law s i r) := by
  have mapped : premise (s.comp t) = premise t ∘ premise s := funext (premise_comp s t)
  simp only [law,declaration_comp,LanguageDef.mapTypeContext_comp,LanguageDef.mapRewriteRule_comp,
    List.map_map,mapped]
  rfl

theorem called (i : Nat → Nat) (r : Record) (x y : Pattern) :
    (law s i r).call (mapPattern s x) (mapPattern s y) = call s (r.call x y) := by
  simp [law,Record.call,Record.arguments,mapTypeContext,call,declaration,
    Function.comp_def,mapPattern]

/-- The order of the guards and the two final calls is forced by the
image of the record, including every argument at every position. -/
theorem law_inference (i : Nat → Nat) (r : Record) :
    (law s i r).inference = inference s r.inference := by
  have ctx : (law s i r).rule.typeContext ++ (law s i r).indices =
      mapTypeContext s (r.rule.typeContext ++ r.indices) := by
    simp [law,mapRewriteRule,mapTypeContext]
  have lhs : (law s i r).rule.left = mapPattern s r.rule.left := rfl
  have rhs : (law s i r).rule.right = mapPattern s r.rule.right := rfl
  simp only [Record.inference,inference,ctx,lhs,rhs,called,List.map_append,List.map_cons,
    List.map_nil,premise]
  rfl

#print axioms inference_comp
#print axioms law_comp
#print axioms law_inference

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
