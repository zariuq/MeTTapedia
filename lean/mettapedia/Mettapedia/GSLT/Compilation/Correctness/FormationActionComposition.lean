module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionSignatures

/-!
# Identity and composition on actual scoped proofs
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Mettapedia.TypeTheory.JudgmentDerivation (Signature SignatureMap Derivation)
open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Judgments.Meaning (Instance)

namespace Arrow

variable {P Q R : Stage} (f : Arrow P Q) (g : Arrow Q R)

theorem value_id (u : P.value) : (identity P).value u = u := by
  change (u.1,u.2.map (mapPattern .id)) = u
  rw [show mapPattern .id = id from funext LanguageDef.mapPattern_id]
  exact Prod.ext rfl (List.map_id _)

theorem goal_id (q : P.goal) : (identity P).goal q = q := by
  change (⟨q.vars,q.hyps.map (identity P).value,(identity P).value q.concl⟩ : P.goal) = _
  erw [show (identity P).value = id from funext value_id,List.map_id]
  rfl

theorem value_comp (u : P.value) : (f.comp g).value u = g.value (f.value u) := by
  refine Prod.ext rfl ?_
  change u.2.map (mapPattern (f.symbols.comp g.symbols)) =
    (u.2.map f.term).map g.term
  erw [List.map_map]
  exact List.map_congr_left fun x _ => LanguageDef.mapPattern_comp _ _ x

theorem goal_comp (q : P.goal) : (f.comp g).goal q = g.goal (f.goal q) := by
  unfold goal
  erw [f.value_comp g,show (f.comp g).value = g.value ∘ f.value from funext (f.value_comp g)]
  erw [List.map_map]
  rfl

private theorem maps {S T : Signature.{0}} {u v : SignatureMap S T}
    (j : ∀ q, u.judgment q = v.judgment q)
    (r : ∀ {q} (s : S.Rule q), HEq (u.rule s) (v.rule s))
    (p : ∀ {q} (s : S.Rule q), HEq (u.position s) (v.position s)) : u = v := by
  obtain ⟨uj,ur,up,uh⟩ := u
  obtain ⟨vj,vr,vp,vh⟩ := v
  obtain rfl : uj = vj := funext j
  have rows : @ur = @vr := by funext q s; exact eq_of_heq (r s)
  cases rows
  have places : @up = @vp := by funext q s; exact eq_of_heq (p s)
  cases places
  rfl

private theorem localUse {x y : P.goal} (eq : x = y)
    (a : Var x.hyps x.concl) (b : Var y.hyps y.concl) (same : a.idx = b.idx) :
    HEq (Sum.inl a : P.source.Rule x) (Sum.inl b : P.source.Rule y) := by
  subst y
  cases Var.ext same
  rfl

private theorem step {x y : P.goal} (eq : x = y) {i : Fin P.rules.length}
    (a : Instance P.model P.heads (P.rules.get i) x.concl)
    (b : Instance P.model P.heads (P.rules.get i) y.concl) (same : a.assign = b.assign) :
    HEq (Sum.inr ⟨i,a⟩ : P.source.Rule x) (Sum.inr ⟨i,b⟩ : P.source.Rule y) := by
  subst y
  cases a
  cases b
  dsimp only at same
  cases same
  rfl

theorem push_id (P : Stage) : (identity P).push = (identity P).originalMap := by
  refine maps goal_id ?_ ?_
  · rintro q ⟨pos | ⟨i,u⟩,ok⟩
    · exact localUse (goal_id q) (pos.map _) pos (Var.idx_map ..)
    · exact step (goal_id q) ((identity P).send u ok) u (assignment_id _)
  · rintro q ⟨pos | ⟨i,u⟩,ok⟩
    · exact heq_of_eq (funext fun k => nomatch k)
    · rfl

theorem push_comp :
    (f.comp g).push = JudgmentPresentationTransport.comp (f.next g) g.push := by
  refine maps (f.goal_comp g) ?_ ?_
  · rintro q ⟨pos | ⟨i,u⟩,ok⟩
    · exact localUse (f.goal_comp g q) (pos.map (f.comp g).value)
        ((pos.map f.value).map g.value)
        ((Var.idx_map ..).trans ((Var.idx_map ..).trans (Var.idx_map ..)).symm)
    · have h := (f.keeps_comp g _).mp ok
      exact step (f.goal_comp g q) ((f.comp g).send u ok)
        (g.send (f.send u h.choose) h.choose_spec) (assignment_comp f.symbols g.symbols _)
  · rintro q ⟨pos | ⟨i,u⟩,ok⟩
    · exact heq_of_eq (funext fun k => nomatch k)
    · rfl

private theorem translate_same {S T : Signature.{0}} {u v : SignatureMap S T} (h : u = v)
    {q : S.Judgment} (d : Derivation S q) : HEq (u.translate d) (v.translate d) := by
  subst v
  rfl

theorem identity_action {q : P.goal} (d : Derivation (identity P).domain q) :
    HEq ((identity P).push.translate d) ((identity P).originalMap.translate d) :=
  translate_same (push_id P) d

/-- The selected source proof, intermediate proof and final proof
agree at all three boundaries of a composite. -/
theorem composed_action {q : P.goal} (d : Derivation (f.comp g).domain q) :
    (f.comp g).originalMap.translate d =
      f.originalMap.translate ((f.first g).translate d) ∧
    f.push.translate ((f.first g).translate d) =
      g.originalMap.translate ((f.next g).translate d) ∧
    HEq ((f.comp g).push.translate d) (g.push.translate ((f.next g).translate d)) := by
  erw [JudgmentPresentationTransport.translate_comp,JudgmentPresentationTransport.translate_comp,
    JudgmentPresentationTransport.translate_comp,JudgmentPresentationTransport.translate_comp]
  exact ⟨rfl,rfl,translate_same (f.push_comp g) d⟩

#print axioms identity_action
#print axioms composed_action

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
