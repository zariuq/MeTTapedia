module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaRigidity
public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaRefill

/-! # Whole-schema meaning of a generated scoped rule

A single assignment instantiates both original schema terms. The recovered
body may contain other metavariables and the output arguments may be
constructed terms. Freshness excludes a self-reference to the selected
metavariable.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedEncoding (BindingContext fillContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open EvaluationScopedExtraction (Ext Focus Generated focus? sites assemble)
variable {S : Signature} {V : Type} {d : V → MetaArity S} {A : Ctx S} {i : S.Srt}
variable [DecidableEq S.Srt] [DecidableEq V]

omit [DecidableEq S.Srt] in
private theorem plug_instance {x : V} {f : Focus d x A i} {p : List Nat} {t : Term (Ext S d) A i}
    (cut : focus? x t p = some f) (one : sites [] t = [(x,p)]) (a : Assignment d d) :
    instantiate a t = fillContext f.context (instantiate a (.op (.inr (.mk x)) f.args)) := by
  let node := Term.op (S := Ext S d) (.inr (.mk x)) f.args
  have filled := EvaluationScopedExtraction.focus_readback x cut
  have small := EvaluationScopedExtraction.sites_support [] t
  rw [one] at small
  have word : support t = [x] := small.symm
  have bound : (support (fillContext f.context node)).length ≤ 1 := by rw [show fillContext f.context node = t from filled,word]; rfl
  rw [←filled]
  exact instantiate_rigid_context a f.context node bound (by simp [node,support])

omit [DecidableEq S.Srt] in
private theorem plug_capture {x : V} {f : Focus d x A i} {p : List Nat} {t : Term (Ext S d) A i}
    (cut : focus? x t p = some f) (one : sites [] t = [(x,p)]) (sel : VariableArguments f.args)
    (B : Term (Ext S d) (d x).1 (d x).2) :
    instantiate (ContextualBinding.answer x B) t = fillContext f.context (rename sel.rho B) := by
  rw [plug_instance cut one,VariableSpines.application_eq_rename_generator x f.args sel.rho sel.realizes,
    ContextualFamily.instantiate_rename,instantiate_generator,ContextualBinding.answer_same]

/-- An extracted contraction is exactly the simultaneous instantiation of
the original left and right terms by the same fresh contextual body. -/
theorem contracts_iff {left right : Term (Ext S d) A i} {g : Generated d A i}
    (source : EvaluationScopedExtraction.extract? left right = some g) (s t : Term (Ext S d) A i) :
    EvaluationScopedRootRule.Contracts g.rule s t ↔
      ∃ B : Term (Ext S d) (d g.identity).1 (d g.identity).2, g.identity ∉ support B ∧
        instantiate (ContextualBinding.answer g.identity B) left = s ∧
        instantiate (ContextualBinding.answer g.identity B) right = t := by
  obtain ⟨x,p,_,a,b,one,two,sourceCut,destCut,proper,⟨sel,recognized⟩,rfl⟩ :=
    (EvaluationScopedExtraction.extract_iff.mp source)
  let node := Term.op (S := Ext S d) (.inr (.mk x)) a.args
  have addr := focus_address sourceCut
  have original : PartTransfer.atAs? left p (a.bound,(d x).2) = some (a.context,node) := by
    rw [←EvaluationScopedExtraction.focus_readback x sourceCut,←addr]
    exact atAs_fill a.context node
  have matched (B : Term (Ext S d) (d x).1 (d x).2) :
      instantiate (ContextualBinding.answer x B) left = fillContext a.context (rename sel.rho B) :=
    plug_capture sourceCut one sel B
  constructor
  · rintro ⟨lhs,dummy,ctx,body,actual,B,checked,_,input,_,chosen,result,fresh,output⟩
    obtain same : a.context = lhs := (Prod.mk.inj (Option.some.inj (original.symm.trans checked))).1
    obtain rfl : sel = actual := Option.some.inj (recognized.symm.trans chosen)
    exact ⟨B,fresh,(matched B).trans ((congrArg (fillContext a.context) result).trans (same ▸ input)),
      (plug_instance destCut two (ContextualBinding.answer x B)).trans output.symm⟩
  · rintro ⟨B,fresh,start,finish⟩
    have shape := (matched B).symm.trans start
    have actual : PartTransfer.atAs? s p (a.bound,(d x).2) = some (a.context,rename sel.rho B) := by
      rw [←shape,←addr]
      exact atAs_fill a.context _
    refine ⟨a.context,node,a.context,rename sel.rho B,sel,B,original,actual,shape,proper,recognized,rfl,fresh,?_⟩
    exact finish.symm.trans (plug_instance destCut two (ContextualBinding.answer x B))

/-- The issued results consequently realize all and only the simultaneous
whole-schema instances, with no machine-side admission hypothesis. -/
theorem issues_iff {left right : Term (Ext S d) A i} {g : Generated d A i}
    (source : EvaluationScopedExtraction.extract? left right = some g)
    (heads : Presentation.Intrinsic.HeadPresentation (Ext S d)) (s t : Term (Ext S d) A i) :
    (∃ q, EvaluationScopedRootRule.issue? heads g.rule s = some q ∧ q.result = t) ↔
      ∃ B : Term (Ext S d) (d g.identity).1 (d g.identity).2, g.identity ∉ support B ∧
        instantiate (ContextualBinding.answer g.identity B) left = s ∧
        instantiate (ContextualBinding.answer g.identity B) right = t :=
  (EvaluationScopedRootRule.results_exact heads g.rule s t).trans (contracts_iff source s t)

/-- The matched side determines the contextual body, even if a candidate
contains other metavariables. -/
theorem body_unique {left right : Term (Ext S d) A i} {g : Generated d A i}
    (source : EvaluationScopedExtraction.extract? left right = some g) :
    Function.Injective (fun B => ContextualFamily.instantiate (ContextualBinding.answer g.identity B) left) := by
  obtain ⟨x,_,_,a,_,one,_,cut,_,_,⟨sel,_⟩,rfl⟩ := EvaluationScopedExtraction.extract_iff.mp source
  intro B C eq
  change ContextualFamily.instantiate (ContextualBinding.answer x B) left =
    ContextualFamily.instantiate (ContextualBinding.answer x C) left at eq
  rw [plug_capture cut one sel B,plug_capture cut one sel C] at eq
  exact rename_injective sel.inverse (ScopedEncoding.fillContext_injective a.context eq)

theorem body_support_le {left right : Term (Ext S d) A i} {g : Generated d A i}
    (source : EvaluationScopedExtraction.extract? left right = some g)
    (B : Term (Ext S d) (d g.identity).1 (d g.identity).2) :
    (support B).length ≤ (support (instantiate (ContextualBinding.answer g.identity B) left)).length := by
  obtain ⟨x,_,_,a,_,one,_,cut,_,_,⟨sel,_⟩,rfl⟩ := EvaluationScopedExtraction.extract_iff.mp source
  change _ ≤ (support (instantiate (ContextualBinding.answer x B) left)).length
  rw [plug_capture cut one sel B]
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (ContextualFamily.support_rename (S := S) (source := d) sel.rho B).symm))
    (context_size a.context (rename sel.rho B))

/-- A body which mentions its own metavariable cannot be replaced by a
different, fresh witness yielding the same matched term. -/
theorem cyclic_refused {left right : Term (Ext S d) A i} {g : Generated d A i}
    (source : EvaluationScopedExtraction.extract? left right = some g)
    (B : Term (Ext S d) (d g.identity).1 (d g.identity).2) (occurs : g.identity ∈ support B) :
    ∀ t, ¬EvaluationScopedRootRule.Contracts g.rule (instantiate (ContextualBinding.answer g.identity B) left) t := by
  intro t step
  obtain ⟨C,fresh,eq,_⟩ := (contracts_iff source ..).mp step
  exact fresh ((body_unique source eq) ▸ occurs)

#print axioms body_unique
#print axioms cyclic_refused
#print axioms contracts_iff
#print axioms issues_iff
end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation
