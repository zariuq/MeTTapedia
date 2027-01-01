module

public import Mettapedia.GSLT.Compilation.EvaluationConstructorTyping
public import Mettapedia.GSLT.Compilation.EvaluationArrowValue
import all Mettapedia.GSLT.Compilation.EvaluationArrowValue
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The evaluator's generated row for a unary binding value

The source signature fixes how the reader expands the operand register.
On an anonymous abstraction the expanded row returns the entire body under
the original binder, for arbitrary loose indices and continuation terms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open Administration (rawRows ControlShape arrowValueRule Fires)
open LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (rawArrowRule)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (continuation)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (operand)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

/-- The pattern passes in the representation phase of the public module reader,
applied to one rewrite. The last pass only accesses the grammar. -/
def representRow (l : LanguageDef.Source) (r : RewriteRule) : RewriteRule :=
  CollectionLiteralKinds.rekindRule l (explicitSubstRule (bindNamesRule (etaLongRule l r)))

private theorem params_found {l : LanguageDef.Source} (distinct : (l.terms.map GrammarRule.label).Nodup)
    {g : GrammarRule} (member : g ∈ l.terms) : paramsOf l g.label = g.params := by
  cases h : l.terms.find? (fun row => row.label == g.label) with
  | none => exact absurd (by simp) ((List.find?_eq_none.mp h) g member)
  | some other =>
    have holds := List.find?_some h
    have eq := List.inj_on_of_nodup_map distinct (List.mem_of_find?_eq_some h) member (eq_of_beq holds)
    subst other
    simp [paramsOf,h]

private theorem expanded {sig : LanguageDef.Source} {n : Layout} {sort head : String} {p : TermParam}
    (guest : paramsOf sig head = [p]) (depth : slotDepth p = 1) (regular : head ≠ Pattern.evalHead)
    (control : String) (ps : paramsOf sig control = [baseParam "term" sort,baseParam "kont" (n.kont sort)])
    (x k : String) (seen : List (String × Nat)) :
    etaLong sig seen 0 (.apply control [.apply head [.fvar x],.fvar k]) =
      .apply control [.apply head [.lambda none (.fvar x)],.fvar k] := by
  by_cases special : control = Pattern.evalHead
  · simp [etaLong,special,etaScope,etaList,regular,guest,etaArguments,depth,wrapBinders]
  · have zero (x t : String) : slotDepth (.simple x (.base t)) = 0 := rfl
    simp [etaLong,special,regular,ps,guest,etaArguments,depth,zero,wrapBinders,baseParam]

private theorem represented_value {sig : LanguageDef.Source} (n : Layout) (sort head : String) {p : TermParam}
    (guest : paramsOf sig head = [p]) (depth : slotDepth p = 1) (regular : head ≠ Pattern.evalHead)
    (fixed : ∀ h ∈ [n.eval sort,n.ret sort], paramsOf sig h = [baseParam "term" sort,baseParam "kont" (n.kont sort)])
    (ctx : List (String × TypeExpr)) :
    Administration.operationalRow (representRow sig {rawArrowRule n sort head with typeContext := ctx}) =
      arrowValueRule n sort head := by
  let r := rawArrowRule n sort head
  let seen := slotDepths sig 0 r.left
  have a := expanded (n := n) guest depth regular _ (fixed _ List.mem_cons_self) (operand n) (continuation n) seen
  have b := expanded (n := n) guest depth regular _ (fixed (n.ret sort) (by simp)) (operand n) (continuation n) seen
  change etaLong sig seen 0 r.left = _ at a
  change etaLong sig seen 0 r.right = _ at b
  change Administration.operationalRow (CollectionLiteralKinds.rekindRule sig
    (explicitSubstRule (bindNamesRule {r with typeContext := ctx, premises := [], left := etaLong sig seen 0 r.left, right := etaLong sig seen 0 r.right}))) = _
  rw [a,b]
  simp [Administration.operationalRow,CollectionLiteralKinds.rekindRule,CollectionLiteralKinds.rekind,
    CollectionLiteralKinds.rekindArguments,explicitSubstRule,bindNamesRule,bindNames,explicitSubst,applicationOf,
    applicationSubst?,arrowValueRule,rawArrowRule,controlRule,r,regular]

/-- The unique raw entry row, read with the constructor parameters of the
generated signature, fires on every abstraction with precisely the original
body. The only scheduling tests concern the source constructors and rules. -/
theorem binding_value_frame {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} {p : TermParam}
    (valid : l.validate = []) (inside : g ∈ l.terms) (decl : g.category ∈ l.typeNames)
    (binder : g.params = [p]) (depth : slotDepth p = 1) (regular : g.label ≠ Pattern.evalHead)
    (value : g.label ∈ s.values) (base : BaseSlotsFor l s) (located : LocatedRootsFor l) :
    ∃ c r, emitFor l s false = .ok c ∧
      (rawRows c).filter (fun q => (ControlShape.first ((layout l).eval g.category) g.label).admits q.left) = [r] ∧
      Administration.operationalRow (representRow (rowPresentation l s) r) = arrowValueRule (layout l) g.category g.label ∧
      ∀ body k candidate, Fires (representRow (rowPresentation l s) r)
        (.apply ((layout l).eval g.category) [.apply g.label [.lambda none body],k]) candidate ↔
        candidate = .apply ((layout l).ret g.category) [.apply g.label [.lambda none body],k] := by
  obtain ⟨c,em⟩ := (emitFor_coverage l s false).mpr ⟨base,located⟩
  let n := layout l
  let sig := rowPresentation l s
  let raw := rawArrowRule n g.category g.label
  let ctx := [(continuation n,TypeExpr.base (n.kont g.category))]
  let r := {raw with typeContext := ctx}
  have selected := eval_candidates valid em inside
  have first : (controlRules n s g (slots s g)).take 1 = [r] := by
    simp [controlRules,value,binder,r,raw,rawArrowRule,operand,continuation,ctx,controlRule]
  have distinct := DeclarationKeys.distinct_term_headers l s valid
  have fields : paramsOf sig g.label = [p] := (params_found distinct (original_member inside)).trans binder
  have fixed (h : String) (mem : h ∈ [n.eval g.category,n.ret g.category]) :
      paramsOf sig h = [baseParam "term" g.category,baseParam "kont" (n.kont g.category)] := by
    let row := constructorRow h n.state [baseParam "term" g.category,baseParam "kont" (n.kont g.category)]
    have member : row ∈ sig.terms := fixed_member decl (by
      simp at mem
      rcases mem with rfl | rfl <;> simp [row,sortCtors,n])
    exact params_found distinct member
  have rep := represented_value n _ _ fields depth regular fixed ctx
  refine ⟨c,r,em,selected.trans first,rep,?_⟩
  intro body k candidate
  rw [←Administration.fires_ignores_context (representRow sig r)]
  change Fires (Administration.operationalRow (representRow sig r)) _ _ ↔ _
  rw [rep]
  exact Administration.arrow_value_fires_iff ..

#print axioms binding_value_frame
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
