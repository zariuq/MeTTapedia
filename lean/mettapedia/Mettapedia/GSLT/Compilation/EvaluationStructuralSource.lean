module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Control.StrategyBlockMeaning

/-! # Source coverage for module-local recursive values and both demand notations -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Order)
open Control.AuthoredEvaluation.Named
open LanguageDef.ModuleSource (ApplicationPolicy Document UniqueStrategy selectStrategy select_iff elaborate)

def ValueRow (l : LanguageDef.Source) (v : String × List Bool) (out : Order) : Prop :=
  ValueHead l (v.1,v.2.length) out.head ∧
  out.positions = (List.range v.2.length).filter (fun i => v.2[i]? == some true)

theorem value_required {l : LanguageDef.Source} {v : String × List Bool} {row : Order} (ok : ValueRow l v row) (i : Nat) :
    i ∈ row.positions ↔ v.2[i]? = some true := by
  rw [ok.2]
  simp only [List.mem_filter,List.mem_range,beq_iff_eq,and_iff_right_iff_imp]
  exact fun found => (List.getElem?_eq_some_iff.mp found).choose

theorem readValue_iff (l : LanguageDef.Source) (v : String × List Bool) (row : Order) :
    readValue l v = .ok row ↔ ValueRow l v row := by
  obtain ⟨head,slots⟩ := row
  unfold readValue ValueRow
  rw [← value_iff]
  cases h : resolveValue l (v.1,v.2.length) <;> simp [bind,Except.bind,pure,Except.pure,eq_comm]

/-- The orders a block's directives mean. A sequence or a focus layout reads its rows, and the
orders of the declared values (`values`) are inherited by them; a word table is first expanded by
its fallback word, then projected. -/
def OrdersMean (l : LanguageDef.Source) (key : String) (vs : ValuePatterns) (values : List Order) :
    Directives → List Order → Prop
  | .questions _, _ => False
  | .seq rs, os => ∃ written, List.Forall₂ (SeqRow l) rs written ∧ inheritValueOrders values written = os
  | .focus rs, os => ∃ written,
      List.Forall₂ (fun head (o : Order) => o.head = head ∧ OrderedContexts l head (atHead head rs) o.positions)
        (rs.map Prod.fst).eraseDups written ∧ inheritValueOrders values written = os
  | .words finish rows fallback, os => ∃ seqs,
      Control.LocalStrategy.Projects l
        ⟨key, Control.LocalStrategy.expandFallback l rows fallback, if finish == .declaredValue then some vs else none⟩
        seqs ∧
      List.Forall₂ (SeqRow l) (seqs.filter fun row => !row.2.isEmpty) os

def Reads (l : LanguageDef.Source) (target : String) (b : StrategyBlock) (c : Code) :=
  b.target = target ∧ List.Forall₂ (ValueRow l) b.patterns c.dataRows ∧
    OrdersMean l b.label b.patterns c.dataRows b.directives c.orders

theorem readCode_iff (l : LanguageDef.Source) (target : String) (b : StrategyBlock) (code : Code) :
    readCode target l b = .ok code ↔ Reads l target b code := by
  obtain ⟨vs,os⟩ := code
  have values := traversal_iff (readValue l) _ (readValue_iff l) b.patterns vs
  by_cases hit : b.target = target
  · simp only [readCode,Reads,hit,← values,true_and]
    cases layout : b.directives with
    | questions plan =>
      cases b.patterns.mapM (readValue l) <;> simp [OrdersMean,bind,Except.bind,throw]
    | seq rows =>
      have orders (written : List Order) := traversal_iff (namedOrder l) _ (namedOrder_iff l) rows written
      simp only [OrdersMean,←orders,resolveOrders]
      cases a : b.patterns.mapM (readValue l) <;> cases b : rows.mapM (namedOrder l) <;>
        simp (config := {contextual := true}) [bind,Except.bind,pure,Except.pure,eq_comm]
    | focus rs =>
      have orders (written : List Order) := traversal_iff (fun head => focusOrder l head (atHead head rs)) _
        (fun h => focusOrder_iff l h _) (rs.map Prod.fst).eraseDups written
      simp only [OrdersMean,←orders,focusOrders]
      cases a : b.patterns.mapM (readValue l) <;>
        cases b : (rs.map Prod.fst).eraseDups.mapM (fun head => focusOrder l head (atHead head rs)) <;>
        simp (config := {contextual := true}) [bind,Except.bind,pure,Except.pure,eq_comm]
    | words finish rows fallback =>
      simp only [OrdersMean,ite_true,← Control.LocalStrategy.projectRows_iff]
      generalize Control.LocalStrategy.projectRows l ⟨b.label, Control.LocalStrategy.expandFallback l rows fallback,
        if finish == .declaredValue then some b.patterns else none⟩ = projection
      cases projection with
      | error err =>
        cases b.patterns.mapM (readValue l) <;> simp [bind,Except.bind]
      | ok seqs =>
        have orders := traversal_iff (namedOrder l) _ (namedOrder_iff l) (seqs.filter fun row => !row.2.isEmpty) os
        simp only [Except.ok.injEq,exists_eq_left',←orders,resolveOrders]
        cases readVs : b.patterns.mapM (readValue l) <;> cases readOs : (seqs.filter fun row => !row.2.isEmpty).mapM (namedOrder l) <;>
          simp_all [bind,Except.bind,pure,Except.pure]
  · simp [readCode,Reads,hit,bind,Except.bind,throw]

/-- Admission is characterized directly on the selected source occurrence,
its field patterns and demand clauses, and the guest language. -/
theorem local_coverage (lib : ModuleProgram.Library) (d : Document) (key : String)
    (target : Option String) (policy : ApplicationPolicy) :
    (∃ p, compileLocal lib d key target policy = .ok p) ↔
      ∃ src l block code, d.atTheory target = some src ∧ elaborate lib src policy = .ok l ∧
        UniqueStrategy (Control.StrategyRoles.forRole l .evaluation d.strategies) ((src.entry.map (String.intercalate "." ·.1)).getD "") key block ∧
        Reads l ((src.entry.map (String.intercalate "." ·.1)).getD "") block code ∧
        sourceClass l ∧ code.Scoped l ∧ code.Agrees := by
  simp only [←select_iff,←readCode_iff,← coverage]
  cases en : d.atTheory target with
  | none => simp [compileLocal,en,throw]
  | some src =>
    cases load : elaborate lib src policy with
    | error err => simp [compileLocal,en,load,Except.mapError,bind,Except.bind]
    | ok l =>
      let name := (src.entry.map (String.intercalate "." ·.1)).getD ""
      cases sel : selectStrategy (Control.StrategyRoles.forRole l .evaluation d.strategies) name key with
      | error err =>
        dsimp only [name] at sel
        simp [compileLocal,Control.StrategyRoles.select,en,load,sel,Except.mapError,bind,Except.bind]
      | ok block =>
        cases read : readCode name l block with
        | error err => simp [compileLocal,Control.StrategyRoles.select,en,load,name,sel,read,Except.mapError,bind,Except.bind] at *
        | ok code => simp [compileLocal,Control.StrategyRoles.select,en,load,name,sel,read,Except.mapError,bind,Except.bind] at *

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
