module

public import Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection
public import Mettapedia.GSLT.Compilation.EvaluationSortedRuns

import all Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection
import all Mettapedia.GSLT.Compilation.EvaluationSortedRuns
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Mettapedia.GSLT.Compilation.EvaluationArrowValue
import all Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
@[expose] public section

/-! # Typed traversal through the complete read evaluator

Ordinary frames keep the emitter's original layouts. On a binding input
a value returns the open body, while a nonvalue with no demanded operand
enters contraction with the same body. Both use the selected public row.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open SourceInventory
open Administration (operationalRow rawRows ControlShape possibleHead OperandView whole atSlot selectsLayout)
open LanguageDef.WellSorted
open ReferenceStep.Fixed (Step)
open ReferenceStep (ruleReduct? ruleReduct?_of_undeclared captureSites captureSitesOf)
open Administration (operand continuation filled)
open ValueSorts (rawInputFor)
open private apart from Mettapedia.GSLT.Compilation.EvaluationArrowValue
open private selected_for represented_for from Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
open private changed from Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection

private theorem agrees_any (f : RewriteRule → Bool) (respect : ∀ r, f (operationalRow r) = f r)
    {a b : Option RewriteRule} (h : a.map operationalRow = b.map operationalRow) :
    a.any f = b.any f := by
  have eq (x : Option RewriteRule) : (x.map operationalRow).any f = x.any f := by
    cases x with
    | none => rfl
    | some r => exact respect r
  exact (eq a).symm.trans ((congrArg (·.any f) h).trans (eq b))

private theorem away_return (m : Machine) (ty head : String) (g : GrammarRule) (exit : ValueSorts.Exit) :
    (ControlShape.second ((layout m.language).ret ty) head).admits (rawInputFor exit (layout m.language) g.category g.label).left = false := by
  simp [rawInputFor,controlRule,ControlShape.admits,Ne.symm (ret_ne_eval (layout m.language) ty g.category)]

private theorem ordinary_traversal {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    {g : GrammarRule} (found : g ∈ m.language.terms) (simple : SortedExecution.ordinaryParams g = true) :
    SortedExecution.traversalChecks m (layout m.language) e.language.eraseBinderMetadata g g.category = true := by
  let n := layout m.language
  let old := {m.language with «rewrites» := rawRows c}
  let l := e.language.eraseBinderMetadata
  have first (ty name : String) (t : OperandView g.params.length n.forbidden) :
      selectsLayout l name (whole (n.eval ty) g n.forbidden) t = selectsLayout old name (whole (n.eval ty) g n.forbidden) t := by
    apply agrees_any (fun r => operationalRow r == _) (fun _ => rfl)
    apply unchanged_selection covered em read (.first (n.eval ty) g.label)
    intro other mem non exit
    have diff : other.label ≠ g.label := by
      intro same
      have eq := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil m.language m.admitted.valid) mem found same
      rw [eq,simple] at non
      cases non
    simp [rawInputFor,controlRule,ControlShape.admits,possibleHead,diff]
  have next (ty name : String) (j : Nat) (slot : OperandSlot) (fits : slot.index < g.params.length) (t : OperandView g.params.length n.forbidden) :
      selectsLayout l name (atSlot n (n.ret ty) g j slot fits) t = selectsLayout old name (atSlot n (n.ret ty) g j slot fits) t := by
    apply agrees_any (fun r => operationalRow r == _) (fun _ => rfl)
    exact unchanged_selection covered em read (.second (n.ret ty) (n.frame g.label j)) (fun h _ _ exit => away_return m _ _ h exit)
  have oldOK := traversal_checked em found
  change SortedExecution.traversalChecks m n old g g.category = true at oldOK
  change SortedExecution.traversalChecks m n l g g.category = true
  simpa only [SortedExecution.traversalChecks,StrictExecution.traversalFor,StrictExecution.enterFor,
    StrictExecution.resumeFor,first,next] using oldOK

private theorem transfer_fires (exit : ValueSorts.Exit) (n : Layout) (ty head : String) (body k out : Pattern) :
    let r := ValueSorts.emittedFor exit n ty head
    Administration.Fires r (filled (n.eval ty) head body k) out ↔ out = filled (exit.target n ty) head body k := by
  change Administration.Fires (ValueSorts.emittedFor exit n ty head) _ _ ↔ _
  rw [← Administration.fires_ignores_context]
  exact Administration.binderTransfer_fires (exit.label n head) (n.eval ty) (exit.target n ty) head
    (operand n) (continuation n) (apart n) body k out

private theorem binder_step (exit : ValueSorts.Exit) {m : Machine} (covered : MixedSource m.language m.spec)
    {c : Code} (em : emit m = .ok c) {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    {g : GrammarRule} (source : g ∈ m.language.terms) {p : TermParam} (field : g.params = [p]) (depth : CoreReduction.slotDepth p = 1)
    (applies : exit.applies m.spec g.label) (env : Engine.RelationEnv) (body k out : Pattern) :
    let n := layout m.language
    Step env e.language.eraseBinderMetadata (filled (n.eval g.category) g.label body k) out ↔
      out = filled (exit.target n g.category) g.label body k := by
  let n := layout m.language
  let q := ControlShape.first (n.eval g.category) g.label
  let actual := ValueSorts.emittedFor exit n g.category g.label
  have table := selected_inventory covered em read q
  rw [selected_for exit em m.admitted.valid source field depth applies] at table
  have eq : cooked m (rawInputFor exit n g.category g.label) = actual := by
    unfold cooked
    rw [represented_for exit _ m.admitted.valid source field depth (covered.regular g source)]
    rfl
  rw [List.map_singleton,eq] at table
  generalize hs : e.language.eraseBinderMetadata.rewrites.filter (fun r => q.admits r.left)= candidates at table
  cases candidates with
  | nil => cases table
  | cons r rs =>
    have pair := List.cons.inj table
    obtain rfl : rs = [] := List.map_eq_nil_iff.mp pair.2
    have emp := congrArg RewriteRule.premises pair.1
    change r.premises = [] at emp
    have sel : q.select? e.language.eraseBinderMetadata = some r := by simp [ControlShape.select?,hs,emp]
    exact (q.step_iff sel env [.lambda none body] k out).trans
      ((Administration.same_firing pair.1 _ _).trans (transfer_fires exit n g.category g.label body k out))

open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

/-- On the installed grammar, inspection, operand focus, resumption and halt
have the strategy's meaning, including an open unary body at either exit. -/
theorem emitted_traversal {m : Machine} (covered : MixedSource m.language m.spec)
    {c : Code} (em : emit m = .ok c) {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    {root : String} (decl : root ∈ m.language.typeNames) :
    SortedExecution.TraversalLaws m (layout m.language) e.language.eraseBinderMetadata root := by
  let n := layout m.language
  constructor
  · intro g mem bare
    obtain ⟨nm,kind,ty,shape⟩ := bare
    cases mode : g.collectionRepresentation with
    | wrapped => simp [GrammarRule.bareParams,mode] at shape
    | bare =>
      simp only [GrammarRule.bareParams,mode] at shape
      exact parameter_of_constructor (covered.constructors g mem) (.simple nm (.collection kind ty)) (shape ▸ List.mem_cons_self)
  · exact fun _ found simple => ordinary_traversal covered em read found simple
  · intro g mem non
    rcases covered.constructors g mem with simple | ⟨p,_,_,one,depth,_⟩
    · have ordinary : SortedExecution.ordinaryParams g = true := List.all_eq_true.mpr (by
        intro p h
        obtain ⟨_,_,rfl⟩ := simple p h
        rfl)
      rw [ordinary] at non
      cases non
    · have binder : ∃ b name ty, g.params = [.abstractionNamed b name ty] := by
        cases p <;> first | exact ⟨_,_,_,one⟩ | contradiction
      refine ⟨binder,ValueSorts.order_empty covered.base mem one depth,?_⟩
      intro env body k out
      by_cases valued : g.label ∈ m.spec.values
      · simpa [valued,filled,ValueSorts.Exit.target] using
          binder_step .value covered em read mem one depth valued env body k out
      · simpa [valued,filled,ValueSorts.Exit.target] using
          binder_step .ready covered em read mem one depth valued env body k out
  · have same := unchanged_selection covered em read (.second (n.ret root) (n.halt root))
        (fun g _ _ exit => away_return m _ _ g exit)
    exact (agrees_any (fun r => operationalRow r == operationalRow (haltRule n root)) (fun _ => rfl) same).trans
      (halt_checked em m.admitted.valid decl)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
