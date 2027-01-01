module

public import Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection
public import Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping
public import Mettapedia.GSLT.Compilation.EvaluationRootSteps

import all Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection
import all Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping
import all Mettapedia.GSLT.Compilation.EvaluationRootSteps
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
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
@[expose] public section

/-! # Loaded and finished states at the mixed evaluator's public boundary

The read grammar preserves the guest constructor typing in arbitrary free
and bound contexts. Each generated done tag is terminal for every payload.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open SourceInventory
open LanguageDef.WellSorted
open Administration (operationalRow rawRows possibleHead)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)
open private changed from Mettapedia.GSLT.Compilation.EvaluationMixedControlSelection
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem mixed_finished_checked {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) (root : String) :
    RootExecution.finishedChecked (layout m.language) e.language.eraseBinderMetadata root = true := by
  let test := fun r : RewriteRule => !possibleHead ((layout m.language).done_ root) r.left
  have inv := congrArg (List.map RewriteRule.eraseBinderMetadata) (public_inventory covered em read)
  have table : e.language.eraseBinderMetadata.rewrites.map operationalRow = (rawRows c).map (fun r => operationalRow (cooked m r)) := by
    simpa only [LanguageDef.Source.eraseBinderMetadata,List.map_map,Function.comp_def,operationalRow,cooked,RewriteRule.eraseBinderMetadata] using inv
  have raw := finished_checked (show emitFor m.language m.spec false = .ok c from em) root
  change (rawRows c).all test = true at raw
  apply List.all_eq_true.mpr
  intro r inside
  have seen := List.mem_map_of_mem (f := operationalRow) inside
  rw [table] at seen
  obtain ⟨q,member,equal⟩ := List.mem_map.mp seen
  have rawHead := List.all_eq_true.mp raw q member
  have same : test (cooked m q) = test q := by
    rcases changed covered em member with eq | ⟨g,_,_,exit,old,new_⟩
    · rw [eq]
    · rw [new_,old]; rfl
  change test r = true
  exact (congrArg test equal).symm.trans (same.trans rawHead)

theorem mixed_done_terminal {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) (root : String)
    (env : Engine.RelationEnv) (t out : Pattern) :
    ¬ReferenceStep.Step env e.language.eraseBinderMetadata (value (layout m.language) root t) out :=
  RootExecution.no_done (mixed_finished_checked covered em read root) env t out

theorem mixed_signature {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) :
    e.language.eraseBinderMetadata.terms = (rowPresentation m.language m.spec).terms ∧
    e.language.eraseBinderMetadata.types = (rowPresentation m.language m.spec).types := by
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have params (g : GrammarRule) (mem : g ∈ m.language.terms) := parameter_of_constructor (covered.constructors g mem)
  obtain ⟨c',em',out⟩ := rows_of_source m.admitted.valid empty covered.quiet covered.arity
    params covered.base covered.located (readable_scopes covered.regular covered.rules)
  obtain rfl := Except.ok.inj (em'.symm.trans em)
  rw [read] at out
  obtain ⟨_,_,pair⟩ := Option.map_eq_some_iff.mp (show _ = some (e.language,e.signatures) from out.symm)
  exact ⟨(congrArg (fun (p : LanguageDef.Source × List LogicRelationDecl) => p.1.terms) pair).symm,
    (congrArg (fun (p : LanguageDef.Source × List LogicRelationDecl) => p.1.types) pair).symm⟩

/-- Both ports preserve the caller's free-variable and de Bruijn contexts.
The terminal payload may be any object at the guest sort. -/
theorem mixed_port_types {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) {root : String} (decl : root ∈ m.language.typeNames)
    {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (start : OpenPatternWellSorted m.language free Γ (.base root) s) (goal : OpenPatternWellSorted m.language free Γ (.base root) t) :
    let n := layout m.language
    let l := e.language.eraseBinderMetadata
    OpenPatternWellSorted l free Γ (.base n.state) (load n root s) ∧ OpenPatternWellSorted l free Γ (.base n.state) (value n root t) := by
  let n := layout m.language
  let l := e.language.eraseBinderMetadata
  have sig := (mixed_signature covered em read).1
  have inc : m.language.terms ⊆ l.terms := fun _ h => sig ▸ original_member h
  have row {q : GrammarRule} (present : q ∈ sortCtors n root) : q ∈ l.terms := sig ▸ fixed_member decl present
  have k := row (q := constructorRow (n.halt root) (n.kont root) []) (by simp [sortCtors])
  have d := row (q := constructorRow (n.done_ root) n.state [baseParam "term" root]) (by simp [sortCtors])
  have eval := row (q := constructorRow (n.eval root) n.state [baseParam "term" root,baseParam "kont" (n.kont root)]) (by simp [sortCtors])
  have halt : HasType l free Γ (.apply (n.halt root) []) (.base (n.kont root)) :=
    .constructor k (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow]) .nil
  have begin_ : HasType l free Γ (load n root s) (.base n.state) :=
    .constructor eval (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow])
      (.cons trivial rfl (start.1.of_terms_subset inc) (.cons trivial rfl halt .nil))
  have end_ : HasType l free Γ (value n root t) (.base n.state) :=
    .constructor d (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow,baseParam])
      (.cons trivial rfl (goal.1.of_terms_subset inc) .nil)
  refine ⟨⟨begin_,?_,?_,begin_.isWellScopedAt⟩,⟨end_,?_,?_,end_.isWellScopedAt⟩⟩
  · simpa only [load,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,Bool.and_true] using start.2.1
  · simpa only [load,isObjectPattern,isObjectPatternList,Bool.and_true] using start.2.2.1
  · simpa only [value,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,Bool.and_true] using goal.2.1
  · simpa only [value,isObjectPattern,isObjectPatternList,Bool.and_true] using goal.2.2.1

#print axioms mixed_finished_checked
#print axioms mixed_done_terminal
#print axioms mixed_port_types
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
