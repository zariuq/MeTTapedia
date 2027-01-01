module

public import Mettapedia.GSLT.Compilation.EvaluationBindingValueSorts
import all Mettapedia.GSLT.Compilation.EvaluationArrowValue
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The complete represented binding-value row in the public inventory

The emitted value control declares the outer continuation. Its operand
becomes the body metavariable of an anonymous abstraction. The represented
source contains this entire row, including its written type context.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open SourceInventory
open Administration (rawRows ControlShape)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (rawArrowRule)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (continuation)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (operand)
open private expanded params_found from Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

def emittedFor (exit : Exit) (n : Layout) (sort head : String) : RewriteRule :=
  input (exit.label n head) (n.eval sort) (exit.target n sort) head
    (register n.forbidden 1 (argName 0)) (register n.forbidden 1 "continuation") (.base (n.kont sort))

def sortedFor (exit : Exit) (n : Layout) (sort head : String) (codomain : TypeExpr) : RewriteRule :=
  ValueDeclaration.row (exit.label n head) (n.eval sort) (exit.target n sort) head
    (register n.forbidden 1 (argName 0)) (register n.forbidden 1 "continuation") codomain (.base (n.kont sort))

def emittedInput := emittedFor .value
def sortedValue := sortedFor .value

def Exit.applies (e : Exit) (s : Spec) (head : String) : Prop := match e with
  | .value => head ∈ s.values
  | .ready => head ∉ s.values

/-- A strategy admitted by the emitter cannot demand this operand: it
would have to be both a simple base parameter and an abstraction slot. -/
theorem order_empty {l : LanguageDef.Source} {s : Spec} (base : BaseSlotsFor l s) {g : GrammarRule} (source : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1) : s.order g.label = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i listed
  obtain ⟨nm,ty,member⟩ := base g source i listed
  rw [field] at member
  cases i with
  | zero =>
    have eq : p = .simple nm (.base ty) := Option.some.inj member
    rw [eq] at depth
    cases depth
  | succ i => simp at member

def rawInputFor (exit : Exit) (n : Layout) (sort head : String) : RewriteRule :=
  let term := Pattern.apply head [.fvar (operand n)]
  let k := Pattern.fvar (continuation n)
  controlRule (exit.label n head) [(continuation n,.base (n.kont sort))]
    (.apply (n.eval sort) [term,k]) (.apply (exit.target n sort) [term,k])

private theorem selected_for (exit : Exit) {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (valid : l.validate = []) {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p])
    (depth : slotDepth p = 1) (selected : exit.applies s g.label) :
    (rawRows c).filter (fun q => (ControlShape.first ((layout l).eval g.category) g.label).admits q.left) =
      [rawInputFor exit (layout l) g.category g.label] := by
  rw [eval_candidates valid em source]
  have no := order_empty ((emitFor_coverage l s false).mp ⟨c,em⟩).1 source field depth
  cases exit with
  | value =>
    change g.label ∈ s.values at selected
    simp [controlRules,selected,field,rawInputFor,Exit.target,Exit.label,operand,continuation,controlRule]
  | ready =>
    change g.label ∉ s.values at selected
    simp [controlRules,selected,slots,no,field,rawInputFor,Exit.target,Exit.label,operand,continuation,controlRule]

private theorem represented_for (exit : Exit) {l : LanguageDef.Source} (s : Spec) (valid : l.validate = []) {g : GrammarRule}
    (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) :
    let n := layout l
    representRow (rowPresentation l s) (rawInputFor exit n g.category g.label) = emittedFor exit n g.category g.label := by
  let n := layout l
  let sig := rowPresentation l s
  let r := rawInputFor exit n g.category g.label
  let seen := slotDepths sig 0 r.left
  have decl := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g source
  have distinct := DeclarationKeys.distinct_term_headers l s valid
  have guest : paramsOf sig g.label = [p] := (params_found distinct (original_member source)).trans field
  have fixed (h : String) (mem : h ∈ [n.eval g.category,exit.target n g.category]) :
      paramsOf sig h = [baseParam "term" g.category,baseParam "kont" (n.kont g.category)] := by
    let row := controlCtor n h g.category
    have inSig : row ∈ sig.terms := fixed_member decl (by
      rcases List.mem_cons.mp mem with rfl | rest
      · simp [row,controlCtor,sortCtors,n]
      · obtain rfl := List.mem_singleton.mp rest; cases exit <;> simp [row,controlCtor,sortCtors,n,Exit.target])
    exact params_found distinct inSig
  have a := expanded (n := n) guest depth regular _ (fixed _ List.mem_cons_self) (operand n) (continuation n) seen
  have b := expanded (n := n) guest depth regular _ (fixed _ (List.mem_cons_of_mem _ List.mem_cons_self)) (operand n) (continuation n) seen
  change etaLong sig seen 0 r.left = _ at a
  change etaLong sig seen 0 r.right = _ at b
  change CollectionLiteralKinds.rekindRule sig
    (explicitSubstRule (bindNamesRule {r with premises := [],left := etaLong sig seen 0 r.left,right := etaLong sig seen 0 r.right})) = _
  rw [a,b]
  simp [CollectionLiteralKinds.rekindRule,CollectionLiteralKinds.rekind,CollectionLiteralKinds.rekindArguments,
    explicitSubstRule,bindNamesRule,bindNames,explicitSubst,applicationOf,applicationSubst?,emittedFor,input,ValueDeclaration.side,r,
    rawInputFor,operand,continuation,regular,controlRule,n]

theorem represented_member_for (exit : Exit) {l target : LanguageDef.Source} {s : Spec} {c : Code}
    (em : emitFor l s false = .ok c)
    (inventory : target.rewrites = (rawRows c).map (representRow (rowPresentation l s)))
    (valid : l.validate = []) {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p])
    (depth : slotDepth p = 1) (regular : g.label ≠ Pattern.evalHead) (selected : exit.applies s g.label) :
    emittedFor exit (layout l) g.category g.label ∈ target.rewrites := by
  have raw := selected_for exit em valid source field depth selected
  have occurs := List.mem_filter.mp (raw.symm ▸ (List.mem_singleton_self _))
  rw [inventory]
  exact List.mem_map.mpr ⟨_,occurs.1,represented_for exit s valid source field depth regular⟩

/-- Recover the actual represented input given the inventory returned by
the binding-aware public module reader. -/
theorem represented_member {l target : LanguageDef.Source} {s : Spec} {c : Code}
    (em : emitFor l s false = .ok c)
    (inventory : target.rewrites = (rawRows c).map (representRow (rowPresentation l s)))
    (valid : l.validate = []) {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p])
    (depth : slotDepth p = 1) (regular : g.label ≠ Pattern.evalHead) (value : g.label ∈ s.values) :
    emittedInput (layout l) g.category g.label ∈ target.rewrites :=
  represented_member_for .value em inventory valid source field depth regular value

theorem infer_emitted_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (source : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    (sigs : List LogicRelationDecl) :
    inferRuleSort target sigs (emittedFor exit (layout l) g.category g.label) =
      .ok (sortedFor exit (layout l) g.category g.label cod) := by
  let n := layout l
  have separate := Ne.symm (Administration.register_separate n.forbidden (0 : Fin 1))
  have sort := infer_input_for exit s valid terms source field arrow separate
    (exit.label n g.label) (.base (n.kont g.category)) sigs
  simpa only [n,emittedFor,sortedFor,Fin.val_zero,ite_true,eq_self] using sort

theorem infer_emitted {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (source : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    (sigs : List LogicRelationDecl) :
    inferRuleSort target sigs (emittedInput (layout l) g.category g.label) =
      .ok (sortedValue (layout l) g.category g.label cod) :=
  infer_emitted_for .value s valid terms source field arrow sigs

/-- The actual public reader contains the pre-typed row and infers the
body's result sort and the continuation type at that row's own grammar. -/
theorem public_entry_sort (exit : Exit) {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (selected : exit.applies s g.label)
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod)) :
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      emittedFor exit (layout l) g.category g.label ∈ repr.rewrites ∧
      ∀ sigs, inferRuleSort repr sigs (emittedFor exit (layout l) g.category g.label) =
        .ok (sortedFor exit (layout l) g.category g.label cod) := by
  obtain ⟨c,repr,em,read,terms,_,inventory⟩ := binding_representation valid empty quiet arity params base located
  exact ⟨c,repr,em,read,represented_member_for exit em inventory valid source field depth regular selected,
    infer_emitted_for exit s valid terms source field arrow⟩

/-- The actual public reader contains the pre-typed row and infers the
body's result sort and the continuation type at that row's own grammar. -/
theorem public_value_sort {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (value : g.label ∈ s.values)
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod)) :
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      emittedInput (layout l) g.category g.label ∈ repr.rewrites ∧
      ∀ sigs, inferRuleSort repr sigs (emittedInput (layout l) g.category g.label) =
        .ok (sortedValue (layout l) g.category g.label cod) :=
  public_entry_sort .value valid empty quiet arity params base located source field depth regular value arrow

#print axioms represented_member
#print axioms public_value_sort
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts
