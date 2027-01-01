module

public import Mettapedia.GSLT.Compilation.EvaluationBindingValueDeclaration
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts
import all Mettapedia.GSLT.Compilation.EvaluationArrowValue
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Sort inference for an administrative binding-value row

The unary abstraction slot contributes a body variable at its codomain,
under the domain binder. The continuation is declared by the emitter and
occurs outside the binder. Both controls have the same object and
continuation signature. The public row sorter reconstructs their context
using these source positions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.EquationSortInference
open LanguageDef.SchemaSortInference
open private root_type find_decl complete_reading from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts
open private represented_value params_found from Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
open private canonical extended from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)
open private apart from Mettapedia.GSLT.Compilation.EvaluationArrowValue
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (rawArrowRule)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (continuation)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration (operand)

namespace ValueSorts
open ValueDeclaration (side context row)

/-- The represented input to inference retains the emitter's one written
declaration. The binder's body variable has no written sort annotation. -/
def input (label source target head x k : String) (declared : TypeExpr) :=
  controlRule label [(k,declared)] (side source head x k) (side target head x k)

def positions (x k : String) (domain codomain kont : TypeExpr) : List Occurrence :=
  [⟨x,[domain],codomain⟩,⟨k,[],kont⟩,⟨x,[domain],codomain⟩,⟨k,[],kont⟩]

private theorem names {x k : String} (different : x ≠ k) (label source target head : String) (declared : TypeExpr) :
    (Schema.ofRule (input label source target head x k declared)).variables = [x,k] := by
  simp [Schema.variables,Schema.ofRule,input,side,controlRule,Pattern.freeFvarNames,
    List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,show (k == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm different)]

private theorem read_context {x k : String} (different : x ≠ k) (label source target head : String) (domain codomain kont declared : TypeExpr) :
    readingContext (Schema.ofRule (input label source target head x k declared)) (positions x k domain codomain kont) =
      context x k codomain declared := by
  unfold readingContext
  rw [names different]
  simp [input,controlRule,Schema.ofRule,context,FreeTypeContext.entriesOn,FreeTypeContext.ofList,firstSort,
    positions,Ne.symm different]

private theorem reading {x k : String} (different : x ≠ k) (label source target head : String) (domain codomain kont declared : TypeExpr) :
    checkReading (Schema.ofRule (input label source target head x k declared)) (positions x k domain codomain kont) =
      if declared = kont then .ok (context x k codomain declared) else .error (.illSorted k declared kont) := by
  unfold checkReading
  rw [read_context different,names different]
  by_cases eq : declared = kont <;>
    simp [positions,context,FreeTypeContext.ofList,Ne.symm different,eq]

/-- The lookup is unchanged by the evaluator's generated constructor
extension and by any representation step preserving its grammar. -/
theorem guest_lookup {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (source : g ∈ l.terms) :
    constructorRule? target g.label = some g := by
  apply find_decl (terms ▸ DeclarationKeys.distinct_term_headers l s valid)
  exact terms ▸ original_member source

def controlCtor (n : Layout) (h sort : String) := constructorRow h n.state [baseParam "term" sort,baseParam "kont" (n.kont sort)]

/-- The selected control departs to the return state for a declared value,
or to the reduction state for a nonvalue with no demanded operands. -/
inductive Exit where
  | value | ready
  deriving DecidableEq, Repr

def Exit.target (e : Exit) (n : Layout) (ty : String) : String := match e with
  | .value => n.ret ty
  | .ready => n.reduce ty

def Exit.label (e : Exit) (n : Layout) (head : String) := match e with
  | .value => n.stem ++ "Value_" ++ head
  | .ready => n.stem ++ "Ready_" ++ head

protected theorem control_member (exit : Exit) {l : LanguageDef.Source} (s : Spec) {sort : String} (decl : sort ∈ l.typeNames)
    {h : String} (inside : h ∈ [(layout l).eval sort,exit.target (layout l) sort]) :
    controlCtor (layout l) h sort ∈ (rowPresentation l s).terms := by
  apply fixed_member decl
  rcases List.mem_cons.mp inside with rfl | rest
  · simp [controlCtor,sortCtors]
  · obtain rfl := List.mem_singleton.mp rest; cases exit <;> simp [Exit.target,controlCtor,sortCtors]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueSorts (control_member)

theorem control_lookup_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {sort : String} (decl : sort ∈ l.typeNames)
    {h : String} (inside : h ∈ [(layout l).eval sort,exit.target (layout l) sort]) :
    constructorRule? target h = some (controlCtor (layout l) h sort) :=
  find_decl (terms ▸ DeclarationKeys.distinct_term_headers l s valid) (terms ▸ control_member exit s decl inside)

theorem control_lookup {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {sort : String} (decl : sort ∈ l.typeNames)
    {h : String} (inside : h ∈ [(layout l).eval sort,(layout l).ret sort]) :
    constructorRule? target h = some (controlCtor (layout l) h sort) :=
  control_lookup_for .value s valid terms decl inside

theorem control_root_sorts_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {sort : String} (decl : sort ∈ l.typeNames)
    {h : String} (inside : h ∈ [(layout l).eval sort,exit.target (layout l) sort]) (ctx : List (String × TypeExpr)) (args : List Pattern) :
    rootSorts target ctx (.apply h args) = some [.base (layout l).state] := by
  have original := root_type s valid (control_member exit s decl inside) ctx args
  change rootSorts (rowPresentation l s) ctx (.apply h args) = some [.base (layout l).state] at original
  simpa only [rootSorts,terms] using original

theorem control_root_sorts {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {sort : String} (decl : sort ∈ l.typeNames)
    {h : String} (inside : h ∈ [(layout l).eval sort,(layout l).ret sort]) (ctx : List (String × TypeExpr)) (args : List Pattern) :
    rootSorts target ctx (.apply h args) = some [.base (layout l).state] :=
  control_root_sorts_for .value s valid terms decl inside ctx args

/-- The order, binder context and sort of every occurrence, independent
of both the row's label and its supplied context. -/
theorem side_locations_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (mem : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {h : String} (ctrl : h ∈ [(layout l).eval g.category,exit.target (layout l) g.category]) (x k : String) :
    occurrences target [] (.base (layout l).state) (side h g.label x k) = [⟨x,[dom],cod⟩,⟨k,[],.base ((layout l).kont g.category)⟩] := by
  have simple (nm t : String) : parameterType? (baseParam nm t) = some (.base t) := rfl
  have found := guest_lookup s valid terms mem
  have controls := control_lookup_for exit s valid terms (LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g mem) ctrl
  simp [side,occurrences,controls,found,controlCtor,constructorRow,argumentOccurrences,simple,field,arrow]

theorem side_locations {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (mem : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {h : String} (ctrl : h ∈ [(layout l).eval g.category,(layout l).ret g.category]) (x k : String) :
    occurrences target [] (.base (layout l).state) (side h g.label x k) = [⟨x,[dom],cod⟩,⟨k,[],.base ((layout l).kont g.category)⟩] :=
  side_locations_for .value s valid terms mem field arrow ctrl x k

private theorem unique_read {sig : LanguageDef.Source} {sigs : List LogicRelationDecl} {r : RewriteRule} {ty : TypeExpr}
    (one : ruleCandidates sig r = [ty]) (quiet : r.premises = []) (result : Except SortInferenceError (List (String × TypeExpr)))
    (read : checkReading (Schema.ofRule r) (pairOccurrences sig r.left r.right ty) = result) :
    inferRuleTypeContext sig sigs r = result := by
  have atSort : readingsAt sig (signatureSorts sigs) (Schema.ofRule r) ty = [result] := by
    change ((premisesReadings sig _ (Schema.ofRule r) _ r.premises).map _) = _
    rw [quiet]; exact congrArg List.singleton read
  have tries : attempts sig (signatureSorts sigs) (Schema.ofRule r) [ty] = [result] := by
    simpa only [attempts,List.flatMap_cons,List.flatMap_nil,List.append_nil] using atSort
  unfold inferRuleTypeContext
  rw [one]
  unfold inferTypeContext readings
  rw [tries]
  cases result <;> rfl

/-- The public row sorter, including its precise refusal on a conflicting
written continuation declaration. Relation signatures are unrestricted. -/
theorem infer_input_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule}
    (original : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr}
    (arrow : parameterType? p = some (.arrow dom cod)) {x k : String} (different : x ≠ k)
    (label : String) (declared : TypeExpr) (sigs : List LogicRelationDecl) :
    let n := layout l
    let a := n.eval g.category
    let b := exit.target n g.category
    let kont := TypeExpr.base (n.kont g.category)
    inferRuleSort target sigs (input label a b g.label x k declared) =
      if declared = kont then .ok (row label a b g.label x k cod kont)
      else .error (.ruleSort label (.illSorted k declared kont)) := by
  let n := layout l
  let a := n.eval g.category
  let b := exit.target n g.category
  let kt := TypeExpr.base (n.kont g.category)
  let r := input label a b g.label x k declared
  have gsort := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g original
  have choices : ruleCandidates target r = [.base n.state] := by
    have result := control_root_sorts_for exit s valid terms gsort (h := a) List.mem_cons_self r.typeContext [.apply g.label [.lambda none (.fvar x)],.fvar k]
    change rootSorts target r.typeContext r.left = some [.base n.state] at result
    change ((rootSorts target r.typeContext r.left).getD []).eraseDups = _
    rw [result]; rfl
  have pos : pairOccurrences target r.left r.right (.base n.state) = positions x k dom cod kt :=
    congrArg₂ List.append (side_locations_for exit s valid terms original field arrow (h := a) List.mem_cons_self x k)
      (side_locations_for exit s valid terms original field arrow (h := b) (List.mem_cons_of_mem _ List.mem_cons_self) x k)
  have read := reading different label a b g.label dom cod kt declared
  have final_ := unique_read (sigs := sigs) choices (show r.premises = [] from rfl) _ (pos ▸ read)
  change inferRuleSort target sigs r = if declared = kt then .ok (row label a b g.label x k cod kt) else .error (.ruleSort label (.illSorted k declared kt))
  rw [inferRuleSort,final_]
  by_cases same : declared = kt
  · subst declared; simp only [ite_true,eq_self]; rfl
  · simp only [same,ite_false]; rfl

theorem infer_input {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule}
    (original : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr}
    (arrow : parameterType? p = some (.arrow dom cod)) {x k : String} (different : x ≠ k)
    (label : String) (declared : TypeExpr) (sigs : List LogicRelationDecl) :
    let n := layout l
    let a := n.eval g.category
    let b := n.ret g.category
    let kont := TypeExpr.base (n.kont g.category)
    inferRuleSort target sigs (input label a b g.label x k declared) =
      if declared = kont then .ok (row label a b g.label x k cod kont)
      else .error (.ruleSort label (.illSorted k declared kont)) :=
  infer_input_for .value s valid terms original field arrow different label declared sigs

/-- The canonical grammar consulted by the binding reader has exactly
the represented constructor list under the source parameter discipline. -/
theorem canonical_terms {l target : LanguageDef.Source} (s : Spec) (terms : target.terms = (rowPresentation l s).terms)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) :
    (canonicalGrammar target).terms = (rowPresentation l s).terms := by
  change target.terms.map canonicalGrammarRule = _
  rw [terms]
  exact congrArg LanguageDef.Source.terms (canonical (l := rowPresentation l s) (extended s params))

/-- The second invocation of sort inference in the named binding reader
accepts the completed declarations and returns them in the original order. -/
theorem inferred_context_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (original : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {x k : String} (different : x ≠ k) (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (exit.target n g.category) g.label x k cod (.base (n.kont g.category))
    inferRuleTypeContext target sigs r = .ok r.typeContext := by
  let n := layout l
  let a := n.eval g.category
  let b := exit.target n g.category
  let kt := TypeExpr.base (n.kont g.category)
  let r := row label a b g.label x k cod kt
  have gsort := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g original
  have candidates := control_root_sorts_for exit s valid terms gsort (h := a) List.mem_cons_self r.typeContext [.apply g.label [.lambda none (.fvar x)],.fvar k]
  have one : ruleCandidates target r = [.base n.state] := by
    change ((rootSorts target r.typeContext (.apply a [.apply g.label [.lambda none (.fvar x)],.fvar k])).getD []).eraseDups = _
    rw [candidates]; rfl
  have pos : pairOccurrences target r.left r.right (.base n.state) = positions x k dom cod kt :=
    congrArg₂ List.append (side_locations_for exit s valid terms original field arrow (h := a) List.mem_cons_self x k)
      (side_locations_for exit s valid terms original field arrow (h := b) (List.mem_cons_of_mem _ List.mem_cons_self) x k)
  apply unique_read (sigs := sigs) one rfl
  apply complete_reading
  · have vars : (Schema.ofRule r).variables = [x,k] := names different label a b g.label kt
    intro var mem
    rw [vars] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [r,row,controlRule,context,FreeTypeContext.ofList,Ne.symm different]
    · obtain rfl := List.mem_singleton.mp mem; simp [r,row,controlRule,context,FreeTypeContext.ofList]
  · intro e mem
    rw [pos] at mem
    simp only [positions,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [r,row,controlRule,context,FreeTypeContext.ofList,Ne.symm different]

theorem inferred_context_fixed {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) {g : GrammarRule} (original : g ∈ l.terms)
    {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {x k : String} (different : x ≠ k) (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (n.ret g.category) g.label x k cod (.base (n.kont g.category))
    inferRuleTypeContext target sigs r = .ok r.typeContext :=
  inferred_context_for .value s valid terms original field arrow different label sigs

theorem canonical_inferred_for (exit : Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (original : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr}
    (arrow : parameterType? p = some (.arrow dom cod)) {x k : String} (different : x ≠ k)
    (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (exit.target n g.category) g.label x k cod (.base (n.kont g.category))
    inferRuleTypeContext (canonicalGrammar target) sigs r = .ok r.typeContext :=
  inferred_context_for exit s valid (canonical_terms s terms params) original field arrow different label sigs

theorem canonical_inferred_context {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (original : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) {dom cod : TypeExpr}
    (arrow : parameterType? p = some (.arrow dom cod)) {x k : String} (different : x ≠ k)
    (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (n.ret g.category) g.label x k cod (.base (n.kont g.category))
    inferRuleTypeContext (canonicalGrammar target) sigs r = .ok r.typeContext :=
  canonical_inferred_for .value s valid terms params original field arrow different label sigs

#print axioms infer_input
#print axioms canonical_inferred_context
end ValueSorts
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
