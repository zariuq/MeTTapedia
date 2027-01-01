module

public import Mettapedia.GSLT.Compilation.EvaluationFormationSignature
public import Mettapedia.GSLT.Compilation.EvaluationBindingValueCore
public import Mettapedia.GSLT.Compilation.EvaluationBindingValueInventory
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadQualification
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRepresentation

/-! # Binding installation from the guest signature

For a declared unary abstraction constructor, all the sort and occurrence
evidence required by the named-row reader follows from the generated
signature. Its proof works on the grammar actually passed to installation
after sort inference.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.WellSorted (parameterType?)
open ValueDeclaration (side context row)
open ValueSorts (control_lookup guest_lookup canonical_terms control_root_sorts canonical_inferred_context)
open private read_static_fields from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadQualification
open private ordinary_control from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRepresentation

private theorem domain_names {p : TermParam} (simple : BindingParameter p) {dom cod : TypeExpr}
    (arrow : parameterType? p = some (.arrow dom cod)) : dom.baseNames ⊆ p.typeExpr.baseNames := by
  cases p with
  | simple n ty => obtain rfl := Option.some.inj arrow; exact List.subset_append_left ..
  | abstractionNamed n body ty =>
    cases ty with
    | base sort => cases arrow; exact fun _ mem => mem
    | arrow a b => cases arrow; exact List.subset_append_left ..
    | multiBinder | collection => contradiction
  | multiAbstractionNamed => contradiction

theorem install_for (exit : ValueSorts.Exit) {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) (types : target.types = (rowPresentation l s).types)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (original : g ∈ l.terms) (user : g.label ≠ Pattern.evalHead) {p : TermParam} (field : g.params = [p])
    (depth : slotDepth p = 1) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {x k : String} (different : x ≠ k) (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (exit.target n g.category) g.label x k cod (.base (n.kont g.category))
    CheckedBindingRead.rewrite sigs (canonicalGrammar target) r = .ok r := by
  let n := layout l
  let grammar := canonicalGrammar target
  have ts := canonical_terms s terms params
  have decl := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g original
  have here : p ∈ g.params := field ▸ List.mem_cons_self
  have domainDeclared (v : String) (hv : v ∈ dom.baseNames) : v ∈ grammar.typeNames := by
    change v ∈ target.types.map TypeDecl.name
    rw [types]
    exact parameter_declared (s := s) valid (original_member original) here (domain_names (params _ original _ here) arrow hv)
  have readL := ValueSorts.control_lookup_for exit s valid ts decl (h := n.eval g.category) List.mem_cons_self
  have readR := ValueSorts.control_lookup_for exit s valid ts decl (h := exit.target n g.category) (List.mem_cons_of_mem _ List.mem_cons_self)
  have readG := guest_lookup s valid ts original
  have root := ValueSorts.control_root_sorts_for exit s valid ts decl (h := n.eval g.category) List.mem_cons_self (context x k cod (.base (n.kont g.category)))
    [.apply g.label [.lambda none (.fvar x)],.fvar k]
  have evalHead : n.eval g.category ≠ Pattern.evalHead := ordinary_control _ (by simp [Layout.eval,String.toList_append])
  have retHead : exit.target n g.category ≠ Pattern.evalHead := by
    cases exit <;> apply ordinary_control <;> simp [ValueSorts.Exit.target,Layout.ret,Layout.reduce,String.toList_append]
  exact ValueDeclaration.checked_binding sigs label _ _ g.label x k g.category (n.kont g.category) n.state different
    evalHead retHead user readL readR readG rfl rfl field depth arrow root
    (ValueSorts.canonical_inferred_for exit s valid terms params original field arrow different label sigs) domainDeclared

theorem install_value {l target : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (terms : target.terms = (rowPresentation l s).terms) (types : target.types = (rowPresentation l s).types)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (original : g ∈ l.terms) (user : g.label ≠ Pattern.evalHead) {p : TermParam} (field : g.params = [p])
    (depth : slotDepth p = 1) {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod))
    {x k : String} (different : x ≠ k) (label : String) (sigs : List LogicRelationDecl) :
    let n := layout l
    let r := row label (n.eval g.category) (n.ret g.category) g.label x k cod (.base (n.kont g.category))
    CheckedBindingRead.rewrite sigs (canonicalGrammar target) r = .ok r :=
  install_for .value s valid terms types params original user field depth arrow different label sigs

/-- The actual emitted value rule survives representation, gains its body
sort from the reader and passes binding installation in any remaining
table with the same generated signature. Its contraction returns the
original anonymous body and continuation, including open ones. -/
theorem qualified_emitted_value {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (value : g.label ∈ s.values)
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod)) :
    let n := layout l
    let r := ValueSorts.emittedInput n g.category g.label
    let typed := ValueSorts.sortedValue n g.category g.label cod
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      r ∈ repr.rewrites ∧ (∀ sigs, inferRuleSort repr sigs r = .ok typed) ∧
      (∀ rs sigs, CheckedBindingRead.rewrite sigs (canonicalGrammar {repr with «rewrites» := rs}) typed = .ok typed) ∧
      ∀ body k candidate, Administration.Fires typed (.apply (n.eval g.category) [.apply g.label [.lambda none body],k]) candidate ↔
        candidate = .apply (n.ret g.category) [.apply g.label [.lambda none body],k] := by
  obtain ⟨c,repr,em,read,terms,_,inventory⟩ := binding_representation valid empty quiet arity params base located
  obtain ⟨_,types⟩ := read_static_fields valid empty quiet params em read
  let n := layout l
  have different := Ne.symm (Administration.register_separate n.forbidden (0 : Fin 1))
  refine ⟨c,repr,em,read,ValueSorts.represented_member em inventory valid source field depth regular value,
    ValueSorts.infer_emitted s valid terms source field arrow,?_,?_⟩
  · intro rs sigs
    exact install_value (target := {repr with «rewrites» := rs}) s valid terms types params source regular field depth arrow
      different _ sigs
  · intro body k candidate
    rw [←Administration.fires_ignores_context (ValueSorts.sortedValue n g.category g.label cod)]
    exact Administration.arrow_value_fires_iff n g.category g.label body k candidate

/-- The nonvalue case has the same typed transport of the open body. The
outer control state selects reduction instead of returning a value. -/
theorem qualified_emitted_for (exit : ValueSorts.Exit) {l : LanguageDef.Source} {s : Spec} (valid : l.validate = [])
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    {g : GrammarRule} (source : g ∈ l.terms) {p : TermParam} (field : g.params = [p]) (depth : slotDepth p = 1)
    (regular : g.label ≠ Pattern.evalHead) (selected : exit.applies s g.label)
    {dom cod : TypeExpr} (arrow : parameterType? p = some (.arrow dom cod)) :
    let n := layout l
    let r := ValueSorts.emittedFor exit n g.category g.label
    let typed := ValueSorts.sortedFor exit n g.category g.label cod
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      r ∈ repr.rewrites ∧ (∀ sigs, inferRuleSort repr sigs r = .ok typed) ∧
      (∀ rs sigs, CheckedBindingRead.rewrite sigs (canonicalGrammar {repr with «rewrites» := rs}) typed = .ok typed) := by
  obtain ⟨c,repr,em,read,terms,_,inventory⟩ := binding_representation valid empty quiet arity params base located
  obtain ⟨_,types⟩ := read_static_fields valid empty quiet params em read
  let n := layout l
  have different := Ne.symm (Administration.register_separate n.forbidden (0 : Fin 1))
  refine ⟨c,repr,em,read,ValueSorts.represented_member_for exit em inventory valid source field depth regular selected,
    ValueSorts.infer_emitted_for exit s valid terms source field arrow,?_⟩
  intro rs sigs
  exact install_for exit (target := {repr with «rewrites» := rs}) s valid terms types params source regular field depth arrow different _ sigs

#print axioms qualified_emitted_for
#print axioms qualified_emitted_value
#print axioms install_value
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
