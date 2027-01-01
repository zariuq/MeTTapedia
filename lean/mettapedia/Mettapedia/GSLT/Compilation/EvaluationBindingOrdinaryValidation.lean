module

public import Mettapedia.GSLT.Compilation.EvaluationBindingWrapperValidation
public import Mettapedia.GSLT.Compilation.EvaluationPublicCoverage

/-! # Validation of ordinary administrative rows in a binder-aware grammar

Only the simple constructor being compiled supplies the current operand
types. Other constructors in the very same public signature may bind terms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSortInference
open LanguageDef.SchemaSortInference
open LanguageDef.RewriteValidationCertificate
open SourceInventory
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ref_head no_binders)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (resolved_variables)

private theorem typed_heads {sig : LanguageDef.Source} {x : Pattern} (ordinary : FirstOrder x) :
    ∀ {free : FreeTypeContext} {ty : TypeExpr}, HasType sig free [] x ty → x.constructorRefs ⊆ constructorSignatures sig := by
  induction ordinary with
  | metavariable name => intro free ty _; exact List.nil_subset _
  | constructor h xs children ih =>
    intro free ty typed
    cases typed with
    | @constructor _ g _ inside _ args =>
      intro ref used
      rcases List.mem_cons.mp (ref_head g.label xs used) with head | arg
      · exact head ▸ List.mem_map.mpr ⟨g,inside,by simp [args.length_eq]⟩
      · suffices ∀ {ps}, ArgumentsHaveTypes sig free [] xs ps → Pattern.constructorRefsList xs ⊆ constructorSignatures sig from this args arg
        clear used arg ref children args
        induction xs with
        | nil => intro ps _; exact List.nil_subset _
        | cons x xs rec_ =>
          intro ps typed
          cases typed with
          | cons _ _ head tail =>
            intro z mem
            rcases List.mem_append.mp mem with a | b
            · exact ih x List.mem_cons_self head a
            · exact rec_ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) tail b

protected theorem parameter_names {p : TermParam} {ty : TypeExpr} (got : parameterType? p = some ty) :
    ty.baseNames ⊆ p.typeExpr.baseNames := by
  cases p with
  | simple => cases got; exact fun _ h => h
  | abstractionNamed n x t =>
    cases t with
    | base s => cases got; simp [TermParam.typeExpr,TypeExpr.baseNames]
    | arrow => cases got; exact fun _ h => h
    | _ => contradiction
  | multiAbstractionNamed ns x t =>
    cases t with
    | base s => cases got; simp [TermParam.typeExpr,TypeExpr.baseNames]
    | arrow a b => cases a <;> first | contradiction | (cases got; exact fun _ h => h)
    | _ => contradiction
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_names)

private theorem position_sorts {l : LanguageDef.Source} (valid : l.validate = []) (s : Spec) {x : Pattern} (ordinary : FirstOrder x)
    (Γ : List TypeExpr) : ∀ t : TypeExpr, t.baseNames ⊆ (rowPresentation l s).typeNames →
      ∀ o ∈ occurrences (rowPresentation l s) Γ t x, o.sort.baseNames ⊆ (rowPresentation l s).typeNames := by
  let sig := rowPresentation l s
  induction ordinary with
  | metavariable n =>
    intro t decl o mem; obtain rfl := List.mem_singleton.mp mem; exact decl
  | constructor h xs children ih =>
    intro t _ o mem
    rw [occurrences] at mem
    split at mem
    · rename_i g select
      have inside := List.mem_of_find?_eq_some (show sig.terms.find? _ = some g from select)
      suffices ∀ ps, (∀ p ∈ ps, ∀ {ty}, parameterType? p = some ty → ty.baseNames ⊆ sig.typeNames) →
          ∀ o ∈ argumentOccurrences sig Γ xs ps, o.sort.baseNames ⊆ sig.typeNames from
        this g.params (fun p hp _ pt name bound => parameter_declared valid inside hp (parameter_names pt bound)) o mem
      clear children mem
      induction xs with
      | nil => intro ps; cases ps <;> simp [argumentOccurrences]
      | cons x xs rec_ =>
        intro ps names o mem
        cases ps with
        | nil => cases mem
        | cons p ps =>
          rw [argumentOccurrences] at mem
          rcases List.mem_append.mp mem with head | tail
          · cases expected : parameterType? p with
            | none => rw [expected] at head; cases head
            | some ty => rw [expected] at head; exact ih x List.mem_cons_self ty (names p List.mem_cons_self expected) o head
          · exact rec_ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) ps (fun z hz => names z (List.mem_cons_of_mem _ hz)) o tail
    · cases mem

private theorem original_types {l : LanguageDef.Source} {s : Spec} {g : GrammarRule} (source : g ∈ l.terms)
    (valid : l.validate = []) {r : RewriteRule} {ss : List OperandSlot} (mem : r ∈ controlRules (layout l) s g ss) :
    ∀ e ∈ r.typeContext, e.2.baseNames ⊆ (rowPresentation l s).typeNames := by
  let n := layout l
  let k := register n.forbidden g.params.length "continuation"
  have same : r.typeContext = [(k,TypeExpr.base (n.kont g.category))] := by
    by_cases v : g.label ∈ s.values
    · simp [controlRules,v] at mem; subst r; rfl
    · cases ss with
      | nil => simp [controlRules,v] at mem; subst r; rfl
      | cons a rest =>
        simp only [controlRules,v,↓reduceIte,List.head?_cons,Id.run_pure,List.mem_cons] at mem
        rcases mem with rfl | another
        · rfl
        · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp another; rfl
  intro e member name listed
  obtain rfl := List.mem_singleton.mp (same ▸ member)
  obtain rfl := List.mem_singleton.mp listed
  exact continuation_sort_declared s (LanguageDef.Source.termCategory_mem_of_validate_eq_nil l valid g source)

private theorem at_positions {l : LanguageDef.Source} (valid : l.validate = []) (s : Spec) {ty : TypeExpr} (decl : ty.baseNames ⊆ (rowPresentation l s).typeNames)
    {r : RewriteRule} (a : FirstOrder r.left) (b : FirstOrder r.right)
    (original : ∀ e ∈ r.typeContext, e.2.baseNames ⊆ (rowPresentation l s).typeNames) :
    ∀ e ∈ positionContext (rowPresentation l s) ty r, e.2.baseNames ⊆ (rowPresentation l s).typeNames := by
  intro e mem
  rcases List.mem_append.mp mem with old | new_
  · exact original e old
  · obtain ⟨name,t⟩ := e
    have lookup := ((FreeTypeContext.entriesOn_mem_iff _ _ name t).mp new_).2
    split at lookup
    · contradiction
    · obtain ⟨o,seen,rfl⟩ := Option.map_eq_some_iff.mp lookup
      rcases List.mem_append.mp (List.mem_of_find?_eq_some seen) with left | right
      · exact position_sorts valid s a [] ty decl o left
      · exact position_sorts valid s b [] ty decl o right

protected theorem valid_ordered_row {sig : LanguageDef.Source} {ty : TypeExpr} {r : RewriteRule}
    (unique : (sig.terms.map GrammarRule.label).Nodup) (w : RowWitness sig ty r) (quiet : r.premises = [])
    (a : FirstOrder r.left) (b : FirstOrder r.right) (clean : ∀ x ∈ r.left.freeFvarNames, x ∉ constructorLabels sig)
    {ctx : List (String × TypeExpr)} (sorts : ∀ e ∈ ctx, e.2.baseNames ⊆ sig.typeNames)
    (bound : ∀ e ∈ ctx, e.1 ∈ r.left.freeFvarNames) : sig.validateRewrite {r with typeContext := ctx} = [] := by
  obtain ⟨Ω,_,typed⟩ := w.typable
  have one := (typed.left.forget captureContext_sound).forget
  have two := (typed.right.forget ruleUseContext_sound).forget
  apply validateRewrite_eq_nil unique
  constructor
  · exact sorts
  · simp [quiet]
  · exact typed_heads a one
  · exact typed_heads b two
  · simp [quiet]
  · simpa [quiet,Pattern.isWellScoped] using (And.intro one.isWellScopedAt two.isWellScopedAt)
  · intro x mem
    simp [LanguageDef.Source.patternFvarNames,quiet] at mem
    exact fun _ => clean x (mem.elim id (fun used => w.uses used))
  · simp [quiet,no_binders a,no_binders b]
  · exact fun e mem _ => clean _ (bound e mem)
  · intro x mem
    simp [LanguageDef.Source.patternFvarNames,quiet] at mem ⊢
    exact w.uses mem
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (valid_ordered_row)

theorem ordinary_control_valid {m : Machine} {c : Code} (em : emit m = .ok c) {g : GrammarRule} (source : g ∈ m.language.terms)
    (simple : ∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort)) {r : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    let sig := rowPresentation m.language m.spec
    let ctx := positionContext sig (.base (layout m.language).state) r
    sig.validateRewrite {r with typeContext := ctx} = [] := by
  let sig := rowPresentation m.language m.spec
  let ty := TypeExpr.base (layout m.language).state
  have stated : ty.baseNames ⊆ sig.typeNames := by
    simp [sig,ty,rowPresentation,writtenPresentation,DeclarationKeys.allTypes,LanguageDef.Source.typeNames,TypeDecl.plain,
      List.map_map,Function.comp_def,TypeExpr.baseNames]
  obtain ⟨_,quiet,a,b⟩ := ordinary_controls _ _ _ _ mem
  have witness := control_witness_at em source simple mem
  have hygiene : ∀ x ∈ r.left.freeFvarNames, x ∉ constructorLabels sig := by
    have contained : constructorLabels sig ⊆ (constructors c).map GrammarRule.label := by rw [actual_constructors em]; exact fun _ h => h
    have fixed := InsertionHygiene.control_left_resolves (show emitFor m.language m.spec false = .ok c from em)
      source (constructorLabels sig) contained r mem
    have fresh := resolved_variables (constructorLabels sig) [] a
    rw [fixed] at fresh
    exact fun x seen => fresh x seen (by simp)
  apply valid_ordered_row (DeclarationKeys.distinct_term_headers _ _ m.admitted.valid) witness quiet a b hygiene
    (at_positions m.admitted.valid m.spec stated a b (original_types source m.admitted.valid mem))
  intro e inside
  apply (position_bound sig ty quiet witness.names witness.declared witness.uses).supplied e
  simpa [instanceContext,premiseContext,bodyLocalNames,quiet] using inside

#print axioms ordinary_control_valid
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
