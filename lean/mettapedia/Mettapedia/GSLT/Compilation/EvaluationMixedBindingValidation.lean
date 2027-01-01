module

public import Mettapedia.GSLT.Compilation.EvaluationBindingUnaryValidation

/-! # Structural validity of the public mixed-source evaluator

Every checked instruction from the source inventory has canonical metadata
and validates in the generated grammar. The actual public reader preserves
all row names and positions, so the complete installed entry validates.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Machine)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.SchemaSortInference
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (static_valid)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (unary_control_read)

private theorem fixed_plain (r : RewriteRule) (quiet : r.premises = []) (a : Match.binderFree r.left = true)
    (b : Match.binderFree r.right = true) : r.eraseBinderMetadata = r := by
  have restore : {r with premises := []} = r := by rw [←quiet]
  simp [RewriteRule.eraseBinderMetadata,quiet,Pattern.eraseBinderMetadata_of_binderFree a,Pattern.eraseBinderMetadata_of_binderFree b,restore]

private theorem read_name {l : LanguageDef.Source} {s : Control.AuthoredEvaluation.Spec} {r q : RewriteRule}
    (read : readInstruction? l s r = some q) : q.name = r.name := by
  let sig := rowPresentation l s
  let represented := representRow sig r
  change (do let t ← (inferRuleSort sig [] represented).toOption; (CheckedBindingRead.rewrite [] (canonicalGrammar sig) t).toOption) =
    some q at read
  cases h : inferRuleTypeContext sig [] represented with
  | error bad => simp [inferRuleSort,h,Except.toOption] at read
  | ok ctx =>
    let t := {represented with typeContext := ctx}
    have hs : inferRuleSort sig [] represented = .ok t := by simp [inferRuleSort,h,t]
    cases hd : CheckedBindingRead.declaration .rewrite [] (canonicalGrammar sig) t with
    | error err => simp [hs,CheckedBindingRead.rewrite,hd,Except.toOption,bind,Except.bind] at read
    | ok d =>
      have eq : {t with bindings := d} = q := by
        simpa [hs,CheckedBindingRead.rewrite,hd,Except.toOption,bind,Except.bind,pure,Except.pure] using read
      exact (congrArg RewriteRule.name eq).symm

private theorem control_valid {m : Machine} {c : Code} (em : emit m = .ok c)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p) {g : GrammarRule} (source : g ∈ m.language.terms)
    (regular : g.label ≠ Pattern.evalHead) (covered : ReadableConstructor g) {r q : RewriteRule}
    (mem : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g))
    (read : readInstruction? m.language m.spec r = some q) :
    q.eraseBinderMetadata = q ∧ (rowPresentation m.language m.spec).validateRewrite q = [] := by
  let l := m.language
  let n := layout l
  let sig := rowPresentation l m.spec
  have base := ((emitFor_coverage m.language m.spec false).mp ⟨c,em⟩).1
  rcases covered with simple | ⟨p,dom,cod,field,depth,arrow⟩
  · have repr := represent_local_control em source simple mem
    have sortRead := infer_local_control em params source simple mem
    obtain ⟨bd,qs,lhs,rhs⟩ := ordinary_controls _ _ _ _ mem
    let ctx := positionContext sig (.base n.state) r
    let t := {r with typeContext := ctx}
    have exactRead : readInstruction? l m.spec r = some t := by
      unfold readInstruction? Reader.readRule? inferRuleSort
      rw [repr,sortRead]
      exact congrArg Except.toOption (ordinary_binding_read _ r bd qs lhs.binderFree rhs.binderFree _)
    obtain rfl : q = t := Option.some.inj (read.symm.trans exactRead)
    exact ⟨fixed_plain t qs lhs.binderFree rhs.binderFree,ordinary_control_valid em source simple mem⟩
  · have exitResult (exit : ValueSorts.Exit) (applies : exit.applies m.spec g.label) :
        q.eraseBinderMetadata = q ∧ sig.validateRewrite q = [] := by
      have actual := unary_control_read exit m.admitted.valid params base source field depth regular applies arrow mem
      obtain rfl := Option.some.inj (read.symm.trans actual)
      exact ⟨rfl,unary_row_valid exit em source field arrow⟩
    by_cases v : g.label ∈ m.spec.values
    · exact exitResult .value v
    · exact exitResult .ready v

theorem validated_read_row {m : Machine} {c : Code} (em : emit m = .ok c)
    (quiet : ∀ r ∈ m.language.rewrites, r.premises = [])
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ m.language.terms, g.label ≠ Pattern.evalHead)
    (constructors : ∀ g ∈ m.language.terms, ReadableConstructor g)
    (rules : ∀ r ∈ m.language.rewrites, ReadableRule m.language r) {r q : RewriteRule}
    (member : r ∈ rows m.language m.spec false) (read : readInstruction? m.language m.spec r = some q) :
    q.name = r.name ∧ q.eraseBinderMetadata = q ∧ (rowPresentation m.language m.spec).validateRewrite q = [] := by
  refine ⟨read_name read,?_⟩
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | halt) | wrap
  · obtain ⟨g,source,ins⟩ := List.mem_flatMap.mp control
    exact control_valid em params source (regular g source) (constructors g source) ins read
  · obtain ⟨t,decl,rfl⟩ := List.mem_map.mp halt
    obtain rfl := Option.some.inj (read.symm.trans (halt_read m.admitted.valid decl))
    exact ⟨rfl,halt_valid em decl⟩
  · obtain ⟨⟨old,i⟩,atRule,one⟩ := List.mem_flatMap.mp wrap
    have source := List.fst_mem_of_mem_zipIdx atRule
    have guest := rules old source
    obtain ⟨t,slot,rfl⟩ := List.mem_map.mp one
    obtain ⟨ty,choice,which⟩ := List.mem_filterMap.mp slot
    cases ty <;> cases which
    obtain rfl := Option.some.inj (read.symm.trans (premise_free_contraction m.spec m.admitted.valid params regular (quiet old source) guest i t choice))
    have given : CheckedBindingRead.alreadySpecified old = true := by
      rcases guest.binding with ⟨none,lf,rf⟩ | ⟨d,decl,_,_,canonical⟩
      · simp [CheckedBindingRead.alreadySpecified,fixed_plain old (quiet old source) lf rf,lf,rf,quiet old source]
      · simp [CheckedBindingRead.alreadySpecified,canonical,decl]
    exact ⟨CheckedBindingRead.erase_eq_of_specified (specified_contraction _ _ _ _ given),
      wrapped_validation em source (quiet old source) i t (guest.roots t choice).1⟩

private theorem mapM_pairs {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (read : xs.mapM f = some ys) : List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => obtain rfl := Option.some.inj read; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨y,here,tail,rest,rfl⟩ := read
    exact .cons here (ih tail rest)

private theorem list_fields {sig : LanguageDef.Source} {xs ys : List RewriteRule} {R : RewriteRule → RewriteRule → Prop}
    (paired : List.Forall₂ R xs ys)
    (each : ∀ x ∈ xs, ∀ y, R x y → y.name = x.name ∧ y.eraseBinderMetadata = y ∧ sig.validateRewrite y = []) :
    ys.map RewriteRule.name = xs.map RewriteRule.name ∧ ys.map RewriteRule.eraseBinderMetadata = ys ∧
      ∀ y ∈ ys, sig.validateRewrite y = [] := by
  induction paired with
  | nil => exact ⟨rfl,rfl,fun _ h => nomatch h⟩
  | @cons x y xs ys h _ ih =>
    obtain ⟨name,erase,valid⟩ := each x List.mem_cons_self y h
    obtain ⟨names,erases,rest⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    exact ⟨by simp [name,names],by simp [erase,erases],fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ valid) (rest q)⟩

/-- Under the same source hypotheses as the total mixed public reader, the
canonical language of its actual entry passes the structural validator.
There is no check or qualification premise on the generated program. -/
theorem mixed_entry_valid {m : Machine} (quiet : ∀ r ∈ m.language.rewrites, r.premises = [])
    (arity : BinderArity.first? m.language = none)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    (base : BaseSlots m) (located : LocatedRoots m)
    (regular : ∀ g ∈ m.language.terms, g.label ≠ Pattern.evalHead)
    (constructors : ∀ g ∈ m.language.terms, ReadableConstructor g)
    (rules : ∀ r ∈ m.language.rewrites, ReadableRule m.language r)
    {c : Code} {e : ModuleProgram.Entry} (em : emit m = .ok c) (read : ModuleProgram.read [] c.module_ = .ok e) :
    e.language.eraseBinderMetadata.validate = [] := by
  let l := m.language
  let sig := rowPresentation l m.spec
  have valid := m.admitted.valid
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have scopes : SourceInventory.ResolvedSource l := ⟨regular, fun r mem => by
    rcases (rules r mem).binding with ⟨bare, _, _⟩ | ⟨d, dec, ok, _, _⟩
    · exact .implicit bare ((rules r mem).left.unapplied regular) ((rules r mem).right.unapplied regular)
    · exact .declared dec ok⟩
  obtain ⟨c',em',table⟩ := rows_of_source valid empty quiet arity params base located scopes
  obtain rfl := Except.ok.inj (em'.symm.trans em)
  rw [read] at table
  cases listed : (rows l m.spec false).mapM (readInstruction? l m.spec) with
  | none => rw [listed] at table; contradiction
  | some rs =>
    rw [listed] at table
    obtain ⟨language,_⟩ := Prod.mk.inj (Option.some.inj table)
    have pair := mapM_pairs _ _ _ listed
    have info := list_fields (sig := sig) pair (fun old mem q reads => validated_read_row em quiet params regular constructors rules mem reads)
    obtain ⟨names,canonical,all⟩ := info
    have raw : e.language.eraseBinderMetadata = withRows sig [] rs := by
      rw [language]
      change {withRows sig [] rs with «rewrites» := rs.map RewriteRule.eraseBinderMetadata, «equations» := []} = _
      rw [canonical]; rfl
    rw [raw]
    let target := withRows sig [] rs
    have signature := static_valid m.spec valid
    apply LanguageDef.Source.validate_eq_nil_of_rows target
      (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil (withRows sig [] []) signature) (DeclarationKeys.distinct_term_headers _ _ valid)
      List.nodup_nil (names ▸ DeclarationKeys.distinct_rewrite_headers _ _ valid)
    · exact fun g mem => valid_constructor valid mem
    · exact fun _ h => nomatch h
    · exact all

theorem always_valid_mixed {m : Machine} (quiet : ∀ r ∈ m.language.rewrites, r.premises = [])
    (arity : BinderArity.first? m.language = none)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    (base : BaseSlots m) (located : LocatedRoots m)
    (regular : ∀ g ∈ m.language.terms, g.label ≠ Pattern.evalHead)
    (constructors : ∀ g ∈ m.language.terms, ReadableConstructor g)
    (rules : ∀ r ∈ m.language.rewrites, ReadableRule m.language r) :
    ∃ c e, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧ e.language.eraseBinderMetadata.validate = [] := by
  obtain ⟨c,e,em,read⟩ := always_reads_mixed quiet arity params base located regular constructors rules
  exact ⟨c,e,em,read,mixed_entry_valid quiet arity params base located regular constructors rules em read⟩

#print axioms always_valid_mixed
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
