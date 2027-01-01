module

public import Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
public import Mettapedia.GSLT.Compilation.EvaluationReadTraversal

/-! # Reading first-order evaluator rows from module declarations

The statement starts at the declarations stored by the module interpreter.
Projection, algebra extraction and bare-collection unwrapping preserve
first-order rewrite rows; representation, sort inference and binding
installation then preserve their operational fields.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open CoreReduction
open LanguageDef.ModuleSource
open Administration (operationalRow rawRows)
open Control.AuthoredEvaluation (Machine)

private theorem unwrap_first (bare : List (String × CollType)) {p : Pattern} (ordinary : FirstOrder p) :
    unwrap bare p = p := by
  induction ordinary with
  | metavariable x => rfl
  | constructor h xs children ih =>
    have inner := List.map_eq_self_iff.mpr ih
    rw [unwrap,unwrapList_eq_map,inner]
    cases bare.lookup h with
    | none => rfl
    | some k =>
      cases xs with
      | nil => rfl
      | cons t ts =>
        have first := children t List.mem_cons_self
        cases ts with
        | cons => cases first <;> rfl
        | nil => cases first <;> rfl

private theorem unwrap_spine (l : LanguageDef.Source) (ordinary : FirstOrderRows l) :
    (unwrapLanguage l).rewrites = l.rewrites := by
  apply List.map_eq_self_iff.mpr
  intro r inside
  obtain ⟨emp,a,b⟩ := ordinary r inside
  have restore : {r with premises := []} = r := by rw [←emp]
  simp [unwrapRule,emp,unwrap_first _ a,unwrap_first _ b,restore]

private theorem algebra_step (l : LanguageDef.Source) (labels : List String) (cur : LanguageDef.Source) (g : GrammarRule) :
    (extractAlgebra l labels cur g).rewrites = cur.rewrites ∧
      (extractAlgebra l labels cur g).terms.map GrammarRule.params = cur.terms.map GrammarRule.params := by
  unfold extractAlgebra
  split
  · exact ⟨rfl,rfl⟩
  · split
    · split
      · refine ⟨rfl,?_⟩
        rw [List.map_map]
        apply List.map_congr_left
        intro row _
        simp only [Function.comp_apply]; split <;> rfl
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

private theorem algebra_spine (l : LanguageDef.Source) (binary : List String) (cur : LanguageDef.Source) (terms : List GrammarRule) :
    let out := terms.foldl (extractAlgebra l binary) cur
    out.rewrites = cur.rewrites ∧ out.terms.map GrammarRule.params = cur.terms.map GrammarRule.params := by
  induction terms generalizing cur with
  | nil => exact ⟨rfl,rfl⟩
  | cons g rest ih =>
    have later := ih (extractAlgebra l binary cur g)
    have one := algebra_step l binary cur g
    exact ⟨later.1.trans one.1,later.2.trans one.2⟩

private theorem base_of_params {l k : LanguageDef.Source} (base : BaseGrammar l)
    (same : k.terms.map GrammarRule.params = l.terms.map GrammarRule.params) : BaseGrammar k := by
  intro g inside
  have listed : g.params ∈ l.terms.map GrammarRule.params := same ▸ List.mem_map_of_mem (f := GrammarRule.params) inside
  obtain ⟨old,mem,args⟩ := List.mem_map.mp listed
  exact args ▸ base old mem

private theorem projected (name : String) (v : Value) (base : BaseGrammar (flattenRaw name v)) :
    BaseGrammar (presentationGrammar name v) ∧ (presentationGrammar name v).rewrites = (flattenRaw name v).rewrites := by
  unfold presentationGrammar
  split
  · exact ⟨base,rfl⟩
  · refine ⟨?_,rfl⟩
    intro g inLang
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp inLang
    intro param inArgs
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp inArgs
    obtain ⟨nm,ty,rfl⟩ := base orig mem p member
    exact ⟨nm,_,rfl⟩

private theorem retained (l : LanguageDef.Source) (binary : List String) :
    (retainSharedCollectionLabels l binary).terms.map GrammarRule.params = l.terms.map GrammarRule.params := by
  unfold retainSharedCollectionLabels
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply]
  split
  · rfl
  · split <;> rfl

/-- Both the ordinary parameter condition and exact rewrite bodies survive
flattening, even when the value contains lexical or algebra directives. -/
theorem flatten_first_order (name : String) (v : Value) (base : BaseGrammar (flattenRaw name v))
    (ordinary : FirstOrderRows (flattenRaw name v)) :
    BaseGrammar (flatten name v) ∧ (flatten name v).rewrites = (flattenRaw name v).rewrites := by
  let binary := binaryCollectionLabels v
  let p := presentationGrammar name v
  let k := retainSharedCollectionLabels p binary
  let bare := keepDeclaredBare v.declaredBare k
  let alg := declareAlgebras bare binary
  have projected' := projected name v base
  have kBase : BaseGrammar k := base_of_params projected'.1 (retained p binary)
  have keep : bare.terms.map GrammarRule.params = k.terms.map GrammarRule.params := by
    change (k.terms.map _).map GrammarRule.params = _
    rw [List.map_map]
    apply List.map_congr_left
    intro g _; simp only [Function.comp_apply]; split <;> rfl
  have bareBase : BaseGrammar bare := base_of_params kBase keep
  have algInfo := algebra_spine bare binary bare bare.terms
  have algBase : BaseGrammar alg := base_of_params bareBase algInfo.2
  have rules : alg.rewrites = (flattenRaw name v).rewrites := algInfo.1.trans projected'.2
  have fo : FirstOrderRows alg := by
    intro r mem
    exact ordinary r (rules ▸ mem)
  exact ⟨algBase,(unwrap_spine alg fo).trans rules⟩

private theorem algebra_no_laws (language : LanguageDef.Source) (labels : List String) (gs : List GrammarRule)
    (current : LanguageDef.Source) (empty : current.equations = []) :
    (gs.foldl (extractAlgebra language labels) current).equations = [] := by
  induction gs generalizing current with
  | nil => exact empty
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold extractAlgebra
    split
    · exact empty
    · split
      · split
        · exact by simp [empty]
        · exact empty
      · exact empty

private theorem represented_no_laws (name : String) (v : Value)
    (empty : (flattenRaw name v).equations = []) : (represent name v).equations = [] := by
  have grammar : (presentationGrammar name v).equations = [] := by
    unfold presentationGrammar
    split <;> exact empty
  let labels := binaryCollectionLabels v
  let base := keepDeclaredBare v.declaredBare (retainSharedCollectionLabels (presentationGrammar name v) labels)
  have old := algebra_no_laws base labels base.terms base grammar
  have present : (presented name v).equations = [] := old
  simp [represent,normalizeSyntax,flatten,unwrapLanguage,CollectionLiteralKinds.rekindLanguage,
    explicitSubstLanguage,bindNamesLanguage,etaLongLanguage,canonicalGrammar,present]

/-- Raw declarations supplied by the actual module interpreter suffice to
establish the complete operational rewrite inventory of its public reader. -/
theorem read_first_order {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy}
    {flat : LanguageDef.Source} {entry : ModuleProgram.Entry}
    (raw : (withEntry lib src (fun name v => .ok (flattenRaw name v)) policy).toOption = some flat)
    (base : BaseGrammar flat) (ordinary : FirstOrderRows flat)
    (empty : flat.equations = []) (scopes : ∀ r ∈ flat.rewrites, ContextualApplications.Resolved r)
    (read : ModuleProgram.read lib src policy = .ok entry) :
    entry.language.eraseBinderMetadata.rewrites.map operationalRow = flat.rewrites.map operationalRow := by
  obtain ⟨path,args,name,v,_,_,entryAt,applied,arity,_,_,_,_⟩ := ModuleProgram.binding_evidence read
  have data : flattenRaw name v = flat := by
    simpa [withEntry,entryAt,applied,bind,Except.bind,Except.toOption] using raw
  subst flat
  obtain ⟨base',flatRules⟩ := flatten_first_order name v base ordinary
  have fo : FirstOrderRows (flatten name v) := fun r mem => ordinary r (flatRules ▸ mem)
  have repr := represented_eq_flatten name v base' fo
  have staged : (withEntry lib src CheckedViews.rows policy).toOption = some (represent name v) := by
    simp [withEntry,entryAt,applied,CheckedViews.rows,arity,bind,Except.bind,Except.toOption]
  have known : (represent name v).rewrites.all CheckedBindingRead.alreadySpecified = true := by
    rw [repr]; exact specified_of_first_order base' fo
  have resolved := ContextualApplications.quiet (represented_no_laws name v empty)
    (by rw [repr,flatRules]; exact fun r mem => (ordinary r mem).1)
    (by rw [repr,flatRules]; exact fun r mem => (scopes r mem).fixed (ordinary r mem).1)
  exact (module_reader_preserves staged resolved known read).trans (congrArg (List.map operationalRow) (repr.trans flatRules))

/-- The outstanding source-origin comparison is on the raw entries of the
module evaluator, before *any* of its grammar or rule transformations. -/
theorem read_checks_of_entries {m : Machine} {c : Code} (em : emit m = .ok c) (src : OrdinarySource m.language)
    {root : String} (decl : root ∈ m.language.typeNames) {flat : LanguageDef.Source} {entry : ModuleProgram.Entry}
    (raw : (withEntry [] c.module_ (fun name v => .ok (flattenRaw name v))).toOption = some flat)
    (base : BaseGrammar flat) (ordinary : FirstOrderRows flat) (empty : flat.equations = [])
    (origin : flat.rewrites = rawRows c)
    (read : ModuleProgram.read [] c.module_ = .ok entry) :
    SortedExecution.check m c.layout entry.language.eraseBinderMetadata root = true := by
  have scopes : ∀ r ∈ flat.rewrites, ContextualApplications.Resolved r := by
    rw [origin,emitted_rows em]
    exact src.scopes.instructions m.spec
  have rows := (read_first_order raw base ordinary empty scopes read).trans (congrArg (List.map operationalRow) origin)
  exact (check_respects_operational_rows (b := {m.language with «rewrites» := rawRows c}) rows m c.layout root).trans
    (raw_checks src em root decl)

#print axioms read_first_order
#print axioms read_checks_of_entries
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
