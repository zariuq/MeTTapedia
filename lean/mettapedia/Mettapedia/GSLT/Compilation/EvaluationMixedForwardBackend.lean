module

public import Mettapedia.Data.List.OptionMapM
public import Mettapedia.GSLT.Compilation.EvaluationContractionDirections
public import Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingValidation
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceBackend

/-! # Public forward execution from a directional mixed-binding evaluator

The authored source decides both admission and whether a guest rewrite
uses a genuine declared permutation. The target instruction table is obtained
from the actual emitter and reader. A completed negative excludes every
finite reference path from the well-sorted input.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Control.AuthoredEvaluation (Machine)
open LanguageDef.ModuleSource
open CoreReduction (withRows)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open SourceInventory
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.DeclaredRewriteRules (compileAt? reach_exact)
open Mettapedia.Data.List (option_mapM_getElem? option_mapM_origin)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

private theorem component {m : Machine} (covered : MixedSource m.language m.spec)
    (source : ∀ r ∈ m.language.rewrites, DirectionalRow r) {c : Code} (em : emit m = .ok c)
    {r q : RewriteRule} (inRows : r ∈ rows m.language m.spec false)
    (read : readInstruction? m.language m.spec r = some q) : DirectionalRow q := by
  let l := m.language
  let s := m.spec
  have params (g : GrammarRule) (mem : g ∈ l.terms) := parameter_of_constructor (covered.constructors g mem)
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at inRows
  rcases inRows with (ctl | halt) | wrap
  · obtain ⟨g,found,member⟩ := List.mem_flatMap.mp ctl
    obtain ⟨out,got,_,good⟩ := control_direction em params found (covered.regular g found) (covered.constructors g found) member
    exact Option.some.inj (got.symm.trans read) ▸ good
  · obtain ⟨ty,decl,rfl⟩ := List.mem_map.mp halt
    exact Option.some.inj ((halt_read m.admitted.valid decl).symm.trans read) ▸ halt_direction _ _
  · obtain ⟨⟨old,i⟩,at_,member⟩ := List.mem_flatMap.mp wrap
    have mem := List.fst_mem_of_mem_zipIdx at_
    obtain ⟨sort,selected,rfl⟩ := List.mem_map.mp member
    obtain ⟨ty,choice,which⟩ := List.mem_filterMap.mp selected
    cases ty <;> cases which
    have prepared := premise_free_contraction s m.admitted.valid params covered.regular (covered.quiet old mem)
      (covered.rules old mem) i sort choice
    exact Option.some.inj (prepared.symm.trans read) ▸ contraction_direction _ _ _ _ (source old mem)

private theorem genuine_read {m : Machine} (covered : MixedSource m.language m.spec)
    (genuine : ∃ r ∈ m.language.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false)
    {rs : List RewriteRule}
    (mapped : (rows m.language m.spec false).mapM (readInstruction? m.language m.spec) = some rs) :
    ∃ r ∈ rs, r.bindings.isSome = true ∧ readsByCapture r = false := by
  let l := m.language
  let s := m.spec
  let n := layout l
  obtain ⟨r,mem,declared,different⟩ := genuine
  obtain ⟨d,given⟩ : ∃ d, r.bindings = some d := Option.isSome_iff_exists.mp declared
  obtain ⟨idx,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨root,side⟩ := covered.located r mem
  have home : .base root ∈ WellFormedCheck.ruleSorts l r := by
    apply List.mem_eraseDups.mpr
    exact List.mem_append.mpr side
  let w := contractionRule n r idx root (n.wrapperName r)
  have old : (r,idx) ∈ l.rewrites.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr at_
  have inside : w ∈ rows l s false := by
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_flatMap.mpr
    refine ⟨(r,idx),old,List.mem_map.mpr ⟨root,?_,rfl⟩⟩
    exact List.mem_filterMap.mpr ⟨.base root,home,rfl⟩
  have params (g : GrammarRule) (mem : g ∈ l.terms) := parameter_of_constructor (covered.constructors g mem)
  have emitted := premise_free_contraction s m.admitted.valid params covered.regular (covered.quiet r mem)
    (covered.rules r mem) idx root home
  obtain ⟨j,atW⟩ := List.mem_iff_getElem?.mp inside
  have atOut := option_mapM_getElem? _ mapped j
  rw [atW,Option.bind_some,emitted] at atOut
  refine ⟨w,List.mem_of_getElem? atOut.symm,?_,wrapped_noncapture n r d idx root given (covered.quiet r mem) different⟩
  simp [w,contractionRule,given]

/-- The canonical read table contains forward-readable instructions at
every row and retains the original noncapture witness. -/
theorem mixed_forward_table {m : Machine} (covered : MixedSource m.language m.spec)
    (directions : ∀ r ∈ m.language.rewrites, DirectionalRow r)
    (genuine : ∃ r ∈ m.language.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false)
    {c : Code} {e : ModuleProgram.Entry} (em : emit m = .ok c) (read : ModuleProgram.read [] c.module_ = .ok e) :
    let l := e.language.eraseBinderMetadata
    (∀ r ∈ l.rewrites, DirectionalRow r) ∧ (∃ r ∈ l.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false) := by
  let l := m.language
  let s := m.spec
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have params (g : GrammarRule) (mem : g ∈ l.terms) := parameter_of_constructor (covered.constructors g mem)
  obtain ⟨code,emit',table⟩ := rows_of_source m.admitted.valid empty covered.quiet covered.arity params covered.base covered.located
    (readable_scopes covered.regular covered.rules)
  obtain rfl := Except.ok.inj (emit'.symm.trans em)
  rw [read] at table
  obtain ⟨rs,mapped⟩ : ∃ rs, (rows l s false).mapM (readInstruction? l s) = some rs := by
    cases h : (rows l s false).mapM (readInstruction? l s) with
    | none => rw [h] at table; contradiction
    | some rs => exact ⟨_,rfl⟩
  rw [mapped] at table
  obtain ⟨lang,_⟩ := Prod.mk.inj (Option.some.inj table)
  have canon : rs.map RewriteRule.eraseBinderMetadata = rs := by
    apply List.map_eq_self_iff.mpr
    intro q found
    obtain ⟨r,mem,pre⟩ := option_mapM_origin _ _ rs mapped q found
    exact (validated_read_row em covered.quiet params covered.regular covered.constructors covered.rules mem pre).2.1
  have same : e.language.eraseBinderMetadata = withRows (rowPresentation l s) [] rs := by
    rw [lang]
    change {withRows (rowPresentation l s) [] rs with «rewrites» := rs.map RewriteRule.eraseBinderMetadata, «equations» := []} = _
    rw [canon]; rfl
  dsimp only
  rw [same]
  refine ⟨?_,genuine_read covered genuine mapped⟩
  intro q mem
  obtain ⟨r,found,pre⟩ := option_mapM_origin _ _ rs mapped q mem
  exact component covered directions em found pre

/-- This source-only finite check deliberately selects the forward backend
for machines with a genuine declared right-hand side: a rule with a binding
declaration that the capture convention does not read. -/
def mixedForwardCheck (l : LanguageDef.Source) (s : Control.AuthoredEvaluation.Spec) : Bool :=
  mixedSourceCheck l s && l.rewrites.all directionalRowCheck &&
    l.rewrites.any (fun r => r.bindings.isSome && !readsByCapture r)

#print axioms mixed_forward_table
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
