module

public import Mettapedia.GSLT.Compilation.DerivedEvaluatorReach
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-! # Reference reachability for the ordinary equation-free target

At an admitted place, the compiler's redex typing certificate lifts every
reference step from an object to a sorted step. With no equations or implicit
collection laws, both changes of representative in an object step are
identities. The ordinary endpoint query then covers finite reference paths
under the uniform backend's hypotheses on row sorts and data replies.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ModuleProgram
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv builtinRelationTuples)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext collectionChoiceDeterministic_of_check)
open LanguageDef.SortedRewriting
open LanguageDef.EquationSemantics
open Mettapedia.GSLT.Compilation.Uniform

abbrev RefStep := Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step

theorem no_equation_at {env : RelationEnv} {l : LanguageDef.Source} {bound : List TypeExpr} {ty : TypeExpr}
    (free : l.isEquationFree = true) {x y : Pattern} :
    ¬ SortedEquationContextStep (engineBasePremises env) l bound ty x y := by
  intro h
  cases h with
  | inContext _ _ _ generator =>
    rcases generator with ⟨_,old⟩ | law
    · cases old <;> simp_all [equations_eq_nil_of_isEquationFree free] <;> contradiction
    · exact False.elim (no_derivedInstance_of_isEquationFree free _ _ (derivedInstance_of_sorted law))

private theorem eq_of_object_eq {env : RelationEnv} {l : LanguageDef.Source} {bound : List TypeExpr} {ty : TypeExpr}
    (free : l.isEquationFree = true) {s t : ObjectTerm l bound ty}
    (e : (objectEquations (engineBasePremises env) l bound ty).r s t) : s = t := by
  induction e with
  | rel a b h => exact (no_equation_at free h).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

private theorem paths {env : RelationEnv} {l : LanguageDef.Source} {bound : List TypeExpr} {ty : TypeExpr}
    (free : l.isEquationFree = true)
    (steps : ∀ {s t : Pattern}, OpenPatternWellSorted l FreeTypeContext.empty bound ty s →
      (RefStep env l s t ↔ SortedStep (engineBasePremises env) l FreeTypeContext.empty bound ty s t))
    (s t : ObjectTerm l bound ty) :
    CompiledObjectRunner.ObjectReaches env l bound ty s t ↔ Relation.ReflTransGen (RefStep env l) s.val t.val := by
  constructor
  · rintro ⟨u,walk,last⟩
    obtain rfl := eq_of_object_eq free last
    clear last
    induction walk with
    | refl => exact .refl
    | tail _ moved ih =>
      obtain ⟨lhs,rhs,before,sorted,after⟩ := moved
      obtain rfl := eq_of_object_eq free before
      obtain rfl := eq_of_object_eq free after
      exact ih.tail ((steps (Subtype.property _)).mpr sorted)
  · intro walk
    have lift {u : Pattern} (path : Relation.ReflTransGen (RefStep env l) s.val u) :
        ∃ v : ObjectTerm l bound ty, v.val = u ∧
          Relation.ReflTransGen (objectGSLT (engineBasePremises env) l bound ty).Step s v := by
      induction path with
      | refl => exact ⟨_,rfl,.refl⟩
      | tail _ last ih =>
        obtain ⟨v,rfl,before⟩ := ih
        have sorted := (steps v.property).mp last
        exact ⟨_,rfl,before.tail (objectGSLT_step_of_sortedStep v sorted)⟩
    obtain ⟨v,same,p⟩ := lift walk
    obtain rfl := Subtype.ext same
    exact ⟨v,p,(objectEquations _ _ _ _).iseqv.refl _⟩

/-- This uses the actual qualification of the public output. In particular
the caller supplies no redex-sorting or source/target simulation premise. -/
theorem referenceStep_iff_sorted {pol : LanguageDef.ModuleSource.ApplicationPolicy} {lib : Library}
    {m : LanguageDef.ModuleSource.Module} {ty : TypeExpr} {names : List String} {out : Output ty}
    (compiled : compileAt lib m ty names pol = .ok out)
    (env : RelationEnv) (sortedRows : out.entry.SortedRows env)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    {s t : Pattern} (wellSorted : OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      FreeTypeContext.empty bound ty s) :
    RefStep env out.entry.language.eraseBinderMetadata s t ↔ SortedStep (engineBasePremises env)
      out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound ty s t := by
  have checked := ((compileAt_iff (policy := pol) ..).mp compiled).2.1
  simp only [CompiledGSLT.checks,CompiledGSLT.presentationChecks,CompiledGSLT.sortChecks,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨wf,_⟩,det⟩,aligned⟩,undeclared⟩,_⟩,⟨redexes,_⟩,_⟩ := checked
  have valid := (WellFormedCheck.wellFormed_of_check wf).valid
  have choice : LanguageDef.WellSorted.CollectionChoiceDeterministic out.entry.language.eraseBinderMetadata :=
    collectionChoiceDeterministic_of_check det
  have profile : ReferenceProfile out.entry.language.eraseBinderMetadata := CompiledGSLT.referenceProfile_iff_check.mpr aligned
  have presentation : TypesRedexesAt out.entry.signatures out.entry.language.eraseBinderMetadata
      FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) ty :=
    ⟨_,TypesRedexesCheck.mem_stepSorts _ _,TypesRedexesCheck.typesRedexesOn_of_check redexes⟩
  have rows : ∀ {r : String} {asked answer : List Pattern} {types : List TypeExpr},
      relationArgTypes? out.entry.signatures r asked.length = some types →
      answer ∈ env.tuples r asked → RowSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty types answer :=
    fun sig mem => CompiledGSLT.rowSorted_of_terms (source := out.entry.language) (target := out.entry.language.eraseBinderMetadata) rfl (sortedRows sig mem)
  have builtins : ∀ {r : String} {asked answer : List Pattern} {types : List TypeExpr},
      relationArgTypes? out.entry.signatures r asked.length = some types →
      answer ∈ builtinRelationTuples out.entry.language.eraseBinderMetadata r asked →
        RowSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty types answer :=
    builtinRows_sorted_of_eq_undeclared undeclared
  have evaluator := engineBasePremises_sorted rows builtins
  exact (contextualStep_iff_step env _ profile).symm.trans
    (presentation.step_iff_sortedStep valid choice evaluator legal wellSorted)

/-- This uses the actual qualification of the public output. In particular
the caller supplies no redex-sorting or source/target simulation premise. -/
theorem equationFree_objectReaches_iff {pol : LanguageDef.ModuleSource.ApplicationPolicy} {lib : Library}
    {m : LanguageDef.ModuleSource.Module} {ty : TypeExpr} {names : List String} {out : Output ty}
    (compiled : compileAt lib m ty names pol = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (env : RelationEnv) (sortedRows : out.entry.SortedRows env)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) :
    CompiledObjectRunner.ObjectReaches env out.entry.language.eraseBinderMetadata bound ty s t ↔
      Relation.ReflTransGen (RefStep env out.entry.language.eraseBinderMetadata) s.val t.val := by
  exact paths free (fun wellSorted => referenceStep_iff_sorted compiled env sortedRows bound legal wellSorted) s t

theorem equationFree_reach_exact {pol : LanguageDef.ModuleSource.ApplicationPolicy} {lib : Library}
    {m : LanguageDef.ModuleSource.Module} {ty : TypeExpr} {names : List String} {out : Output ty}
    (compiled : compileAt lib m ty names pol = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (rows : out.entry.SortedRows env) (data : Uniform.QueryPremises.DataRows env out.entry.language)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) :
    ((∃ depth fuel, out.reach env bound s.val t.val fuel depth = .yes) ↔
      Relation.ReflTransGen (RefStep env out.entry.language.eraseBinderMetadata) s.val t.val) ∧
    (∀ fuel depth, out.reach env bound s.val t.val fuel depth = .no →
      ¬ Relation.ReflTransGen (RefStep env out.entry.language.eraseBinderMetadata) s.val t.val) := by
  rw [← equationFree_objectReaches_iff compiled free env rows bound legal]
  exact reach_exact compiled env rows data bound legal s t

end Mettapedia.GSLT.Compilation.ModuleProgram

namespace Mettapedia.GSLT.Compilation.DerivedEvaluator
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open LanguageDef.WellSorted (FreeTypeContext)

theorem equationFree_reaches_iff (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort)) :
    out.Reaches env bound s t ↔ Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) s.val t.val := by
  have original := compiled_target out
  cases b : out.installed.backend with
  | forwardDeclarations => simp only [Output.Reaches,b]
  | uniform =>
    have standard : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,b,Certifies] using original
    have read := ((ModuleProgram.compileAt_iff ..).mp standard).1
    have same := Except.ok.inj (read.symm.trans out.read)
    generalize he : out.target = target at standard same
    obtain ⟨entry,clauses⟩ := target
    dsimp only at same
    subst entry
    simpa only [Output.Reaches,b] using
      ModuleProgram.equationFree_objectReaches_iff standard free env (provider b).1 bound (legal b) s t

theorem equationFree_reach_exact (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort)) :
    ((∃ depth fuel, out.target.reach env bound s.val t.val fuel depth = .yes) ↔
      Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) s.val t.val) ∧
    (∀ fuel depth, out.target.reach env bound s.val t.val fuel depth = .no →
      ¬ Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) s.val t.val) := by
  rw [← equationFree_reaches_iff out env provider free bound legal s t]
  exact reach_exact out env provider bound legal s t

end Mettapedia.GSLT.Compilation.DerivedEvaluator
