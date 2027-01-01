module

public import Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
public import Mettapedia.GSLT.Compilation.ModuleReachability

/-! # Reachability under forward declared rewrites

Every intermediate installed move from a place stays at that place and decodes
to a forward source step. Starting with data, the converse holds along an
entire finite reference path because declared renamings preserve data.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Clause Moves)
open DemandRules (premiseRelations)
open OrderedMatching (isData)
open EquationRules (moves placeRow moveRelation)

private theorem path_decodes {language : LanguageDef.Source} {env : RelationEnv} {program : List Clause}
    (accepted : compile? language = some program) (bound : List TypeExpr) (type : TypeExpr)
    {s : Pattern} {wire : Expr} (path : Relation.ReflTransGen (Moves (premiseRelations env language)
      program moves) (placeRow bound type s) wire) :
    ∃ t, wire = placeRow bound type t ∧ Relation.ReflTransGen (Step env language) s t := by
  induction path with
  | refl => exact ⟨s,rfl,.refl⟩
  | tail _ move ih =>
    obtain ⟨u,rfl,earlier⟩ := ih
    obtain ⟨t,wire,step⟩ := move_decodes accepted bound type move
    exact ⟨t,wire,earlier.tail step⟩

/-- Starting with data, compiled reachability preserves and reflects every
finite reference path at its original place, including the empty path. -/
theorem path_iff {language : LanguageDef.Source} {env : RelationEnv} {program : List Clause}
    (accepted : compile? language = some program)
    (bound : List TypeExpr) (type : TypeExpr) {s t : Pattern} (data : isData s = true) :
    Relation.ReflTransGen (Moves (premiseRelations env language) program moves)
      (placeRow bound type s) (placeRow bound type t) ↔ Relation.ReflTransGen (Step env language) s t := by
  constructor
  · intro path
    obtain ⟨u,wire,source⟩ := path_decodes accepted bound type path
    exact (EquationRules.placeRow_inj wire).2.2 ▸ source
  · intro path
    suffices isData t = true ∧ Relation.ReflTransGen (Moves (premiseRelations env language) program moves)
        (placeRow bound type s) (placeRow bound type t) from this.2
    induction path with
    | refl => exact ⟨data,.refl⟩
    | tail _ step ih =>
      exact ⟨step_preserves_data accepted ih.1 step,
        ih.2.tail ⟨moveRelation,List.mem_cons_self,(move_iff accepted bound type ih.1).mpr step⟩⟩

/-- On a typed source the ordinary output reach query eventually says yes
exactly for the finite reference paths. A no at any finite pair of budgets
certifies absence over paths of every length. -/
theorem reach_exact {entry : ModuleProgram.Entry} {type : TypeExpr} {out : ModuleProgram.Output type}
    (emitted : compileAt? entry type = some out) (env : RelationEnv)
    (bound : List TypeExpr)
    {free : FreeTypeContext} {s t : Pattern} (typed : OpenPatternWellSorted entry.language.eraseBinderMetadata free bound type s) :
    ((∃ depth fuel, out.reach env bound s t fuel depth = .yes) ↔
      Relation.ReflTransGen (Step env entry.language.eraseBinderMetadata) s t) ∧
    (∀ fuel depth, out.reach env bound s t fuel depth = .no →
      ¬ Relation.ReflTransGen (Step env entry.language.eraseBinderMetadata) s t) := by
  obtain ⟨he,accepted⟩ := compileAt_spec emitted
  let src := DemandPremises.source env entry.language.eraseBinderMetadata
  let begin := placeRow bound type s
  let goal := placeRow bound type t
  have exactPath := path_iff (env := env) (t := t) accepted bound type (TypedCorrespondence.isData_of_wellSorted typed)
  constructor
  · simp only [ModuleProgram.Output.reach, he, CompiledObjectRunner.classify_reached_iff_mem,
      CompiledObjectRunner.frontier]
    exact (DemandReachability.explore_iff src (moded accepted) moves begin goal).trans exactPath
  · intro fuel depth negative path
    unfold ModuleProgram.Output.reach at negative
    simp only [he,CompiledObjectRunner.classify] at negative
    split at negative
    · contradiction
    · rename_i missing
      split at negative
      · rename_i closed
        exact missing ((DemandReachability.closed_explore_iff src (moded accepted) moves fuel depth begin goal
          closed).mpr (exactPath.mpr path))
      · contradiction

end Mettapedia.GSLT.Compilation.Uniform.DeclaredRewriteRules
