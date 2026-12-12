module

public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.Compilation.CompiledObjectRunner

/-! # Reachability through the checked module entry

A query reuses the clauses returned at admission. Depth bounds the object
exploration and fuel bounds the enumeration of successors at each object.
Source reachability is rewriting modulo equations.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleProgram

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Compilation.Uniform
open QueryPremises (DataRows)
open CompiledObjectRunner (ObjectReaches)
open CompiledMoveObservations.Language (row)

def Output.reach {type : TypeExpr} (out : Output type) (env : RelationEnv) (bound : List TypeExpr)
    (start goal : Pattern) (fuel depth : Nat) : PrefixVerdicts.Verdict :=
  CompiledObjectRunner.classify env out.entry.language.eraseBinderMetadata out.clauses
    (EquationRules.placeRow bound type start) (EquationRules.placeRow bound type goal) fuel depth

theorem reach_exact {policy : ApplicationPolicy} {library : Library} {m : Module} {type : TypeExpr} {supply : List String} {out : Output type}
    (emitted : compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env)
    (data : DataRows env out.entry.language) (bound : List TypeExpr)
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound type) :
    ((∃ depth fuel, out.reach env bound s.val t.val fuel depth = .yes) ↔
      ObjectReaches env out.entry.language.eraseBinderMetadata bound type s t) ∧
    (∀ fuel depth, out.reach env bound s.val t.val fuel depth = .no →
      ¬ ObjectReaches env out.entry.language.eraseBinderMetadata bound type s t) := by
  have verified := (correct emitted env envRows data).1
  have stored := ((compileAt_iff (policy := policy) ..).mp emitted).2.2
  exact ⟨CompiledObjectRunner.reached_iff verified stored legal s t,
    CompiledObjectRunner.excluded_sound verified stored legal s t⟩

/-- One increasing budget enumerates every reachable typed endpoint
persistently. A finite unsuccessful search may still be pending. -/
theorem reach_diagonal {policy : ApplicationPolicy} {library : Library} {m : Module} {type : TypeExpr} {supply : List String} {out : Output type}
    (emitted : compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language) (bound : List TypeExpr)
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound type) :
    ObjectReaches env out.entry.language.eraseBinderMetadata bound type s t ↔
      ∃ budget, ∀ n ≥ budget, out.reach env bound s.val t.val n n = .yes :=
  CompiledObjectRunner.diagonal_iff (correct emitted env envRows data).1 ((compileAt_iff (policy := policy) ..).mp emitted).2.2 legal s t

end Mettapedia.GSLT.Compilation.ModuleProgram
