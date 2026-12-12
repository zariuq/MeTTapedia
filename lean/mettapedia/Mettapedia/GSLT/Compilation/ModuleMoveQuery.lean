module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.Compilation.DemandMembershipVerdict
public import Mettapedia.GSLT.Compilation.CompiledDemandRunner

/-! # Asking a checked module for a particular move

Successive queries reuse the compiled clauses. Each query starts its own
demand table and can return as soon as the target row appears. A negative
answer requires certified exhaustion.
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
open DemandTransformation (current answer Moves)
open PrefixVerdicts (Verdict)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

def Output.askMove {type : TypeExpr} (out : Output type) (env : RelationEnv) (bound : List TypeExpr)
    (start goal : Pattern) (fuel : Nat) : Verdict :=
  let input := EquationRules.placeRow bound type start
  let target := EquationRules.placeRow bound type goal
  DemandMembershipVerdict.ask (DemandPremises.source env out.entry.language.eraseBinderMetadata)
    (DemandRunner.readRules out.clauses EquationRules.moves) [current input] [answer EquationRules.moveRelation input target] fuel

variable {policy : ApplicationPolicy} {library : Library} {m : Module} {type : TypeExpr} {supply : List String} {out : Output type}

private theorem found (env : RelationEnv) (out : Output type) (bound : List TypeExpr) (start goal : Pattern) (fuel : Nat) :
    out.askMove env bound start goal fuel = .yes ↔
      EquationRules.placeRow bound type goal ∈ DemandRunner.successors
        (DemandPremises.source env out.entry.language.eraseBinderMetadata) out.clauses EquationRules.moves
        (EquationRules.placeRow bound type start) fuel := by
  rw [Output.askMove,DemandMembershipVerdict.yes_iff,DemandRunner.successors,DemandRunner.mem_outputs_iff]
  simp [EquationRules.moves,DemandRunner.runQuery]

theorem askMove_exact (emitted : compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env)
    (data : DataRows env out.entry.language) (bound : List TypeExpr)
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound type) :
    ((∃ fuel, out.askMove env bound s.val t.val fuel = .yes) ↔
      TypedEquations.ObjectMove env out.entry.language.eraseBinderMetadata bound type s t) ∧
    (∀ fuel, out.askMove env bound s.val t.val fuel = .no →
      ¬ TypedEquations.ObjectMove env out.entry.language.eraseBinderMetadata bound type s t) := by
  obtain ⟨verified,_⟩ := correct emitted env envRows data
  obtain ⟨p,hp,_,semantics⟩ := verified
  have stored := ((compileAt_iff (policy := policy) ..).mp emitted).2.2
  obtain rfl : p = out.clauses := Except.ok.inj (hp.symm.trans stored)
  let source := DemandPremises.source env out.entry.language.eraseBinderMetadata
  let input := EquationRules.placeRow bound type s.val
  let target := EquationRules.placeRow bound type t.val
  have moded := (EquationRules.clausesOf_spec stored).2.2.2
  have move := (semantics legal).1 s target
  have object : Moves (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
      out.clauses EquationRules.moves input target ↔
      TypedEquations.ObjectMove env out.entry.language.eraseBinderMetadata bound type s t := by
    refine move.trans ⟨?_,fun step => ⟨t,rfl,step⟩⟩
    rintro ⟨v,equal,step⟩
    have same : t = v := Subtype.ext (EquationRules.placeRow_inj equal).2.2
    exact same.symm ▸ step
  constructor
  · exact (exists_congr fun fuel => found env out bound s.val t.val fuel).trans
      ((DemandRunner.moves_iff source moded _ input target).trans object)
  · intro fuel negative step
    obtain ⟨rows,done,absent⟩ := (DemandMembershipVerdict.no_iff ..).mp negative
    have present := (DemandRunner.completed_moves_iff source moded done).mpr (object.mpr step)
    obtain ⟨r,selected,mem⟩ := DemandRunner.mem_outputs_iff.mp present
    obtain rfl : r = EquationRules.moveRelation := List.mem_singleton.mp selected
    exact absent ⟨_,List.mem_singleton_self _,mem⟩

end Mettapedia.GSLT.Compilation.ModuleProgram
