module

public import Mettapedia.GSLT.Compilation.EvaluationWireExecutions

import all Mettapedia.GSLT.Compilation.EvaluationWireExecutions
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Preparing a frame program and an executable initial rule store

The entry takes the public module reader's source value, the authored
evaluation declaration, the query sort, name supply and initial object.
It returns the public compiler's preparation and an actual interned world.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine deriveModule SourceStep)
open EvaluationMachineLowering (load value)
open EvaluationMachineLowering.SortedExecution (Prepared prepare? guestChecks)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck ordinarySourceCheck_iff always_prepares source_value_iff)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext checkOpenPatternWellSorted checkOpenPatternWellSorted_complete)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (World)

def prepareStored? (lib : ModuleProgram.Library) (src : Module) (strategy sort : String) (supply : List String)
    (policy : ApplicationPolicy) (input : Pattern) : Option (Prepared lib src strategy sort supply policy × World Nat) := do
  let p ← prepare? lib src strategy sort supply policy
  guard (sort ∈ p.machine.language.typeNames ∧ ordinarySourceCheck p.machine.language = true ∧
    checkOpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) input = true)
  return (p,loadProgram p.machine [input])

/-- Source conditions suffice for the executable entry. All queried
endpoints are read on the world actually returned by that entry. -/
theorem prepares_stored_queries {lib : ModuleProgram.Library} {src : Module} {strategy sort : String} {supply : List String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry} {s : Pattern}
    (derived : deriveModule lib src strategy policy = .ok m) (read : ModuleProgram.read lib src policy = .ok guest)
    (checks : guestChecks m guest supply = true) (ordinary : ordinarySourceCheck m.language = true)
    (decl : sort ∈ m.language.typeNames) (typed : OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) s) :
    ∃ p w, prepareStored? lib src strategy sort supply policy s = some (p,w) ∧ p.machine = m ∧
      Holds (directory m) w ∧ w.sees m.language.rewrites.length = some (wire s) ∧
      ∀ v, OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) v →
        let ask := p.out.target.reach RelationEnv.empty [] (load p.out.code.layout sort s) (value p.out.code.layout sort v)
        let publishes := (∃ (y : PhysicalState Nat), Relation.ReflTransGen (FiresAt m (directory m) m.language.rewrites.length)
          (w,[]) y ∧ y.1.sees m.language.rewrites.length = some (wire v)) ∧ m.spec.declaration.isValue v = true
        ((∃ depth fuel, ask fuel depth = .yes) ↔ publishes) ∧ (∀ fuel depth, ask fuel depth = .no → ¬publishes) := by
  obtain ⟨ord,fo⟩ := (ordinarySourceCheck_iff _).mp ordinary
  obtain ⟨p⟩ := always_prepares supply derived read checks ord fo decl
  obtain rfl : p.machine = m := Except.ok.inj (p.derived.symm.trans derived)
  have readEntry := initial_reads p.machine s
  refine ⟨p,loadProgram p.machine [s],?_,rfl,readEntry.1,readEntry.2,?_⟩
  · simp [prepareStored?,p.prepare?_self,guard,decl,ordinary,checkOpenPatternWellSorted_complete typed]
  · intro v target
    have apart (i : Fin p.machine.language.rewrites.length) :
        (directory p.machine).occurrence i ≠ p.machine.language.rewrites.length := Nat.ne_of_lt i.isLt
    have reach := physical_reach (env := RelationEnv.empty) ord fo apart (loadProgram p.machine [s],[]) s v
      readEntry.1 readEntry.2 (fun _ h => nomatch h)
    simpa only [←reach] using source_value_iff p ord decl typed target

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
