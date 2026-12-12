module

public import Mettapedia.GSLT.Compilation.EvaluationWireInterchange
public import Mettapedia.GSLT.Compilation.EvaluationWireGrain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedWorld

import all Mettapedia.GSLT.Compilation.EvaluationWireInterchange
import all Mettapedia.GSLT.Compilation.EvaluationWireGrain
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedWorld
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

/-! # Committing a stored rewrite with an actual replacement handle

The reference implementation resolves the rule again at commit entry,
checks the value represented by the candidate handle, checks the write
right, and runs the chronological heap's path-copy operation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree encode encode_injective)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open EvaluationStoredEquation (Snapshot Receipt Use)
variable {O : Type} [DecidableEq O] {m : Machine}

def commitHandle? (m : Machine) (snap : Snapshot O m.language) (w : World O) (o : O)
    (r : Receipt O) (dst : Nat) (can : Write O → Bool) : Option (World O) := do
  guard (r ∈ issueAt m snap w o ∧ can (physicalWrite r) = true)
  let v ← w.values[dst]?
  guard (encode v = encode (wire r.answer))
  CheckedWorld.replaceHandle? w o (route r.path) dst

/-- This particular allocated handle and this particular issued receipt
succeed exactly under source matching, write permission and value equality.
Another handle denoting the same value also satisfies the last condition. -/
theorem handle_admission (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    (r : Receipt O) (dst : Nat) (can : Write O → Bool) :
    (commitHandle? m snap w o r dst can).isSome ↔
      (∃ i, Use m env snap o s i r) ∧ can (physicalWrite r) = true ∧ w.values[dst]? = some (wire r.answer) := by
  have issu := issue_iff m ordinary fo env snap w o s r held data apart
  by_cases uses : r ∈ issueAt m snap w o
  · obtain ⟨i,u⟩ := issu.mp uses
    have edit := issued_edit u data
    simp only [physicalStore,u.geometry.2.1,data,Option.getD_some] at edit
    by_cases right : can (physicalWrite r) = true
    · cases stored : w.values[dst]? with
      | none => simp [commitHandle?,guard,uses,right,stored]
      | some v =>
        by_cases same : v = wire r.answer
        · subst v
          obtain ⟨v,ok,_⟩ := CheckedWorld.replace_complete data stored edit
          simp [commitHandle?,guard,uses,right,stored,ok,issu.mp uses]
        · simp [commitHandle?,guard,uses,right,stored,encode_injective.eq_iff,same]
    · simp [commitHandle?,guard,uses,right]
  · simp [commitHandle?,guard,uses,mt issu.mpr uses]

/-- Every returned world has the exact physical output of the licensed
residual, including its inherited knowledge and every spectator root. -/
theorem handle_fires (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w out : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    {r : Receipt O} {dst : Nat} {can : Write O → Bool} (run : commitHandle? m snap w o r dst can = some out)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) :
    Changes w o (route r.path) (wire r.answer) out ∧ out.sees o = some (wire r.result) ∧
      (∀ q ≠ o, out.sees q = w.sees q) ∧ Holds snap out ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground)
        (.parts anywhere (ScopedTransferFiring.code (equation r.lhs r.rhs) (wire r.redex) (wire r.answer))) ground
        (worldState w k) (worldState out (k ++ additions r)) can := by
  obtain ⟨⟨i,u⟩,right,stored⟩ := (handle_admission ordinary fo env held data apart r dst can).mp (Option.isSome_iff_exists.mpr ⟨out,run⟩)
  have issued := (issue_iff m ordinary fo env snap w o s r held data apart).mpr ⟨i,u⟩
  have actual : CheckedWorld.replaceHandle? w o (route r.path) dst = some out := by
    simpa [commitHandle?,guard,issued,right,stored] using run
  have edit := issued_edit u data
  simp only [physicalStore,u.geometry.2.1,data,Option.getD_some] at edit
  obtain ⟨v,same,change,views⟩ := CheckedWorld.replace_complete data stored edit
  have sameOut : v = out := Option.some.inj (same.symm.trans actual)
  subst v
  have ready := (publish_iff m ordinary fo env snap w o s r _ _ held data apart).mpr ⟨⟨i,u⟩,right,rfl⟩
  obtain ⟨_,_,other,changed,view,kept,fire⟩ := physical_publication m ordinary fo env snap w o s r can held data apart ready k valid
  obtain ⟨_,a,_,_,live,obs⟩ := reflect_edit changed
  have found : a = wire r.result := Option.some.inj ((by simpa using obs o : other.sees o = some a).symm.trans view)
  rw [found] at obs
  have sameValue (q : O) := (obs q).trans (views q).symm
  obtain ⟨_,_,_,_,live',_⟩ := reflect_edit change
  have sameState (log : EquationStore Tree) : worldState other log = worldState out log := by
    simp [worldState,live,live',sameValue]
  rw [sameState] at fire
  exact ⟨change,by simpa using views o,fun q h => by simpa [h] using views q,
    fun j => (sameValue _).symm.trans (kept j),fire⟩

/-- Exact number of new records for this path-copy implementation with
an available replacement. Register lookups, heap validation and comparing
terms have additional costs. The reverse index can consume the same delta. -/
theorem handle_allocation (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {snap : Snapshot O m.language} {w out : World O} {o : O} {s : Pattern}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    {r : Receipt O} {dst : Nat} {can : Write O → Bool} (run : commitHandle? m snap w o r dst can = some out) :
    ∃ delta, out.heap = w.heap ++ delta ∧ delta.length = (r.path.map (·+2)).sum ∧
      Containment.appendAll (Containment.build w.heap) delta =
        (Containment.build out.heap,(delta.map (fun entry => (Containment.ports entry).length)).sum) := by
  obtain ⟨⟨i,u⟩,right,stored⟩ := (handle_admission ordinary fo env held data apart r dst can).mp (Option.isSome_iff_exists.mpr ⟨out,run⟩)
  have issued := (issue_iff m ordinary fo env snap w o s r held data apart).mpr ⟨i,u⟩
  have actual : CheckedWorld.replaceHandle? w o (route r.path) dst = some out := by
    simpa [commitHandle?,guard,issued,right,stored] using run
  have live : o ∈ w.roots.live := by by_contra absent; simp [World.sees,Roots.read,absent] at data
  have atRoot : w.values[w.roots.target o]? = some (wire s) := by simpa [World.sees,Roots.read,live] using data
  have edit := issued_edit u data
  simp only [physicalStore,u.geometry.2.1,data,Option.getD_some] at edit
  obtain ⟨delta,j,copy,len,idx⟩ := CollectionCost.copy_ledger w.layout atRoot stored (route r.path) ((replace_exact ..).mpr edit)
  have read : CheckedWorld.read? (w.heap ++ delta) (w.roots.retarget o j) = some out := by
    simpa [CheckedWorld.replaceHandle?,stored,replaceRoot?,live,copy] using actual
  have heap := ((CheckedWorld.read_exact ..).mp read).1
  exact ⟨delta,heap,len.trans (route_length _),heap ▸ idx⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
