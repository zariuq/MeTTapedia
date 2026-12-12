module

public import Mettapedia.GSLT.Compilation.EvaluationWireAllocatedCommit
public import Mettapedia.GSLT.Compilation.EvaluationStoredEntry
public import Mettapedia.GSLT.Control.ApproximatingSearch

import all Mettapedia.GSLT.Compilation.EvaluationWireAllocatedCommit
import all Mettapedia.GSLT.Compilation.EvaluationStoredEntry
import all Mettapedia.GSLT.Control.ApproximatingSearch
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

/-! # Finite exploration of executable stored-rule contractions

Every candidate is issued from the current heap, then committed using
an interned replacement and the actual path copy. Each successor inherits
its new equation knowledge. The budget counts contractions on this root.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine SourceStep)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.ClosedValues (ground)
open EvaluationStoredEquation (Snapshot writeAt)
open Control.FairOccurrenceEnumeration (boundedEndpoints endpoints_enumerate)
open PositionedEvaluation (erase_path)
variable {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language) (o : O)

def successors (x : PhysicalState O) : List (PhysicalState O) :=
  (issueAt m snap x.1 o).filterMap fun r =>
    (commitAllocated? m snap x.1 o r (writeAt (r.subject,route r.path))).map (fun w => (w,x.2 ++ additions r))

def explore (budget : Nat) (x : PhysicalState O) : List Pattern :=
  (boundedEndpoints (fun _ => successors m snap o) budget x).filterMap (fun y => (y.1.sees o).bind readWire)

variable {m snap o} {env : RelationEnv} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
include ordinary fo

private theorem next_fires {x y : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) (step : y ∈ successors m snap o x) : FiresAt m snap o x y := by
  obtain ⟨r,issued,run⟩ := List.mem_filterMap.mp step
  obtain ⟨v,published,rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨r,issued,(allocated_fires ordinary fo RelationEnv.empty rep.1 rep.2.1 apart published x.2 rep.2.2).2.2.2.2⟩

private theorem next_exists {x : PhysicalState O} {s t : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) (step : SourceStep env m.language m.spec s t) :
    ∃ y ∈ successors m snap o x, Represents (snap := snap) (o := o) y t := by
  obtain ⟨p,at_⟩ := (erase_path m.spec.declaration m.admitted.strategy.wellFormed _ _ _).mpr step
  obtain ⟨i,r,used,_,rfl⟩ := (EvaluationStoredEquation.source_iff_use m ordinary fo env snap o s t p).mp at_
  have issued := (issue_iff m ordinary fo env snap x.1 o s r rep.1 rep.2.1 apart).mpr ⟨i,used⟩
  have allowed := (allocated_admission ordinary fo env rep.1 rep.2.1 apart r (writeAt (r.subject,route r.path))).mpr
    ⟨⟨i,used⟩,decide_eq_true rfl⟩
  obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp allowed
  obtain ⟨_,view,_,kept,fired⟩ := allocated_fires ordinary fo env rep.1 rep.2.1 apart ok x.2 rep.2.2
  exact ⟨(w,x.2 ++ additions r),List.mem_filterMap.mpr ⟨r,issued,Option.map_eq_some_iff.mpr ⟨w,ok,rfl⟩⟩,
    kept,view,EvaluationStoredEquation.firing_consistent (st := physicalStore x.1) (out := physicalStore w) fired⟩

/-- A reachable source object appears permanently above a finite bound.
Every object returned at any bound is reachable. No finite miss alone
settles an unbounded negative query. -/
theorem explore_exact (x : PhysicalState O) (s t : Pattern) (held : Holds snap x.1)
    (data : x.1.sees o = some (wire s)) (valid : ground.Models (a := ()) (b := ()) () x.2) (apart : ∀ i, snap.occurrence i ≠ o) :
    (∀ n, t ∈ explore m snap o n x → Relation.ReflTransGen (SourceStep env m.language m.spec) s t) ∧
    (Relation.ReflTransGen (SourceStep env m.language m.spec) s t ↔ ∃ n, ∀ b ≥ n, t ∈ explore m snap o b x) := by
  let edge := fun (a b : PhysicalState O) => b ∈ successors m snap o a
  have enumerates := endpoints_enumerate (step := edge) (next := fun _ => successors m snap o)
    (fun _ => ⟨fun _ _ h => h,fun _ h => ⟨0,fun _ _ => h⟩⟩) x
  have init : Represents (snap := snap) (o := o) x s := ⟨held,data,valid⟩
  have readback {z} (path : Relation.ReflTransGen edge x z) :
      ∃ u, Relation.ReflTransGen (SourceStep env m.language m.spec) s u ∧ Represents (snap := snap) (o := o) z u := by
    induction path with
    | refl => exact ⟨s,.refl,init⟩
    | tail _ step ih =>
      obtain ⟨a,prior,rep⟩ := ih
      obtain ⟨b,source,rep'⟩ := FiresAt.readback (env := env) ordinary fo apart rep (next_fires ordinary fo rep apart step)
      exact ⟨b,prior.tail source,rep'⟩
  have sound (b : Nat) (hit : t ∈ explore m snap o b x) : Relation.ReflTransGen (SourceStep env m.language m.spec) s t := by
    obtain ⟨z,member,out⟩ := List.mem_filterMap.mp hit
    obtain ⟨v,path,_,located,_⟩ := readback (enumerates.sound b z member)
    change (z.1.sees o).bind readWire = some t at out
    rw [located,Option.bind_some,wire_roundtrip] at out
    exact Option.some.inj out ▸ path
  refine ⟨sound,⟨?_,fun ⟨n,h⟩ => sound n (h n le_rfl)⟩⟩
  intro source
  have complete {u} (pathTo : Relation.ReflTransGen (SourceStep env m.language m.spec) s u) :
      ∃ z, Relation.ReflTransGen edge x z ∧ Represents (snap := snap) (o := o) z u := by
    induction pathTo with
    | refl => exact ⟨x,.refl,init⟩
    | tail _ step ih =>
      obtain ⟨z,path,rep⟩ := ih
      obtain ⟨y,member,rep'⟩ := next_exists ordinary fo rep apart step
      exact ⟨y,path.tail member,rep'⟩
  obtain ⟨z,path,_,located,_⟩ := complete source
  obtain ⟨n,found⟩ := enumerates.complete z path
  exact ⟨n,fun b hb => List.mem_filterMap.mpr ⟨z,found b hb,by simp [located]⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
