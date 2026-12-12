module

public import Mettapedia.GSLT.Compilation.EvaluationStoredSearch
public import Mettapedia.GSLT.Compilation.EvaluationStoredIssueOrder
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

import all Mettapedia.GSLT.Compilation.EvaluationStoredSearch
import all Mettapedia.GSLT.Compilation.EvaluationStoredIssueOrder
import all Mettapedia.GSLT.Control.EvaluationAnswerDemand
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

/-! # Ordered answer queries on the executable rule store

Every issued occurrence commits once in its list position. The caller
supplies a pure readout of the decoded object. The first, finite-count
and exhaustive queries all use the same breadth-first library operation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (Machine sourceNext AnswerDemand AnswerResult)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open EvaluationStoredEquation (Snapshot Receipt writeAt)
open Distinction (OrderedSystem OrderedSimulation)

variable {O : Type} [DecidableEq O] {m : Machine} {snap : Snapshot O m.language} {o : O}

theorem successor_word (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {x : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) :
    List.Forall₂ (Represents (snap := snap) (o := o)) (successors m snap o x) ((issueAt m snap x.1 o).map Receipt.result) := by
  let commit := fun (r : Receipt O) =>
    (commitAllocated? m snap x.1 o r (writeAt (r.subject,route r.path))).map (fun w => (w,x.2 ++ additions r))
  have lift (rs : List (Receipt O)) (live : ∀ r ∈ rs, r ∈ issueAt m snap x.1 o) :
      List.Forall₂ (Represents (snap := snap) (o := o)) (rs.filterMap commit) (rs.map Receipt.result) := by
    induction rs with
    | nil => exact .nil
    | cons r rs ih =>
      have used := (issue_iff m ordinary fo env snap x.1 o s r rep.1 rep.2.1 apart).mp (live r List.mem_cons_self)
      have allowed := (allocated_admission ordinary fo env rep.1 rep.2.1 apart r (writeAt (r.subject,route r.path))).mpr
        ⟨used,decide_eq_true rfl⟩
      obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp allowed
      obtain ⟨_,view,_,kept,fired⟩ := allocated_fires ordinary fo env rep.1 rep.2.1 apart ok x.2 rep.2.2
      have published : commit r = some (w,x.2 ++ additions r) := by simp [commit,ok]
      simp only [List.filterMap_cons,published,List.map_cons]
      exact .cons ⟨kept,view,EvaluationStoredEquation.firing_consistent (st := physicalStore x.1) (out := physicalStore w) fired⟩
        (ih fun q h => live q (List.mem_cons_of_mem _ h))
  exact lift _ fun _ h => h

def observeAnswers {A : Type} (m : Machine) (snap : Snapshot O m.language) (o : O) (read : Pattern → Option A)
    (x : PhysicalState O) (request : AnswerDemand) (rounds : Nat) : AnswerResult A :=
  AnswerDemand.run (successors m snap o) (fun y => ((y.1.sees o).bind readWire).bind read) rounds [x] request

open Control.FairOccurrenceEnumeration (prefixAnswers status layer_related prefix_equal)

private def physicalSystem (m : Machine) (snap : Snapshot O m.language) (o : O) : OrderedSystem (PhysicalState O) where
  step := successors m snap o
  halted x := ((x.1.sees o).bind readWire).any m.spec.declaration.isValue

private def guestSystem (m : Machine) (env : RelationEnv) : OrderedSystem Pattern where
  step := sourceNext env m.language m.spec
  halted := m.spec.declaration.isValue

private theorem query_readback {A : Type} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {x : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) (readHeap : PhysicalState O → Option A) (read : Pattern → Option A)
    (view : ∀ a t, Represents (snap := snap) (o := o) a t → readHeap a = read t)
    (request : AnswerDemand) (rounds : Nat) :
    AnswerDemand.run (successors m snap o) readHeap rounds [x] request =
      AnswerDemand.run (sourceNext env m.language m.spec) read rounds [s] request := by
  let R := Represents (snap := snap) (o := o)
  have sim : OrderedSimulation (physicalSystem m snap o) (guestSystem m env) R := by
    constructor
    · intro a t h; simp [physicalSystem,guestSystem,h.2.1]
    · intro a t h
      have word := successor_word ordinary fo env h apart
      rwa [ordered_issues m ordinary fo env snap a.1 o t h.1 h.2.1 apart] at word
  have roots : List.Forall₂ R [x] [s] := .cons rep .nil
  have words := prefix_equal sim roots readHeap read (fun a t h => view a t h) rounds
  have lengths := (layer_related sim roots rounds).length_eq
  rw [AnswerDemand.run_exact,AnswerDemand.run_exact]
  change prefixAnswers (successors m snap o) readHeap [x] rounds = prefixAnswers (sourceNext env m.language m.spec) read [s] rounds at words
  change (Control.FairOccurrenceEnumeration.layer (successors m snap o) rounds [x]).length =
    (Control.FairOccurrenceEnumeration.layer (sourceNext env m.language m.spec) rounds [s]).length at lengths
  rw [words]
  simp only [status,List.isEmpty_iff,List.eq_nil_iff_length_eq_zero,lengths]

/-- At every budget the computed heap exploration agrees with independent
whole-term decomposition on the entire answer word and its completion
status. The readout may identify otherwise distinct source terms. -/
theorem ordered_answers {A : Type} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {x : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) (read : Pattern → Option A) (request : AnswerDemand) (rounds : Nat) :
    observeAnswers m snap o read x request rounds =
      AnswerDemand.run (sourceNext env m.language m.spec) read rounds [s] request := by
  exact query_readback ordinary fo env rep apart _ read (fun a t h => by simp [h.2.1]) request rounds

open Control.AuthoredEvaluation (Report sourceReport)

/-- Identify blocked, unmatched and value observations using the stored
rules. An unmatched redex has no issued receipt at the current root. -/
def storedReport (m : Machine) (snap : Snapshot O m.language) (o : O) (x : PhysicalState O) : Option Report := do
  let t ← (x.1.sees o).bind readWire
  match m.spec.declaration.decompose () t with
  | .value v => some (.value v.val)
  | .blocked .. => some (.blocked t)
  | .redex .. => if (issueAt m snap x.1 o).isEmpty then some (.unmatched t) else none

theorem stored_report_exact (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {x : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) :
    storedReport m snap o x = sourceReport env m.language m.spec s := by
  have empty := congrArg List.isEmpty (ordered_issues m ordinary fo env snap x.1 o s rep.1 rep.2.1 apart)
  simp only [storedReport,rep.2.1,bind,Option.bind,wire_roundtrip,sourceReport]
  cases h : m.spec.declaration.decompose () s with
  | value | blocked => rfl
  | redex ctx red =>
    change (if (issueAt m snap x.1 o).isEmpty then some (Report.unmatched s) else none) =
      (if (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env m.language 1 red.val).isEmpty then some (.unmatched s) else none)
    simp only [sourceNext,h,List.isEmpty_map] at empty
    rw [empty]
    cases Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env m.language 1 red.val <;> rfl

/-- The attribution of a value, a blocked term or an unmatched redex
comes from the live store. Its answer word and stopping status agree
with the derived frame machine at every reporting budget. -/
theorem machine_answers {A : Type} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) {x : PhysicalState O} {s : Pattern} (rep : Represents (snap := snap) (o := o) x s)
    (apart : ∀ i, snap.occurrence i ≠ o) (q : AnswerDemand) (rounds : Nat) (project : Report → Option A) :
    AnswerDemand.run (successors m snap o) (fun y => (storedReport m snap o y).bind project) rounds [x] q =
      m.askAnswers env q project rounds s := by
  rw [query_readback ordinary fo env rep apart _ (fun t => (sourceReport env m.language m.spec t).bind project)
    (fun _ _ h => congrArg (·.bind project) (stored_report_exact ordinary fo env h apart)) q rounds,
    AnswerDemand.run_exact,Control.AuthoredEvaluation.askAnswers_source]

open LanguageDef.ModuleSource (Module ApplicationPolicy)

/-- Execute the public module and strategy on their constructed heap. The
given budget counts successive reporting layers, including the initial one. -/
def askStored? {A : Type} (lib : ModuleProgram.Library) (src : Module) (strategy sort : String) (supply : List String)
    (policy : ApplicationPolicy) (s : Pattern) (q : AnswerDemand) (rounds : Nat) (project : Report → Option A) : Option (AnswerResult A) := do
  let (p,w) ← prepareStored? lib src strategy sort supply policy s
  let m := p.machine
  let o := m.language.rewrites.length
  return AnswerDemand.run (successors m (directory m) o) (fun x => (storedReport m (directory m) o x).bind project)
    rounds [(w,[])] q

open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck ordinarySourceCheck_iff)
open EvaluationMachineLowering.SortedExecution (guestChecks)

/-- The successful answer includes the order, multiplicities and stopping
status promised by the declared machine. Its computation uses no source
successor oracle. Admission is stated wholly on the authored guest. -/
theorem askStored_exact {A : Type} {lib src strategy sort supply policy m guest s}
    (derived : Control.AuthoredEvaluation.deriveModule lib src strategy policy = .ok m) (read : ModuleProgram.read lib src policy = .ok guest)
    (checks : guestChecks m guest supply = true) (ordinary : ordinarySourceCheck m.language = true) (decl : sort ∈ m.language.typeNames)
    (typed : OpenPatternWellSorted m.language FreeTypeContext.empty [] (.base sort) s)
    (q : AnswerDemand) (rounds : Nat) (project : Report → Option A) :
    askStored? lib src strategy sort supply policy s q rounds project = some (m.askAnswers RelationEnv.empty q project rounds s) := by
  obtain ⟨p,w,found,rfl,held,data,_⟩ := prepares_stored_queries derived read checks ordinary decl typed
  have apart (i : Fin p.machine.language.rewrites.length) :
      (directory p.machine).occurrence i ≠ p.machine.language.rewrites.length := Nat.ne_of_lt i.isLt
  have rep : Represents (snap := directory p.machine) (o := p.machine.language.rewrites.length) (w,[]) s :=
    ⟨held,data,fun _ h => nomatch h⟩
  obtain ⟨ord,fo⟩ := (ordinarySourceCheck_iff _).mp ordinary
  unfold askStored?
  rw [found]
  apply congrArg some
  exact machine_answers ord fo RelationEnv.empty rep apart q rounds project

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
