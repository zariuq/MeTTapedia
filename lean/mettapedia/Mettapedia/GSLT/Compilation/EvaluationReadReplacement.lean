module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryFiring
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCommit

/-! # One addressed replacement with any finite word of retained part reads

Reads can refer to different parts of the taken occurrence. Admission checks
the actual addresses and matching values. Repeated reads keep their order and
multiplicity. A denied grant produces no successor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationReadReplacement
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains ClosedValues
open EvaluationAuthoredScopedRule (consistent? consistent_iff)

variable {O : Type} [DecidableEq O]
local instance readReplacementEq : DecidableEq Tree := Interchange.Ground.structuralEq

abbrev Read (O : Type) := Address O × Tree

def ValidReads (store : Store O) (dst : Address O) (reads : List (Read O)) : Prop :=
  ∀ x ∈ reads, x.1 ≠ dst ∧ x.1.1 ∈ store.live ∧ part? (store.label x.1.1) x.1.2 = some x.2

instance (store : Store O) (dst : Address O) (reads : List (Read O)) : Decidable (ValidReads store dst reads) := by
  unfold ValidReads
  infer_instance

def observations (old : Tree) (reads : List (Read O)) := (old :: reads.map Prod.snd).map fun t => (t,t)

def issue? (store : Store O) (k : EquationStore Tree) (can : Write O → Bool)
    (dst : Address O) (old made : Tree) (reads : List (Read O)) : Option (State ClosedValues.T O) := do
  guard (part? (store.label dst.1) dst.2 = some old ∧ consistent? k = true ∧ ValidReads store dst reads)
  let next ← stage can store [.put dst made]
  return Interchange.state () (k ++ observations old reads) next

theorem commit_iff {store : Store O} {k : EquationStore Tree} {can : Write O → Bool}
    {dst : Address O} {old made : Tree} {reads : List (Read O)} {next : State ClosedValues.T O} :
    issue? store k can dst old made reads = some next ↔ dst.1 ∈ store.live ∧
      part? (store.label dst.1) dst.2 = some old ∧ consistent? k = true ∧ ValidReads store dst reads ∧
      can (.put dst made) = true ∧ ∃ updated, Edit (store.label dst.1) dst.2 made updated ∧
      next = Interchange.state () (k ++ observations old reads) {store with label := Function.update store.label dst.1 updated} := by
  rcases dst with ⟨o,p⟩
  constructor
  · intro issued
    by_cases gate : part? (store.label o) p = some old ∧ consistent? k = true ∧ ValidReads store (o,p) reads
    · unfold issue? at issued
      cases staged : stage can store [.put (o,p) made] with
      | none => simp [gate,staged] at issued
      | some out =>
        have same : Interchange.state () (k ++ observations old reads) out = next := by simpa [gate,staged] using issued
        subst next
        cases (batch_exact ..).mp staged with
        | cons grant one tail =>
          cases tail
          cases one with
          | put live edit => exact ⟨live,gate.1,gate.2.1,gate.2.2,grant,_,edit,rfl⟩
    · simp [issue?,guard,gate] at issued
  · rintro ⟨live,read,valid,active,grant,out,edit,rfl⟩
    have staged := (batch_exact ..).mpr (Batch.cons grant (One.put live edit) Batch.nil)
    simp [issue?,read,valid,active,staged]

theorem fires {store : Store O} {k : EquationStore Tree} {can : Write O → Bool}
    {dst : Address O} {old made : Tree} {reads : List (Read O)} {next : State ClosedValues.T O}
    (issued : issue? store k can dst old made reads = some next) :
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts RulePositions.anywhere
      (EvaluationStoredQuery.code (reads.map Prod.snd) old made)) ground (Interchange.state () k store) next can := by
  obtain ⟨live,atDst,valid,active,grant,result,edit,rfl⟩ := commit_iff.mp issued
  obtain ⟨ready,history⟩ := EvaluationStoredQuery.readyAt Prod.fst Prod.snd reads store RulePositions.anywhere dst old made k
    ((consistent_iff k).mp valid) live (by simpa [RulePositions.anywhere_exact] using atDst)
    (fun x mem => (active x mem).2.1) (fun x mem => by simpa [RulePositions.anywhere_exact] using (active x mem).2.2)
    (fun x mem => (active x mem).1)
  rw [Interchange.information_eq] at history
  have step_ := Interchange.fires_of_ready ground _ _ _ _ _ _ ready (Batch.cons grant (One.put live edit) Batch.nil)
  rw [history] at step_
  simpa [observations,List.map_map,List.append_assoc,Function.comp_def] using step_

end Mettapedia.GSLT.Compilation.EvaluationReadReplacement
