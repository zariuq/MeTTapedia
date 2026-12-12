module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootWork

/-! # Beta reduction as a source call program -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth

open EvaluationLocalWords (Program)
open EvaluationLocalWords.Beta (Names)

def betaNames (p : Program) : Option Names := do
  let [rule] := p.presentation.rewrites | none
  EvaluationLocalWords.Beta.read rule

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.SharedTable

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises CallTableReplay
open EvaluationLocalWords (Program)
open EvaluationLocalWords.Beta (Names contractum)
open PrivateCalls.Source.RootCalls (Answer Code RootProgram)
open PrivateCalls.Queries.Ordered.GuestDepth (betaNames)

def betaEntry (reply : Answer) : Option (PrivateCalls.Source.RootCalls.RuleId × Code) :=
  match reply.1 with
  | .rule index bindings _ => some ((index,bindings),.yield reply)
  | _ => none

def betaEntries (names : Names) (t : Pattern) : List (PrivateCalls.Source.RootCalls.RuleId × Code) :=
  (contractum names t).filterMap betaEntry

def betaProgram (names : Names) : RootProgram where
  entry q r body := (r,body) ∈ betaEntries names q
  holds := Empty.elim

def betaPlan (names : Names) : SharedCalls.Effective (betaProgram names) :=
  ⟨betaEntries names, Iff.rfl, Empty.elim, fun {g} => g.elim, rfl⟩

theorem beta_walk {names : Names} {subject : Pattern} {answer : Answer} :
    (∃ trace, CallReturn.Walk (betaProgram names) ⟨.call subject,[]⟩ trace ⟨.returned answer,[]⟩) ↔
      answer ∈ contractum names subject := by
  constructor
  · rintro ⟨trace,run⟩
    have completed := (CallReturn.walk_iff _).mp run
    refine CallReturn.Evaluation.sound (betaProgram names)
      (answers := fun q value => value ∈ contractum names q) ?_ completed
    intro q r body value entry holds
    change (r,body) ∈ (contractum names q).filterMap betaEntry at entry
    obtain ⟨produced,member,same⟩ := List.mem_filterMap.mp entry
    unfold betaEntry at same
    split at same <;> try contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    rw [← show produced = value from holds]
    exact member
  · intro member
    obtain ⟨rule,actual⟩ : ∃ rule, betaEntry answer = some (rule,.yield answer) := by
      cases found : EvaluationLocalWords.Beta.redex? names subject with
      | none => simp [contractum,found] at member
      | some shape =>
        obtain ⟨_,_,_⟩ := shape
        have same := List.mem_singleton.mp (by simpa only [contractum,found] using member)
        subst answer
        exact ⟨_,rfl⟩
    have entered : (betaProgram names).entry subject rule (.yield answer) :=
      List.mem_filterMap.mpr ⟨answer,member,actual⟩
    exact ⟨_,(CallReturn.Evaluation.enter entered (.yield answer)).walk _ []⟩

theorem beta_roots {p : Program} {names : Names} (confirmed : betaNames p = some names)
    (subject : Pattern) : p.interface.roots subject = contractum names subject := by
  match rows : p.presentation.rewrites with
  | [rule] =>
    exact EvaluationLocalWords.Beta.scan p rows (by simpa [betaNames,rows] using confirmed) subject
  | [] | _ :: _ :: _ => simp [betaNames,rows] at confirmed

def activationWorkCap (p : Program) (subject : Pattern) : Nat :=
  if (betaNames p).isSome then 1 else PrivateCalls.Queries.Root.WorkBound.activationCap p.presentation subject

theorem beta_work (names : Names)
    (read : Pattern → List Answer) (subject : Pattern) :
    scanWork (betaPlan names) read subject = 1 := by
  let weight := fun entry : PrivateCalls.Source.RootCalls.RuleId × Code =>
    bodyWork (betaPlan names).test read entry.2
  have zero : (betaEntries names subject).map weight = (betaEntries names subject).map (fun _ => 0) := by
    apply List.map_congr_left
    intro entry found
    obtain ⟨answer,_,entered⟩ := List.mem_filterMap.mp found
    unfold betaEntry at entered
    split at entered <;> try contradiction
    obtain rfl := Option.some.inj entered
    rfl
  change 1 + ((betaEntries names subject).map weight).sum = 1
  rw [zero]
  simp

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.SharedTable
