module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootDerivations
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrames

/-! # Completion of a private root call

The descent bound applies to the captured-child call service. The
terminal instruction can use an empty answer list only after that service
has finished, and the value policy makes the subsequent return decision.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationPremiseMachine (Answers table)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open ClosedPremises.Reference.Frames (Plan)
open Control.LocalStrategy (Offer inspect)

/-- A completed root menu. Insufficient depth gives no completion
receipt, even if the bounded enumerator has no answers. -/
def completedAt {l : LanguageDef.Source} (_qualified : ClosedPremises.Program l) (depth : Nat) (t : Pattern) :
    Option Answers :=
  if sourceHeight t ≤ depth then some (runAt (table l) depth t) else none

theorem completedAt_iff {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) {depth : Nat} {t : Pattern}
    {answers : Answers} :
    completedAt qualified depth t = some answers ↔
      sourceHeight t ≤ depth ∧ answers = EvaluationPremiseMachine.run (table l) t := by
  by_cases enough : sourceHeight t ≤ depth
  · have stable := EvaluationPremiseMachine.stable l depth (sourceHeight t) t enough le_rfl
    rw [completedAt,ite_eq_left enough,runAt_eq (ordinaryOutputs_of_source qualified),stable]
    simp [enough,EvaluationPremiseMachine.run,eq_comm]
  · simp [completedAt,enough]

theorem available_receipt {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (depth : Nat)
    {t out : Pattern} {proof : Witness} (found : (proof,out) ∈ runAt (table l) depth t)
    (env : Engine.RelationEnv) (clean : t.hasCanonicalBinderMetadata) : StepValid env l t proof out := by
  obtain ⟨trace,ran⟩ := evaluation_of_mem_at (table l) depth t (proof,out) found
  exact (source_occurrence_iff_walk qualified t out proof env clean).mp
    ⟨trace,ran.walk (program (table l)) []⟩

def valueOffer (p : EvaluationLocalWords.Program) (mode : String) (t : Pattern) :
    Offer Pattern String String Witness :=
  if p.interface.accepts mode t then .value else .stuck

/-- Service the terminal instruction after the named visits. A direct
value check needs no root call. A root attempt observes its closed,
ordered menu before treating the empty case as a miss. -/
def terminal {p : EvaluationLocalWords.Program} {mode head : String} (plan : Plan p mode head)
    (qualified : ClosedPremises.Program p.presentation) (depth : Nat) (args : List Pattern) :
    Offer Pattern String String Witness :=
  let t := Pattern.apply head args
  if plan.ending.isEmpty then valueOffer p mode t else
    match completedAt qualified depth t with
    | none => .pending
    | some [] => valueOffer p mode t
    | some (first :: more) => .root first more

theorem terminal_agrees {p : EvaluationLocalWords.Program} {mode head : String} (plan : Plan p mode head)
    (qualified : ClosedPremises.Program p.presentation) (depth : Nat) (args : List Pattern)
    (enough : plan.ending ≠ [] → sourceHeight (.apply head args) ≤ depth) :
    terminal plan qualified depth args = inspect p.interface mode (.apply head args) plan.ending := by
  rcases plan.terminal with end_ | end_
  · simp [terminal,end_,inspect,valueOffer]
  · let t := Pattern.apply head args
    have bound : sourceHeight t ≤ depth := enough (by simp [end_])
    have same : p.interface.roots t = EvaluationPremiseMachine.run (table p.presentation) t :=
      p.source.roots.run_eq_ordinary qualified.admitted t
    have done : completedAt qualified depth t = some (p.interface.roots t) :=
      (completedAt_iff (qualified := qualified)).mpr ⟨bound,same⟩
    have reads : terminal plan qualified depth args =
        match p.interface.roots t with
        | [] => valueOffer p mode t
        | first :: more => .root first more := by
      simp only [terminal,end_,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      change (match completedAt qualified depth t with
        | none => Offer.pending
        | some [] => valueOffer p mode t
        | some (first :: more) => .root first more) = _
      rw [done]
      cases p.interface.roots t <;> rfl
    rw [reads,end_]
    change _ = inspect p.interface mode t [.root]
    have closed : p.interface.closed t = true := rfl
    cases root : p.interface.roots t with
    | nil => simp [inspect,root,closed,valueOffer]
    | cons first more => simp [inspect,root]

theorem terminal_awaits_iff {p : EvaluationLocalWords.Program} {mode head : String} (plan : Plan p mode head)
    (qualified : ClosedPremises.Program p.presentation) (depth : Nat) (args : List Pattern) :
    terminal plan qualified depth args = .pending ↔
      plan.ending ≠ [] ∧ depth < sourceHeight (.apply head args) := by
  by_cases word : plan.ending = []
  · by_cases ready : p.interface.accepts mode (.apply head args) = true <;>
      simp [terminal,word,valueOffer,ready]
  · have word' : plan.ending.isEmpty = false := by simp [word]
    by_cases enough : sourceHeight (.apply head args) ≤ depth
    · have done : completedAt qualified depth (.apply head args) =
          some (EvaluationPremiseMachine.run (table p.presentation) (.apply head args)) :=
        (completedAt_iff (qualified := qualified)).mpr ⟨enough,rfl⟩
      simp only [terminal,word',Bool.false_eq_true,ite_false,done]
      cases EvaluationPremiseMachine.run (table p.presentation) (.apply head args)
      · by_cases ready : p.interface.accepts mode (.apply head args) = true <;>
          simp [valueOffer,ready,word,Nat.not_lt.mpr enough]
      · simp [word,Nat.not_lt.mpr enough]
    · simp [terminal,word',completedAt,enough,word,Nat.lt_of_not_ge enough]

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
