module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCompletion
public import Mettapedia.GSLT.Compilation.EvaluationGuardedSourceMust

/-! # A completed root menu can admit an avoiding run -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.InevitableObservation
open ClosedPremises.Reference (Goal authoredStep authoredGoal)
open ClosedPremises.Reference.Frames (Plan wordAt_apply)
open Control.LocalStrategy (inspect inspect_iff)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

/-- At a root-only word, following a self-returning contraction repeatedly
is a maximal run avoiding any value observation. Its root menu can be
fully computed on every visit. -/
theorem completed_menu_with_loop {p : EvaluationLocalWords.Program} {mode head : String}
    (plan : Plan p mode head) (qualified : ClosedPremises.Program p.presentation)
    (rootOnly : plan.visits = []) (args : List Pattern) (goal : Goal)
    (depth : Nat) (enough : sourceHeight (.apply head args) ≤ depth)
    {first : Answer} {more : List Answer}
    (observed : terminal plan qualified depth args = .root first more)
    {proof : Witness} (self : (proof,.apply head args) ∈ first :: more) :
    ¬ Inevitable (authoredStep p.interface mode) (authoredGoal p.interface mode goal) (.apply head args) := by
  let t := Pattern.apply head args
  have suffix : p.interface.word mode t = plan.ending := by
    rw [wordAt_apply,plan.authored,rootOnly]
    rfl
  have read : inspect p.interface mode t (p.interface.word mode t) = .root first more := by
    rw [suffix,←terminal_agrees plan qualified depth args (fun _ => enough)]
    exact observed
  have loop : authoredStep p.interface mode t t := ⟨first,more,proof,(inspect_iff ..).mp read,self⟩
  have missing : ¬authoredGoal p.interface mode goal t := by
    intro hit
    have returned := (inspect_iff ..).mpr hit.1
    rw [read] at returned
    cases returned
  intro inevitable
  exact ((maximal_runs_iff t).mp inevitable).1 ⟨fun _ => t,rfl,fun _ => ⟨missing,loop⟩⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
