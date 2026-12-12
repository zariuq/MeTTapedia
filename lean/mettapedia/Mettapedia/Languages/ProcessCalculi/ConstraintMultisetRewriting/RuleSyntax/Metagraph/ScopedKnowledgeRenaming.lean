module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeOriginalRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportGuards

/-! # Follow live knowledge through a consistent change of activation names
The same permutation acts on both operands and every outstanding equality
and disequality. It fixes object-binder indices. Agreement of complete
permissions does not require the two solvers to generate identical helpers
or consume the same budget. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Renaming
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (mapProblem)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (action futures roots reads observe_action)
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open ScopedTransfers.Live (Key observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures

theorem feasible_renamed (π : Equiv.Perm Nat) (K : Facts D) : Feasible (renameFacts π K) ↔ Feasible K := by
  constructor
  · rintro ⟨Y,t,h,sol⟩
    exact ⟨Y,t,(futures π).symm h,(holds_future π _ K).mp (by simpa using sol)⟩
  · rintro ⟨Y,t,h,sol⟩; exact ⟨Y,t,futures π h,(holds_future π h K).mpr sol⟩

theorem grants_renamed (π : Equiv.Perm Nat) (K : Facts D) (q : Query D) (m : Mode) :
    Grants (renameFacts π K) (renameQuery π q) m ↔ Grants K q m := by
  cases m <;> simp only [Grants,possible_renamed]

theorem add_renamed (π : Equiv.Perm Nat) (K extra : Facts D) :
    (renameFacts π K).add (renameFacts π extra)=renameFacts π (K.add extra) := by
  simp [renameFacts,Facts.add,mapProblem]

def request (π : Equiv.Perm Nat) (req : Cut.Request D) : Cut.Request D :=
  ⟨renameFacts π req.matching,renameFacts π req.tells,req.timing,req.guards.map (fun g => (g.1,renameQuery π g.2))⟩

theorem full_renamed (π : Equiv.Perm Nat) (K : Facts D) (req : Cut.Request D) :
    Cut.full (renameFacts π K) (request π req) = renameFacts π (Cut.full K req) := by
  simp only [Cut.full,request,add_renamed]

theorem ask_renamed (π : Equiv.Perm Nat) (K : Facts D) (req : Cut.Request D) :
    Cut.ask (renameFacts π K) (request π req) = renameFacts π (Cut.ask K req) := by
  rcases req with ⟨m,t,time,checks⟩; cases time <;> simp only [request,Cut.ask,Cut.full,add_renamed]

theorem licensed (π : Equiv.Perm Nat) (K : Facts D) (req : Cut.Request D) :
    Cut.Licensed (renameFacts π K) (request π req) ↔ Cut.Licensed K req := by
  unfold Cut.Licensed
  rw [full_renamed,ask_renamed,feasible_renamed]
  simp only [request,List.forall_mem_map,grants_renamed]

def permits (K : Facts D) : List (Cut.Request D) → Prop
  | [] => True
  | req::more => Cut.Licensed K req ∧ permits (Cut.full K req) more

theorem permits_renamed (π : Equiv.Perm Nat) (K : Facts D) (reqs : List (Cut.Request D)) :
    permits (renameFacts π K) (reqs.map (request π)) ↔ permits K reqs := by
  induction reqs generalizing K with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,permits,licensed,full_renamed,ih]

variable [DecidableEq S.Srt]
local instance readingSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

/-- The operands themselves are read from the current typed addresses,
not assumed to be previously classified or syntactically identical. -/
theorem operands (π : Equiv.Perm Nat) (s : ScopedOccurrences.Roots (S:=Ext S D) outer) (a b : Key (Ext S D) O) :
    run (observed (roots π s)) (Publication.compareParts a b) =
    let old := run (observed s) (Publication.compareParts a b)
    ⟨old.answer.map (renameQuery π),reads π old.reads⟩ := by
  simp only [Publication.compareParts,run,observe_action]
  cases x : observed s a with
  | none => rfl
  | some left =>
    rcases left with ⟨h,x⟩
    simp only [ScopedOpening.Export.reply,Option.map_some,run,observe_action π]
    cases y : observed s b with
    | none => rfl
    | some right => rcases right with ⟨k,y⟩; rfl

variable [∀ s, DecidableEq (S.Op s)]
theorem two_solvers (π : Equiv.Perm Nat) (K : Facts D) (req : Cut.Request D)
    (a : ContextualFrameWorklist.Result (Cut.full K req).equal)
    (b : ContextualFrameWorklist.Result (Cut.ask K req).equal)
    (a' : ContextualFrameWorklist.Result (Cut.full (renameFacts π K) (request π req)).equal)
    (b' : ContextualFrameWorklist.Result (Cut.ask (renameFacts π K) (request π req)).equal)
    (n m : Nat) (l : Cut.decision K req a b n ≠ .unknown)
    (r : Cut.decision (renameFacts π K) (request π req) a' b' m ≠ .unknown) :
    Cut.decision K req a b n=.allow ↔ Cut.decision (renameFacts π K) (request π req) a' b' m=.allow :=
  (Cut.exact_of_decided (Cut.decision_valid ..) l).trans ((licensed π K req).symm.trans
    (Cut.exact_of_decided (Cut.decision_valid ..) r).symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Renaming
