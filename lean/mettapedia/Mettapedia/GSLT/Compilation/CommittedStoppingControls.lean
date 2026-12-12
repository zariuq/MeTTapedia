module

public import Mettapedia.GSLT.Compilation.CommittedStopping
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls

/-! # Observing restriction exchange and communication in the compiled π program

The positive word records the swapped process as an intermediate commit.
Under the capture reading, the swapped two-name output cannot appear even
as an intermediate observation of a finite run from its test source.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.CommittedStoppingControls
open Mettapedia.GSLT.Compilation.Uniform
open TypedEquationsPiCalculus (piCore piDeclaredCanonical pi_compiledGSLT)
open DeclaredExchangeControls (written swapped communicated exchange_communicates piCapture capture_compiledGSLT
  capture_never_exchanges)
open DemandTransformation (current runRules AtRow Moves)
open DemandRules (premiseRelations)
open EquationRules (placeRow moves clausesOf)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (pi)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (exchangeSource exchangedSource)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

private theorem exchange_word :
    ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
      EquationRules.compile (withCoreDeclarations pi piCore) [] = .ok (runRules program moves) ∧
      ∃ final, DemandCommitTraces.Word (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        {current (placeRow [] procSort written)} [placeRow [] procSort swapped,placeRow [] procSort communicated] final ∧
        AtRow (premiseRelations RelationEnv.empty piDeclaredCanonical) program (placeRow [] procSort communicated) final := by
  obtain ⟨p,hp,_,first,second,_⟩ := exchange_communicates
  obtain ⟨q,hq,compiled,_⟩ := pi_compiledGSLT
  obtain rfl := Except.ok.inj (hp.symm.trans hq)
  refine ⟨p,hp,compiled,(DemandCommitTraces.trace_iff (CommittedStopping.initialized _ p _) _ _).mp ?_⟩
  exact .cons ⟨first,rfl⟩ (.cons ⟨second,rfl⟩ (.nil _))

theorem exchange_then_comm :
    ∃ program, EquationRules.compile (withCoreDeclarations pi piCore) [] = .ok (runRules program moves) ∧
      ∃ final, DemandCommitTraces.Word (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        {current (placeRow [] procSort written)} [placeRow [] procSort swapped,placeRow [] procSort communicated] final ∧
        AtRow (premiseRelations RelationEnv.empty piDeclaredCanonical) program (placeRow [] procSort communicated) final := by
  obtain ⟨p,_,compiled,run⟩ := exchange_word
  exact ⟨p,compiled,run⟩

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (ReadsBag)

/-- Any physical representation of the written process can perform the two
observable commits in order, using fresh identities for produced occurrences. -/
theorem physical_exchange_then_comm {O : Type} [DecidableEq O] [Infinite O] :
    ∃ program, EquationRules.compile (withCoreDeclarations pi piCore) [] = .ok (runRules program moves) ∧
      ∀ start : SState O, ReadsBag start {current (placeRow [] procSort written)} →
        ∃ finish, DemandCommitTraces.Occurrences.Observed (premiseRelations RelationEnv.empty piDeclaredCanonical)
          program moves start [placeRow [] procSort swapped,placeRow [] procSort communicated] finish := by
  obtain ⟨p,clauses,compiled,_,word,_⟩ := exchange_word
  refine ⟨p,compiled,?_⟩
  intro start represented
  obtain ⟨finish,run,_⟩ := DemandCommitTraces.Occurrences.lift_word
    (EquationRules.clausesOf_spec clauses).2.2.2 represented (CommittedStopping.initialized _ p _) word
  exact ⟨finish,run⟩

private theorem seen_reached {X : Type*} {next : X → X → Prop} {u v x : X} {w : List X}
    (path : ComputationQuotient.Split.Trace (fun l a b => next a b ∧ b = l) u w v) (seen : x ∈ w) :
    Relation.ReflTransGen next u x := by
  induction path with
  | nil => cases seen
  | cons edge _ ih =>
    rcases List.mem_cons.mp seen with atNext | later
    · exact (edge.2.trans atNext.symm) ▸ Relation.ReflTransGen.single edge.1
    · exact (ih later).head edge.1

theorem capture_never_publishes_swap :
    ∃ program, EquationRules.compile piCapture [] = .ok (runRules program moves) ∧
      ∀ (word : List Expr) final, DemandCommitTraces.Word (premiseRelations RelationEnv.empty piCapture) program moves
        {current (placeRow [] procSort exchangeSource)} word final → placeRow [] procSort exchangedSource ∉ word := by
  obtain ⟨p,hp,_,never⟩ := capture_never_exchanges
  obtain ⟨q,hq,compiled,_⟩ := capture_compiledGSLT
  obtain rfl := Except.ok.inj (hp.symm.trans hq)
  refine ⟨p,compiled,?_⟩
  intro word final run seen
  obtain ⟨_,path,_⟩ := DemandCommitTraces.read_word (CommittedStopping.initialized _ p _) run
  exact never (seen_reached path seen)

end Mettapedia.GSLT.Compilation.CommittedStoppingControls
