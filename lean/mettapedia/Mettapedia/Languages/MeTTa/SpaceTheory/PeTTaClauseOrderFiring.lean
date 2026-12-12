module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder

/-! # A verified clause traversal may prepare an addressed PeTTa application
The plan covers the current head block and current head-use observations.
At an entered user call the existing publication rule still checks the
actual call position, the entry catalogue, and the proposed write.
This is selection, not execution of an RHS. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains ClosedValues
open PeTTaStoredApplication (named dispatch hits select)
open PeTTaAddressedEquationBranch (reads packet)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

theorem issued_iff (p : Prepared) (log : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom)
    (h : String) (vs : List Atom) (v : Eval.Control) :
    execute p log atoms h vs=some v ↔ shape (named atoms h)=p.heads ∧
      (∀ i name, (i,name) ∈ PeTTaHeadReplayAdmission.reads atoms h → log i name=some .data) ∧
      Eval.application (SpaceSemantics.index atoms) h vs=v := by
  rw [execute_exact]; split <;> rename_i eq
  · simp only [eq,true_and,PeTTaHeadReplayAdmission.exact]
  · simp [eq]

theorem addressed {O : Type} [DecidableEq O] (p : Prepared) (log : PeTTaHeadReplayAdmission.Recorded)
    (atoms : List Atom) (c : Eval.Configuration) (h : String) (vs : List Atom) (v : Eval.Control)
    {binds : Subst} {i : Nat} (site : c.control = .arguments binds (.function h) [] vs i)
    (io : Eval.ioHead h=false) (lib : StdLib.known h=false)
    (m : RulePositions.Policy) (s out : Store O) (origin : Nat → O) (dst : Address O)
    (can : Write O → Bool) (k : EquationStore Tree)
    (consistent : ground.Models (a:=()) (b:=()) () k)
    (pins : CataloguePublication.Pinned m s (reads origin atoms) dst) (live : dst.1 ∈ s.live)
    (focus : RulePositions.probe m (s.label dst.1) dst.2=some (packet c.control))
    (issued : execute p log atoms h vs=some v) :
    (∃ k', Fires (E:=Extensions.identity.{0,0,0,0} ground)
      (.parts m (CataloguePublication.code ((reads origin atoms).map Prod.snd) (packet c.control) (packet v)))
      ground (Interchange.state () k s) (Interchange.state () k' out) (CataloguePublication.onlyAt dst can)) ↔
      ∃ updated, can (.put dst (packet v))=true ∧ replace? (s.label dst.1) dst.2 (packet v)=some updated ∧
        out={s with label := Function.update s.label dst.1 updated} := by
  have observed := ((issued_iff ..).mp issued).2.2
  have next := (PeTTaStoredApplication.dispatch_exact atoms h vs).trans observed
  clear observed
  subst v
  have ran := PeTTaAddressedEquationBranch.schedules atoms c h vs site io lib
  have issuedStep := PeTTaAddressedEquationBranch.replay_iff atoms c h vs site io lib m s out origin dst can k consistent pins live focus
  dsimp only at issuedStep
  rw [issuedStep]
  constructor
  · rintro ⟨v,t,step,grant,pos,pub⟩
    have same := congrArg Eval.Configuration.control (Option.some.inj (ran.symm.trans step))
    change dispatch atoms h vs=v at same; subst v; exact ⟨t,grant,pos,pub⟩
  · rintro ⟨t,grant,pos,pub⟩; exact ⟨_,t,ran,grant,pos,pub⟩

theorem rejected_at_entry (atoms : List Atom) (h : String) (ns : List Nat) (w : PeTTaClauseOrder.Conflict)
    (rejected : prepare (named atoms h) ns=.conflict w) :
    Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (.expression w.arguments)=true ∧
    (gather (named atoms h) ns).filterMap (select w.arguments) ≠ hits atoms h w.arguments := by
  unfold prepare at rejected; dsimp only at rejected; split at rejected
  · split at rejected
    · cases rejected
    · rename_i candidate bad; cases rejected; exact offending_word atoms h ns bad
  · cases rejected

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder

