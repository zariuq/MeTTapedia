import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveEquationCommit
import Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedDeclarationSpace

/-! # Resuming an original equation alternative after its declaration is gone
The branch comes from the already opened offer word, not from re-running the
matcher at retry. A sparse source slot and the emitted ordinal are separate.
Only the private retained read is added to the physical checker; the guest
sees exactly its current storage, including later additions and removals. -/
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedEquationCommit
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open RecursiveMachine.Contextual (LocalStepWith)
open Mettapedia.Machines.Cursor
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open HEAddressedEquationBranch HELiveEquationCommit HEStampedEquationOrigins
variable {C : Type}

/-- The lookup owner supplies a unique live ticket for this original call.
The two ordinals do not replace the identity of this lookup. -/
structure Lookup where
  owner : Nat
  serial : Nat
  deriving DecidableEq, Repr

structure Citation where
  lookup : Lookup
  emitted : Nat
  declaration : Nat
  slot : Nat
  deriving DecidableEq, Repr

def cite (lookup : Lookup) (emitted : Nat) (o : Offer) : Citation :=
  ⟨lookup,emitted,o.work.position,o.slot⟩

def bank (slot : Nat) (a : Atom) : Store Nat :=
  ⟨{slot},fun _ => atomCode a⟩

def branch (c : Call) (p : Completed.Policy) (out : Frame) (o : Offer) (rest : List Offer) : Branch :=
  ⟨c,o.work,rest.map Offer.work,out,p⟩

theorem original_focus {b : Branch} {i dst s t k} {q : TracedFiringPolicy.Strategy Nat C}
    {permit : Write Nat → StrategyReads.Q Nat Bool}
    (commit : LiveAddressed.Commit s k (candidate b i dst q permit) t) :
    (TracedFiringPolicy.decision q s dst).answer.2 = some b.old := by
  let f := candidate b i dst q permit
  let mode := TracedFiringPolicy.placement q s
  let view := entered mode () k s
  obtain ⟨scope,action,sol⟩ := commit.ready.2.2.2.1
  have matched := Firing.take_solved (s:=view) f.plan.event sol
    (p:=b.old) (o:=Slot.site dst) (by exact List.mem_cons_self)
  change b.old = (RulePositions.probe mode (s.label dst.1) dst.2).getD _ at matched
  have demand := commit.demanded
  change (TracedFiringPolicy.decision q s dst).answer.2.isSome = true at demand
  rw [TracedFiringPolicy.decision_exact] at demand ⊢
  dsimp only at demand ⊢
  split at demand <;> rename_i mem
  · rw [ite_eq_left mem]
    change ((RulePositions.probe mode _ _).filter _).isSome = true at demand
    change (RulePositions.probe mode _ _).filter _ = some _
    cases h : RulePositions.probe mode (s.label dst.1) dst.2 with
    | none => simp [h] at demand
    | some v => simp only [h,Option.getD_some] at matched
                rw [h] at demand
                simp_all [Option.filter_some]
  · cases demand

/-- Use a single original per-branch HE unifier and a selected physical
firing. The checker reads the saved original at its own address. -/
def publish (lookup : Lookup) (ordinal : Nat) (o : Offer) (rest : List Offer) (decl : Atom)
    (c : Call) (p : Completed.Policy) (out : Frame) (guest : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (permit : Write Nat → StrategyReads.Q Nat Bool)
    (k : EquationStore Tree) (claim : Citation) :=
  if claim ≠ cite lookup ordinal o then none else
    let b := branch c p out o rest
    let f := candidate b (RetainedSpace.savedId o.slot) (RetainedSpace.liveAt dst)
      (RetainedSpace.strategy q) (RetainedSpace.writer permit)
    LiveAddressed.Checked.fire f claim ⟨k,RetainedSpace.join (bank o.slot decl) guest,[]⟩

theorem selected_exact (lookup : Lookup) (ordinal : Nat) (o : Offer) (rest : List Offer) (c : Call)
    (svc : ArgumentService) (now : Space) (d : Spec.Eval.GroundedDispatch) (casts : CastLookup)
    (p : Completed.Policy) (out : Frame) (guest final : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (permit : Write Nat → StrategyReads.Q Nat Bool)
    (k : EquationStore Tree) (claim : Citation) (consistent : ground.Models (a:=()) (b:=()) () k) :
    let b := branch c p out o rest
    let pins := bank o.slot (raw o.work)
    (HEAddressedEquationBranch.ready p c o.work out ∧
        ∃ next, publish lookup ordinal o rest (raw o.work) c p out guest dst q permit k claim = some next ∧
          next.storage = RetainedSpace.join pins final) ↔
      claim = cite lookup ordinal o ∧
      LocalStepWith svc now d casts p (.work (pending c (o.work::rest.map Offer.work)),c.stack)
        (.work (producer p c o.work out),later c (rest.map Offer.work)) ∧
      (TracedFiringPolicy.decision q guest dst).answer.2 = some b.old ∧
      (run (StrategyReads.store guest) (permit (.put dst b.next))).answer = true ∧
      apply? guest (.put dst b.next) = some final := by
  intro b pins
  rw [schedules_iff]
  let st := RetainedSpace.join pins guest
  let src := RetainedSpace.savedId o.slot
  let dst' := RetainedSpace.liveAt dst
  let policy := RetainedSpace.strategy q
  let writer := RetainedSpace.writer permit
  let plan := candidate b src dst' policy writer
  let start : LiveAddressed.Checked.World Citation := ⟨k,st,[]⟩
  have origin : st.read (src,[]) = some b.decl := by
    change (RetainedSpace.join (bank o.slot (raw o.work)) guest).read (RetainedSpace.savedId o.slot,[]) = _
    rw [RetainedSpace.read_pin]; simp [bank,Store.read,part?,b,branch,Branch.decl]
  have gate := congrArg Prod.snd (RetainedSpace.decision_exact pins guest q dst)
  have allow := RetainedSpace.writer_live pins guest permit dst b.next
  have edit : apply? st (.put dst' b.next) = some (RetainedSpace.join pins final) ↔
      apply? guest (.put dst b.next) = some final := by
    rw [RetainedSpace.put_live]
    change (apply? guest (.put dst b.next)).map _ = (some final).map (RetainedSpace.join pins) ↔ _
    exact Option.map_inj_right (fun _ _ h => RetainedSpace.join_injective pins h)
  by_cases same : claim = cite lookup ordinal o
  · simp only [publish,same,ne_eq,not_true_eq_false,ite_false,true_and]
    constructor
    · rintro ⟨valid,n,yes,eq⟩
      have tr : LiveAddressed.Checked.Transition plan _ start n := (LiveAddressed.Checked.fire_exact ..).mp yes
      have commit := tr.commit
      have focus := original_focus commit
      have actual := (transfer_exact b src dst' policy writer st n.storage k origin (RetainedSpace.apart o.slot dst.1)
        focus consistent).mp commit
      exact ⟨valid,gate.symm.trans focus,allow.symm.trans actual.1,edit.mp (eq ▸ actual.2)⟩
    · rintro ⟨valid,focus,right,copy⟩
      have commit := (transfer_exact b src dst' policy writer st (RetainedSpace.join pins final) k origin
        (RetainedSpace.apart o.slot dst.1) (gate.trans focus) consistent).mpr ⟨allow.trans right,edit.mpr copy⟩
      let target : LiveAddressed.Checked.World Citation :=
        ⟨k++LiveAddressed.delta st plan,RetainedSpace.join pins final,[(cite lookup ordinal o,LiveAddressed.reads st plan)]⟩
      exact ⟨valid,target,(LiveAddressed.Checked.fire_exact ..).mpr ⟨commit,rfl,rfl⟩,rfl⟩
  · simp [publish,same]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedEquationCommit
