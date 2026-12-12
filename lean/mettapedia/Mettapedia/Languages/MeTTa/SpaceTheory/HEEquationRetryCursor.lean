module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedEquationCommit
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission

/-! # Entry, original retry and exhaustion of one HE equation lookup

The retained word is the original completed lookup, not a second run.
A citation identifies an external lookup ticket as well as coordinates
inside the word. The caller owns the freshness and lifetime of its tickets.
No witness here forces evaluation of an alternative an evaluator discarded. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRetryCursor
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open RecursiveMachine.Contextual (LocalStepWith)
open Mettapedia.Machines.Cursor
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery (run)
open HEAddressedEquationBranch HEStampedEquationOrigins HEPinnedEquationCommit
variable {C : Type}

structure Invocation where
  ticket : Lookup
  entry : StampedSnapshots.Reader
  call : Call
  offers : List Offer

def enter (s : StampedSnapshots.Store Atom) (ticket : Lookup) (c : Call) (keep : List String) (seed fuel : Nat) :=
  (HEEquationEmission.captureAtEmission (entries s (StampedSnapshots.start s)) c keep seed fuel).map
    (fun os => Invocation.mk ticket (StampedSnapshots.start s) c os)

def cut (call : Invocation) (i : Nat) : Option (Offer × List Offer) :=
  match call.offers.drop i with
  | [] => none
  | o::rest => some (o,rest)

theorem cut_exact (call : Invocation) (i : Nat) (o : Offer) (rest : List Offer) :
    cut call i = some (o,rest) ↔ ∃ pre, pre.length=i ∧ call.offers = pre++o::rest := by
  constructor
  · intro yes
    cases h : call.offers.drop i with
    | nil => simp [cut,h] at yes
    | cons h0 tail =>
      obtain ⟨rfl,rfl⟩ : h0=o ∧ tail=rest := by simpa [cut,h] using yes
      have within : i ≤ call.offers.length := by
        by_contra! less
        rw [List.drop_eq_nil_of_le (Nat.le_of_lt less)] at h
        cases h
      exact ⟨call.offers.take i,by simp [within],by rw [← h,List.take_append_drop]⟩
  · rintro ⟨pre,rfl,parts⟩; simp [cut,parts]

theorem end_exact (call : Invocation) (i : Nat) : cut call i = none ↔ call.offers.length ≤ i := by
  cases h : call.offers.drop i with
  | nil => simp [cut,h,List.drop_eq_nil_iff.mp h]
  | cons o rest =>
    have within : ¬call.offers.length ≤ i := fun le => by rw [List.drop_eq_nil_of_le le] at h; cases h
    simp [cut,h,within]

theorem entered {s ticket c keep seed fuel call} (ok : enter s ticket c keep seed fuel = some call) :
    call.ticket=ticket ∧ call.call=c ∧ call.entry=StampedSnapshots.start s ∧ capture (entries s (StampedSnapshots.start s)) c keep seed fuel = some call.offers := by
  obtain ⟨os,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,rfl,rfl,by simpa only [HEEquationEmission.capture_exact] using yes⟩

/-- Evidence required of an original word, irrespective of how its legal
fresh frames are spelled. Selection order and occurrence identity are
both retained. The ticket is issued at this entry, not inferred from data. -/
structure Original (s : StampedSnapshots.Store Atom) (ticket : Lookup) (c : Call) (call : Invocation) : Prop where
  owner : call.ticket=ticket
  caller : call.call=c
  time : call.entry=StampedSnapshots.start s
  frontier : EquationFrontierRel (space (entries s (StampedSnapshots.start s)))
    (c.expected::c.live) c.original.erase c.activation.bindings (call.offers.map Offer.work)
  citations : ∀ o ∈ call.offers, (entries s (StampedSnapshots.start s))[o.work.position]? = some (o.slot,raw o.work)

theorem enter_sound {s ticket c keep seed fuel call} (ok : enter s ticket c keep seed fuel = some call) :
    Original s ticket c call := by
  obtain ⟨owner,caller,time,yes⟩ := entered ok
  obtain ⟨word,slots⟩ := work_word yes
  exact ⟨owner,caller,time,query_sound word,slots⟩

inductive Verdict where
  | endOfOffers
  | wrongCitation
  | unavailable
  | refused
  | published (world : LiveAddressed.Checked.World Citation)

/-- The owned case already carries the original schema. The borrowed case
consults the retained reader at the original slot, not the current guest
declaration index. An unavailable retained object yields no comparison. -/
def checkFrom (call : Invocation) (i : Nat) (source : Offer → Option Atom)
    (p : Completed.Policy) (out : Frame) (guest : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (k : EquationStore Tree) (claim : Citation) : Verdict :=
  match cut call i with
  | none => .endOfOffers
  | some (o,rest) =>
    if claim ≠ cite call.ticket i o then .wrongCitation else
      match source o with
      | none => .unavailable
      | some a => if a ≠ raw o.work then .unavailable else
          match publish call.ticket i o rest a call.call p out guest dst q writer k claim with
          | none => .refused
          | some world => .published world

def owned (o : Offer) : Option Atom := some (raw o.work)
def borrowed (s : StampedSnapshots.Store Atom) (r : StampedSnapshots.Reader) (o : Offer) : Option Atom :=
  if o.slot < r.ceiling then (StampedSnapshots.atTime s r.time o.slot).map Prod.snd else none

private theorem historical_offers {m : StampedSnapshots.Machine Atom} (events : List (StampedSnapshots.Event Atom))
    {ticket c call} (opened : Original m.store ticket c call)
    (o : Offer) (member : o ∈ call.offers) :
    borrowed (StampedSnapshots.run m events).1.store (StampedSnapshots.start m.store) o = owned o := by
  have valid : StampedSnapshots.Admissible m.store (StampedSnapshots.start m.store) := ⟨le_rfl,le_rfl⟩
  have at_ := opened.citations o member
  rw [← (historical m events valid).2] at at_
  obtain ⟨inside,preserved⟩ := (mem_entries ..).mp (List.mem_of_getElem? at_)
  simp [borrowed,inside,preserved,owned]

private theorem check_if_same (call : Invocation) (i : Nat) {a b : Offer → Option Atom}
    (evidence : ∀ o ∈ call.offers, a o=b o)
    (p : Completed.Policy) (out : Frame) (guest : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) (k claim) :
    checkFrom call i a p out guest dst q writer k claim = checkFrom call i b p out guest dst q writer k claim := by
  cases h : cut call i with
  | none => simp [checkFrom,h]
  | some pair =>
    obtain ⟨o,rest⟩ := pair
    obtain ⟨pre,_,parts⟩ := (cut_exact ..).mp h
    simp only [checkFrom,h,evidence o (by simp [parts])]

/-- A borrowed reader is identified at opening, not labelled retrospectively
at retry. The native caller must own the live pin for this handle. -/
inductive Backing where
  | ownedWord
  | lost
  | pinned (ticket : Lookup) (entry : StampedSnapshots.Reader) (store : StampedSnapshots.Store Atom)

def check (call : Invocation) (i : Nat) (backing : Backing) :=
  checkFrom (C:=C) call i (match backing with
    | .ownedWord => owned
    | .lost => fun _ => none
    | .pinned who reader store => if who = call.ticket ∧ reader = call.entry then borrowed store reader else fun _ => none)

theorem historical_checks {m : StampedSnapshots.Machine Atom} (events : List (StampedSnapshots.Event Atom))
    {ticket c call} (opened : Original m.store ticket c call)
    (i : Nat) (p : Completed.Policy) (out : Frame) (guest : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) (k claim) :
    check call i (.pinned ticket (StampedSnapshots.start m.store) (StampedSnapshots.run m events).1.store)
      p out guest dst q writer k claim = check call i .ownedWord p out guest dst q writer k claim := by
  simp only [check,opened.owner,opened.time,and_self,ite_true]
  exact check_if_same call i (historical_offers events opened) p out guest dst q writer k claim

/-- An original offer reached after any prefix, including after retirement
of its declaration. Supply its actual guest state and write authority;
neither is taken from a historical snapshot. -/
theorem retry_exact {m : StampedSnapshots.Machine Atom} (events : List (StampedSnapshots.Event Atom))
    {ticket c call} (opened : Original m.store ticket c call)
    (i : Nat) (o : Offer) (rest : List Offer) (selected : cut call i = some (o,rest))
    (svc : ArgumentService) (now : Space) (d : Spec.Eval.GroundedDispatch) (casts : CastLookup)
    (p : Completed.Policy) (out : Frame) (guest final : Store Nat) (dst : Address Nat)
    (q : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (k : EquationStore Tree) (claim : Citation) (consistent : ground.Models (a:=()) (b:=()) () k) :
    let b := branch c p out o rest
    let pins := bank o.slot (raw o.work)
    (HEAddressedEquationBranch.ready p c o.work out ∧ ∃ next,
      check call i (.pinned ticket (StampedSnapshots.start m.store) (StampedSnapshots.run m events).1.store)
        p out guest dst q writer k claim = .published next ∧ next.storage = RetainedSpace.join pins final) ↔
      claim = cite ticket i o ∧
      LocalStepWith svc now d casts p (.work (pending c (o.work::rest.map Offer.work)),c.stack)
        (.work (producer p c o.work out),later c (rest.map Offer.work)) ∧
      (TracedFiringPolicy.decision q guest dst).answer.2 = some b.old ∧
      (run (StrategyReads.store guest) (writer (.put dst b.next))).answer = true ∧
      apply? guest (.put dst b.next) = some final := by
  intro b pins
  rw [historical_checks events opened]
  simp only [check,checkFrom,selected,opened.owner,opened.caller,owned,ne_eq,not_true_eq_false,ite_false]
  by_cases same : claim = cite ticket i o
  · subst claim
    have spec := selected_exact ticket i o rest c svc now d casts p out guest final dst q writer k (cite ticket i o) consistent
    dsimp only at spec
    cases h : publish ticket i o rest (raw o.work) c p out guest dst q writer k (cite ticket i o) <;>
      simpa [h,b,pins] using spec
  · simp [same]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRetryCursor
