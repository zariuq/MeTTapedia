module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAgreement
public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidenceControls

/-! # Independent opening supplies in a nested original clause search
A callable outer head enters the existing clause runner again. The inner
clause receives a private variable from the outer activation. It yields
twice across a body write; the outer result exposes that still-open part.
The two runs differ in their first name and their two reporter tickets. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameControls
open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol
open IntrinsicTypeFacts (TypeTerm signature named)
open ClauseHeadEvidenceControls (Goal World engine)
open MainlineClauseExecution
open MainlineBodyPlanning (Clause)
open MainlineOpenTypeGuard (Bindings)
open ClauseHeadEvidence (Event Site marked enriched)
open ClauseHeadFrameAlignment

structure Here where
  invocation : Invocation
  world : World
abbrev E := Sum (Event Here) String
abbrev Plan := Clause Goal Empty

def tailTerm := IndependentTypeOutput.row [named "answer",.var 0,.var 1]
def outer : Plan :=
  ⟨⟨"outer",[.var 0],[.choices],[.var 1]⟩,.evaluated,[],
    ⟨[.primitive (.write "published")],.value tailTerm,[]⟩,.keep (.value tailTerm)⟩
def inner : Plan :=
  ⟨⟨"inner",[.var 0,.var 1],[.choices],[]⟩,.evaluated,[],
    ⟨[],.value (.var 1),[]⟩,.keep (.value (.var 1))⟩
def program : List (Nat × Plan) := [(2,outer),(7,inner)]
def lookup (i : Nat) : Option Plan := program.lookup i

def invoke (src : Services Goal Empty World String E) (call : Invocation) :=
  offer 96 (enriched (fun w => Here.mk call w) call.observed src) (fun _ => marked program)
    call.retained call.head call.args call.destination

def outerEngine (parent : Invocation) (childTicket : Nat) : Services Goal Empty World String E :=
  let base := engine (Sum.inr : String → E)
  {base with goal := fun opening g => match g with
    | .primitive op => base.goal opening (.primitive op)
    | .choices => fun b ok next saved fault pause s =>
      let privatePart : TypeTerm := .var (opening 1)
      let child : Invocation := ⟨[parent.ticket],childTicket,named "inner",
        [b.applyTerm (.var (opening 0)),privatePart],parent.args ++ [privatePart],none⟩
      invoke base child
        (fun answer more w => ok (Subst.comp answer.bindings b) more w)
        next saved fault pause s}

def source (firstName rootTicket innerTicket : Nat) :=
  let top : Invocation := ⟨[],rootTicket,named "outer",[.var 40],[.var 40],none⟩
  Offers.observe (fun value _ => value) (fun d s => MainlineOpenApplication.Exit.constraintDelay s.world d)
    (invoke (outerEngine top innerTicket) top) ⟨[],firstName⟩

def reports (first root child : Nat) : List (Event Here) :=
  (source first root child).effects.filterMap fun e => match e with | .inl a => some a | _ => none

def readPacket (e : Event Here) : Option (Packet World) :=
  packet lookup e.cut.invocation
    ⟨e.slot,e.site,e.firstName,⟨e.cut.world,[]⟩,e.projection⟩
def word (first root child : Nat) := (reports first root child).mapM readPacket

def fixed : State := (seed [(40,40)] []).getD initial

theorem fixed_known : Known fixed [(40,40)] [] := by
  cases h : seed [(40,40)] [] with
  | none => simp [seed,Mettapedia.Util.IncrementalNameAlignment.extend,Mettapedia.Util.IncrementalNameAlignment.add,
      Mettapedia.Util.IncrementalNameAlignment.empty] at h
  | some s => simpa [fixed,h] using seed_known h

def compare? (left right : Option (List (Packet World))) : Option Bool := do
  let a ← left
  let b ← right
  return (scan fixed a b).isSome

theorem original_runs :
    (reports 100 8 9).map (fun e => (e.slot,e.site)) =
      [(2,.goal 0 .call),(7,.goal 0 .call),(7,.goal 0 .yield),(7,.beforeBody),(2,.goal 0 .yield),
       (2,.beforeBody),(2,.goal 0 .redo),(7,.goal 0 .redo),(7,.goal 0 .yield),(7,.beforeBody),
       (2,.goal 0 .yield),(2,.beforeBody),(2,.goal 0 .redo),(7,.goal 0 .redo),(7,.goal 0 .next),
       (2,.goal 0 .next)] ∧
    (source 100 8 9).answers.map (·.value) =
      List.replicate 2 (IndependentTypeOutput.row [named "answer",named "cooked",.var 101]) := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameControls

