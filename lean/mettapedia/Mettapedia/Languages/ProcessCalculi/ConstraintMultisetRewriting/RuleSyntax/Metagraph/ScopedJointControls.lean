module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointTemplates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportChainControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeControls

/-! # Producers with separate activations, a dependent guard and a delayed exclusion
A excludes red for its exported unknown; B binds its export to red. C
reads A below a binder, requires the difference, and links its own export
to A. A separate live atom, two constraints, and an older receipt retain
names not available for a new activation. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.JointSpecimen
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext Body)
open ScopedOpening.Controls (Slot D E T S scope localAr sharedAr blank caller exportAt)
open ScopedOpening.Export (action query NaturalAt)
open ScopedOpening.Activation (key)
open Activations (Respects)
open Mettapedia.Machines.ReadOnlyQuery (Program)
local instance baseEq : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance extEq : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)
local instance baseHeadEq (s : S.Srt) : DecidableEq (S.Op s) := inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)

inductive Job | a | b | c | depends | clash | forward | old | pre | post deriving DecidableEq, BEq, Repr
def recipe : Job → ScopedOpening.Chain.R
  | .a | .forward => ScopedOpening.Chain.producer ScopedOpening.Chain.aPath
  | .b | .depends | .clash | .pre | .post => ScopedOpening.Chain.producer ScopedOpening.Chain.bPath
  | .c => ScopedOpening.Chain.consumer
  | .old => {ScopedOpening.Chain.producer [0,0] with us := .cons (.var .zero) .nil}
def catalogue : ScopedOpening.Export.Catalogue localAr sharedAr Nat Job := ⟨fun _ => .matcher,recipe⟩
abbrev TX := Ext S T
def red {Γ : Ctx S} : Term TX Γ () := .op (.inl .constant) .nil
def blue {Γ : Ctx S} : Term TX Γ () := .op (.inl .pair) (.cons red (.cons red .nil))
def fresh {Γ : Ctx S} : Term TX Γ () := .op (.inr (.mk (.inl .output))) .nil
def shared {Γ : Ctx S} : Term TX Γ () := .op (.inr (.mk (.inr 8))) .nil
def formal : Term TX scope () := .op (.inr (.mk (.inl .matcher))) (.cons (.var .zero) .nil)
def eqn {V : Type} {d : V → MetaArity S} {Γ : Ctx S} (p q : Term (Ext S d) Γ ()) : Query d := (observe p,observe q)
def empty {V : Type} {d : V → MetaArity S} : Facts d := ⟨[],[]⟩

def template : Job → Cut.Request T
  | .a => ⟨empty,⟨[eqn (Γ:=[]) shared red],[eqn (Γ:=[]) fresh red]⟩,.afterTells,[]⟩
  | .b => ⟨empty,⟨[eqn (Γ:=[]) fresh red],[]⟩,.afterTells,[]⟩
  | .c => ⟨empty,empty,.beforeTells,[(.equal,eqn formal formal)]⟩
  | .depends => ⟨empty,empty,.beforeTells,[(.equal,eqn (Γ:=[]) shared red)]⟩
  | .clash => ⟨empty,⟨[eqn (Γ:=[]) shared blue],[]⟩,.afterTells,[]⟩
  | .pre => ⟨empty,⟨[eqn (Γ:=[]) fresh red],[]⟩,.beforeTells,[(.equal,eqn (Γ:=[]) fresh red)]⟩
  | .post => ⟨empty,⟨[eqn (Γ:=[]) fresh red],[]⟩,.afterTells,[(.equal,eqn (Γ:=[]) fresh red)]⟩
  | _ => ⟨empty,empty,.beforeTells,[]⟩

abbrev Captured := Body D (localAr Slot.matcher)
def packet (i : Job) (n : Nat) (b : Captured) := Activations.Template.packet Slot.matcher n b (template i)
def addC (n : Nat) (b : Captured) (v : Observation S D) : Cut.Request D :=
  let p := packet .c n b
  {p with
    tells := ⟨(observe (exportAt (Γ:=[(),()]) n),v)::p.tells.equal,p.tells.apart⟩
    guards := (.different,(v,observe (ScopedOpening.Controls.marker (Γ:=[(),()]) .left)))::p.guards}
def literalGuard (n : Nat) (b : Captured) : Cut.Request D :=
  {packet .forward n b with guards := [(.equal,eqn (Γ:=[]) (exportAt 22) (exportAt 22))]}

def extract (i : Job) (n : Nat) (b : Captured) : ScopedTransfers.Live.Q E Nat (Option (Cut.Request D)) :=
  match i with
  | .c => Activations.Template.fromPart ScopedOpening.Chain.leftPort (addC n b)
  | .forward => .pure (some (literalGuard n b))
  | _ => .pure (some (packet i n b))
def book : Activations.Program localAr sharedAr Nat Job := ⟨catalogue,extract⟩

private theorem paction (π : Equiv.Perm Nat) (i : Job) (n : Nat) (b : Captured) :
    Renaming.request π (packet i n b) = packet i (π n) (instantiate (action π) b) :=
  Activations.Template.packet_action π Slot.matcher n b (template i)

private theorem caction (π : Equiv.Perm Nat) (n : Nat) (b : Captured) (v : Observation S D) :
    addC (π n) (instantiate (action π) b) (instantiateObservation (action π) v) = Renaming.request π (addC n b v) := by
  unfold addC
  dsimp only
  rw [← paction π .c n b]
  rfl

def pinned : Job → Finset Nat | .forward => {22} | _ => ∅

theorem lawful (π : Equiv.Perm Nat) (i : Job) (fix_ : NameAlignment.Fixes π (pinned i)) : Respects book π i := by
  constructor
  · cases i <;> first | exact ⟨rfl,fun _ _ => rfl⟩ | exact ScopedOpening.Chain.natural π 2
  · intro n body
    change extract i (π n) (instantiate (action π) body) =
      Mettapedia.Machines.ReadOnlyQuery.map (Option.map (Renaming.request π)) (query π (extract i n body))
    cases i with
    | c => exact Activations.Template.part_action π ScopedOpening.Chain.leftPort _ _ (caction π n body)
    | forward =>
      have fixed : π 22=22 := fix_ 22 (Finset.mem_singleton_self _)
      have same : instantiate (action π) (exportAt (Γ:=[]) 22) = exportAt (π 22) := rfl
      have lit : Renaming.request π (literalGuard n body) = literalGuard (π n) (instantiate (action π) body) := by
        unfold literalGuard; rw [← paction π .forward n body]
        have at_ : instantiateObservation (action π) (observe (exportAt (Γ:=[]) 22))=observe (exportAt (Γ:=[]) 22) :=
          congrArg observe (same.trans (congrArg (exportAt (Γ:=[])) fixed))
        have g : renameQuery π (eqn (Γ:=[]) (exportAt 22) (exportAt 22)) = eqn (Γ:=[]) (exportAt 22) (exportAt 22) :=
          Prod.ext at_ at_
        exact congrArg (fun q => { Renaming.request π (packet .forward n body) with guards := [(Mode.equal,q)] }) g
      exact congrArg (fun q => Mettapedia.Machines.ReadOnlyQuery.Program.pure (some q)) lit.symm
    | _ => exact congrArg (fun q => Mettapedia.Machines.ReadOnlyQuery.Program.pure (some q)) (paction π _ n body).symm

def registry (allowC : Bool) : Activations.Registry book := fun i =>
  if !allowC && i==.c then none else some ⟨pinned i,fun π => lawful π i⟩

def initialFacts : Facts D := ⟨[eqn (Γ:=[]) (exportAt 71) caller],
  [eqn (Γ:=[]) (exportAt 70) (ScopedOpening.Controls.marker .left)]⟩
def money (_ : Job × Nat) : Cut.Budget := ⟨12,12,16⟩
abbrev State := Firings.Cursor D ScopedOpening.Controls.outer (Job × Nat)
def initial : State :=
  let batch := Cut.batch initialFacts 16
  ⟨[batch],History.rebuild [batch],ScopedOpening.Chain.initial,[]⟩
def begin_ : Except Publication.Stop State := Firings.step (Activations.op book) money initial (.old,99)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.JointSpecimen
