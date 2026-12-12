module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeFirings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningControls

/-! # Live constraint controls on original typed occurrences
The guard reads two other live root atoms. The original firing edits one
port below a binder. No read is manufactured by inspecting its outcome.
The binder cases distinguish the variable outside the lambda from the
nearest variable of the lambda itself. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Specimen
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening.Controls (S E D scope lam pair marker blank input)
open ScopedOpening.Activation (key ticketRule)
open ScopedOpening.Controls (Slot)
local instance baseEq : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance extEq : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)
local instance baseHeadEq (s : S.Srt) : DecidableEq (S.Op s) :=
  inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)

def unknown {Γ : Ctx S} (n : Nat) : Term E Γ () := .op (.inr (.mk (.inr n))) .nil
def form {Γ : Ctx S} (n : Nat) (v : Term E Γ ()) : Term E Γ () :=
  .op (.inr (.mk (key n Slot.matcher))) (.cons v .nil)
def equation {Γ : Ctx S} (x y : Term E Γ ()) : Query D := (observe x,observe y)

inductive Atom | xr | xb | yr | yb | xy | xz | zy | xx | rb | compound
  | outerApart | innerApart | binderLink | project
  deriving DecidableEq, Repr

def Atom.query : Atom → Query D
  | .xr => equation (Γ:=[]) (unknown 0) (marker .left)
  | .xb => equation (Γ:=[]) (unknown 0) (marker .right)
  | .yr => equation (Γ:=[]) (unknown 1) (marker .left)
  | .yb => equation (Γ:=[]) (unknown 1) (marker .right)
  | .xy => equation (Γ:=[]) (unknown 0) (unknown 1)
  | .xz => equation (Γ:=[]) (unknown 0) (unknown 2)
  | .zy => equation (Γ:=[]) (unknown 2) (unknown 1)
  | .xx => equation (Γ:=[]) (unknown 0) (unknown 0)
  | .rb => equation (Γ:=[]) (marker .left) (marker .right)
  | .compound => equation (Γ:=[]) (pair (unknown 0) (unknown 1)) (pair (marker .left) (marker .right))
  | .outerApart => equation (Γ:=scope) (lam (form 0 (.var (.succ .zero)))) (lam (pair (.var (.succ .zero)) (marker .left)))
  | .innerApart => equation (Γ:=scope) (lam (form 0 (.var (.succ .zero)))) (lam (pair (.var .zero) (marker .left)))
  | .binderLink => equation (Γ:=scope) (form 0 (.var .zero)) (pair (form 1 (.var .zero)) (marker .left))
  | .project => equation (Γ:=scope) (form 1 (.var .zero)) (.var .zero)

def clauses (eq ne : List Atom) : Facts D := ⟨eq.map Atom.query,ne.map Atom.query⟩
def chunk (eq ne : List Atom) (fuel : Nat) : History.Batch D := Cut.batch (clauses eq ne) fuel
abbrev Roots := ScopedOccurrences.Roots (S:=E) ScopedOpening.Controls.outer
def dataStore : Roots := fun n =>
  if n=1 then some (unknown 0) else if n=2 then some (marker .left) else ScopedOpening.Controls.roots n

def readRequest (left right : Nat) (time : SetStore.AskTiming) (mode : Mode) (matched told : Facts D) :
    Publication.Extract D Nat := fun _ =>
  Mettapedia.Machines.ReadOnlyQuery.map (fun found => found.map fun q =>
    ⟨matched,told,time,[(mode,q)]⟩) (Publication.compareParts ((left,[]),([],())) ((right,[]),([],())))

def run {w : List (History.Batch D)} (book : History.Book D w) (r : Roots)
    (left right : Nat) (time : SetStore.AskTiming) (mode : Mode) (matched told : Facts D) (fuel : Cut.Budget)
    (event : Nat := 0) (activation : Nat := 99) :=
  Publication.attempt r book (ticketRule ScopedOpening.Controls.program (event,activation)) (readRequest left right time mode matched told) fuel

def markerEq {Γ : Ctx S} (a b : Term E Γ ()) :=
  @decide (a=b) (@decEqTerm E (fun s => inferInstanceAs (DecidableEq
    (ContextualFrame.Controls.Operator ⊕ ContextualFamily.Operator D s))) Γ () a b)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Specimen
