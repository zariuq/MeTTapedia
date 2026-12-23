module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCost

/-!
# A common library of firing and comparison services

The caller selects a stage and either a firing stratum or the
certificate reader for that stage. Misrouting is blocked by the
dependent family of questions and answers. The proof of a conversion
is given to the task, never to the primitive answering one rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Queue

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open Interface (Frames)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer)
open Live (resolved)

abbrev Key (I : Type) := Live.Key I ⊕ I

variable {I : Type} (D : I → Stage)

def Param : Key I → Type
  | .inl k => Live.InputsAt (resolved D) k
  | .inr _ => Check.Request

def Query : Key I → Type
  | .inl _ => RequestAt
  | .inr _ => Check.Request

def Reply : Key I → Type
  | .inl k => Live.Opening (resolved D) k
  | .inr _ => Check.Reply

def Task : Key I → Type
  | .inl k => Live.Task (resolved D) k
  | .inr _ => Check.State

def books : (k : Key I) → LiveCalls.Book (Param D k) (Query k) (Reply D k)
  | .inl k => Live.books (resolved D) k
  | .inr i => Check.book (D i).provider (D i).definition

def views : (k : Key I) → LiveCalls.View (Query k) (Reply D k) (Task D k)
  | .inl k => Live.views (resolved D) k
  | .inr _ => Check.view

abbrev Job := LiveCalls.Family.State (Task D)
def book := LiveCalls.Family.book (books D)

def finished : Job D → Bool
  | .mismatch .. => false
  | .running (.inl k) s => Live.finished (resolved D) (.running k s)
  | .running (.inr _) s => decide (Check.status s = .passed)

inductive Ticket where
  | application (p : Live.Packet (resolved D))
  | equation (i : I) (x y : Pattern) (p : Proof)

namespace Ticket

variable {D}

def entry : Ticket D → I × Command
  | .application p => (p.index,.fire p.event)
  | .equation i x y h => (i,.convert x y h)

def start : Ticket D → Job D
  | .application p =>
    .running (.inl (p.index,p.depth)) (⟨.call (.inl p.event.focus.first),[]⟩,[])
  | .equation i x y h => .running (.inr i) (some [(.conv x y,h)])

def done : Ticket D → Job D
  | .application p => .running (.inl (p.index,p.depth))
      (⟨.returned (answer (p.event.focus.proof,p.event.focus.last)),[]⟩,p.log)
  | .equation i _ _ _ => .running (.inr i) (some [])

/-- Only firing packets need a frame permission. All packets, including
the equations, must pass the common service. -/
def allowed (t : Ticket D) := ∀ p, t = .application p → Live.permits D p

universe u

variable [DecidableEq I] {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev Served (p : Ticket D) :=
  LiveCalls.Queue.Finished (LiveCalls.Family.view (views D)) (finished D)
    (some (book D)) p.start p.done

theorem completed (p : Ticket D) :
    Served p ↔ LiveCalls.Reaches X (LiveCalls.Family.view (views D)) a prior (book D)
      p.start p.done := by
  rw [LiveCalls.reaches_iff]
  refine ⟨And.left,fun run => ⟨run,?_⟩⟩
  cases p <;> exact ⟨rfl,rfl⟩

theorem fire (p : Live.Packet (resolved D)) :
    Served (application p : Ticket D) ↔ p.delivers X a prior := by
  rw [completed X a prior]
  exact (LiveCalls.Family.run (views D) (books D) X a prior (.inl (p.index,p.depth))
    _ _).trans (LiveCalls.Family.run (Live.views (resolved D)) (Live.books (resolved D))
      X a prior (p.index,p.depth) _ _).symm

include X a prior in
theorem change (i : I) (x y : Pattern) (p : Proof) :
    Served (equation i x y p : Ticket D) ↔ p.verify (D i).provider (D i).definition (.conv x y) := by
  rw [completed X a prior]
  exact (LiveCalls.Family.run (views D) (books D) X a prior (.inr i)
    (some [(.conv x y,p)]) (some [])).trans (Check.certificate _ _ X a prior _ _)

end Ticket

end Queue

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
