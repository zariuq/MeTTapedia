module

public import Mettapedia.GSLT.Compilation.Correctness.CallFirings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallInitialization

/-!
# Running compiled entries as live program data

An entry body is a higher-order value. The job holds a continuation
stack and its event history. Only the call control consults the book.
A push saves the actual continuation and a pop applies it to the
returned value. These operations need no comparison of functions.

The ordered executor starts once. Every intermediate store is the
one produced by the preceding publication. Reading the task at the
end retains the named entry choices, calls, yields and resumptions
in the requested order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CallFirings.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Relation (ReflTransGen)

abbrev Opening (Q V R : Type) := R × CallReturn.Body Q V Empty

variable {I Q V R : Type} (entries : I → Entry Q V R)

abbrev Parameter := Σ i : I, (entries i).Param

def library : LiveCalls.Book (Parameter entries) Q (Opening Q V R) :=
  fun ⟨i,p⟩ => ((entries i).request p,(entries i).name p,(entries i).body p)

/-- The three local stack operations have no access to the book. -/
def inspect : LiveCalls.View Q (Opening Q V R) (Configuration Q V R)
  | (⟨.call q,k⟩,h) => some (.inl (q,fun a => (⟨.run a.2,k⟩,.enter a.1 :: h)))
  | (⟨.run (.invoke q f),k⟩,h) => some (.inr (⟨.call q,f::k⟩,.push q :: h))
  | (⟨.run (.yield v),k⟩,h) => some (.inr (⟨.returned v,k⟩,.yield v :: h))
  | (⟨.returned v,f::k⟩,h) => some (.inr (⟨.run (f v),k⟩,.pop v :: h))
  | _ => none

theorem jump_iff (s t : Configuration Q V R) :
    LiveCalls.Jump inspect (some (library entries)) s t ↔ Entry.Advances entries s t := by
  constructor
  · rcases s with ⟨⟨c,stack⟩,log⟩
    rintro (done|⟨_,⟨i,p⟩,k,same,h,rfl⟩)
    · cases c with
      | call => cases done
      | run b =>
        cases b with
        | refuse | fresh | check => contradiction
        | invoke =>
          cases done
          exact Entry.event_fires .push log
        | yield =>
          cases done
          exact Entry.event_fires .yield log
      | returned =>
        cases stack with
        | nil => contradiction
        | cons =>
          cases done
          exact Entry.event_fires .pop log
    · cases same
      cases c with
      | call q =>
        cases h
        exact Entry.event_fires (.enter ⟨i,p,rfl,rfl,rfl⟩) log
      | run b => cases b <;> cases h
      | returned => cases stack <;> cases h
  · rcases s with ⟨c,log⟩
    rcases t with ⟨d,h⟩
    intro hit
    obtain ⟨ev,eq,step⟩ := Entry.advances_iff.mp hit
    change h = ev :: log at eq
    subst h
    change CallReturn.Step _ c ev d at step
    cases step with
    | enter selected =>
      obtain ⟨i,p,rfl,rfl,rfl⟩ := selected
      exact Or.inr ⟨_,⟨i,p⟩,_,rfl,rfl,rfl⟩
    | check _ => contradiction
    | push | yield | pop => exact Or.inl rfl
    | fresh enabled _ _ => cases enabled

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev Runs (s t : Configuration Q V R) :=
  LiveCalls.Reaches X inspect a prior (library entries) s t

theorem runs_iff (s t : Configuration Q V R) :
    Runs entries X a prior s t ↔ ReflTransGen (Entry.Advances entries) s t := by
  have eq : LiveCalls.Jump inspect (some (library entries)) = Entry.Advances entries :=
    funext fun _ => funext fun _ => propext (jump_iff entries _ _)
  rw [Runs,LiveCalls.reaches_iff,eq]

theorem history_iff (s t : CallReturn.State Q V Empty) (log : Log Q V R) :
    Runs entries X a prior (s,[]) (t,log.reverse) ↔
      CallReturn.Walk (Entry.calls entries) s log t := by
  rw [runs_iff,Entry.run_iff_walk]

def Answers (q : Q) (v : V) :=
  ∃ h, Runs entries X a prior (⟨.call q,[]⟩,[]) (⟨.returned v,[]⟩,h)

/-- The semantic-frame program observes a solution at each configuration.
The live machine takes the task it finds and publishes its successor. -/
theorem answers_iff (q : Q) (v : V) :
    Answers entries X a prior q v ↔ Returns (program (Entry.machine entries)) q v :=
  exists_congr fun _ => runs_iff entries X a prior _ _

theorem derivable_iff (q : Q) (v : V) :
    Answers entries X a prior q v ↔ (Entry.calls entries).derivable q v :=
  (answers_iff entries X a prior q v).trans (Entry.returns_iff _ _)

end Mettapedia.GSLT.Compilation.Correctness.CallFirings.Live
