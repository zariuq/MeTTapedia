module

public import Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus
public meta import Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus
public import Mettapedia.Logic.ModalMuCalculusBuchi
public import Mettapedia.Machines.Intention

/-!
# Bringing an intention back for a decision

A small branching model separates reaching a goal, handing control back,
and being able to repeat a practice. An unbounded loop can either keep
working or reach a boundary. A last funded action has to reach a boundary.
A handoff admits a further action only on renewal. This is a finite
specification, with neither a fairness nor an I/O completion assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.IntentionProgress

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus

inductive State
  | working | handoff | goal | stuck | last | spin
  deriving DecidableEq

open State

instance : Fintype State where
  elems := {working, handoff, goal, stuck, last, spin}
  complete s := by cases s <;> decide

def exits : State → Finset State
  | working => {working, last, handoff, goal}
  | handoff => {last}
  | last => {handoff, goal}
  | spin => {spin}
  | goal | stuck => ∅

def machine : LTS State Unit where
  trans s _ t := t ∈ exits s

def model : Model machine where
  successors s _ := exits s
  successors_exact _ _ _ := Iff.rfl

def boundary : Environment State 1 := fun _ => {handoff, goal}
def requested : Environment State 1 := fun _ => {handoff}

open Mettapedia.Machines.Intention

/-- View the residual plan together with its remaining allowance. The
finite model forgets the precise number above one, so it admits a spin
at `working` even though each concrete finite run spends down. -/
def view {α : Type} (remaining : Nat) : Plan α → State
  | .stop .done => goal
  | .stop _ => handoff
  | _ => match remaining with
    | 0 => handoff
    | 1 => last
    | _ + 2 => working

variable {α : Type}

/-- Each settled request in a funded plan simulates one transition.
There is no assumption about which observation the environment supplies. -/
theorem observation_step (p : Plan α) (e : Evidence) (n : Nat) (enabled : p.request ≠ none) :
    machine.trans (view (n+1) p) () (view n (p.after e)) := by
  let q := p.after e
  change view n q ∈ exits (view (n+1) p)
  generalize q = r
  cases p <;> simp [Plan.request] at enabled
  all_goals
    cases n with
    | zero => cases r <;> simp [view, exits]; split <;> simp
    | succ k =>
      cases k <;> cases r <;> simp [view, exits] <;> split <;> simp

/-- Paying for the actions actually taken leaves either a handoff or
a goal. With unspent credit, the residual itself must have stopped. -/
theorem funded_boundary (p : Plan α) (es : List Evidence) :
    view (es.length - (p.play es).1.length) (p.play es).2 ∈ boundary 0 := by
  have full := (p.budget es).2
  generalize (p.play es).2 = q at *
  cases q with
  | stop r => cases r <;> simp [view, boundary]
  | _ =>
    rw [full (by simp [Plan.request]), Nat.sub_self]
    simp [view, boundary]

def mayReturn : Formula Unit 1 :=
  .mu (.disj (.var 1) (.diamond () (.var 0)))

/-- Require a successor outside the target. Otherwise a blocked process
would "succeed" by the vacuity of the box. -/
def mustReturn : Formula Unit 1 :=
  .mu (.disj (.var 1) (.conj (.diamond () .tt) (.box () (.var 0))))

/-- Existence of an infinite path, without requiring a visit to a concern. -/
def canContinue : Formula Unit 0 := .nu (.diamond () (.var 0))

theorem may : evaluate model mayReturn boundary = {working, handoff, goal, last} := by
  decide +kernel

theorem must : evaluate model mustReturn boundary = {handoff, goal, last} := by
  decide +kernel

theorem persists : evaluate model canContinue Fin.elim0 = {working, handoff, last, spin} := by
  decide +kernel

/-- A recurring decision is possible with renewal. Mere activity is
insufficient. In particular, spin has no recurring visit to handoff. -/
theorem recurrence : evaluate model (Formula.buchi ()) requested = {working, handoff, last} := by
  decide +kernel

theorem returns_on_all_branches (s : State) :
    satisfies machine
      boundary.meaning mustReturn s ↔ s ∈ ({handoff, goal, last} : Finset State) := by
  rw [← evaluate_correct model mustReturn (by rfl), must]

#print axioms observation_step
#print axioms funded_boundary
#print axioms may
#print axioms must
#print axioms persists
#print axioms recurrence
#print axioms returns_on_all_branches

end Mettapedia.CognitiveArchitecture.IntentionProgress
