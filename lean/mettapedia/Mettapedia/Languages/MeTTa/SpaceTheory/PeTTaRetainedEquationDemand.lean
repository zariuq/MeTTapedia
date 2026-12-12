module

public import Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch

/-!
# Resuming an entered PeTTa equation alternative

Selection takes place at the outer call. Its ordered word includes each
original occurrence and its own substitution, even if a later newcomer
at the same position would have the same body. At a retry the sequence
enters that body, but the live-registry policy decides how to execute
the body in the reached world. Entering it and taking its first demand
step are separately observable cuts.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Eval (Configuration Control)
open PeTTaStoredApplication (Hit hits activate)
open ProgramReplay.LiveRegistry (step Transition advance)
open SpaceSemantics (index)

structure Entry where
  atoms : List Atom
  head : String
  actual : List Atom

def Entry.word (e : Entry) : List Hit := hits e.atoms e.head e.actual

def queued (c : Configuration) (pending : List Hit) (answers : List Atom) : Configuration :=
  { c with control := .sequence (pending.map activate) answers }

def entered (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom) : Configuration :=
  { c with control := activate h, frames := .sequence (rest.map activate) answers :: c.frames }

/-- Anchor the retained word to an actual entered call and its then
current store, rather than certifying an externally supplied prefix. -/
theorem capture {c : Configuration} (e : Entry) (env : Subst) (i : Nat)
    (seen : e.atoms = c.state.core)
    (site : c.control = .arguments env (.function e.head) [] e.actual i)
    (io : Eval.ioHead e.head = false) (lib : StdLib.known e.head = false)
    {h : Hit} {rest : List Hit} (picked : e.word = h::rest) :
    Transition c (queued c (h::rest) []) := by
  apply (ProgramReplay.LiveRegistry.step_exact ..).mp
  rw [ProgramReplay.LiveRegistry.step_eq_indexed, ← seen]
  have source := PeTTaAddressedEquationBranch.schedules e.atoms c e.head e.actual site io lib
  change hits e.atoms e.head e.actual = h::rest at picked
  simpa [PeTTaStoredApplication.dispatch, picked, queued] using source

/-- Identify the *historical* declaration and local frame of the
selected alternative. No lookup of its old position in the new world
is needed. -/
theorem original {e : Entry} {offset : Nat} {h : Hit} {rest : List Hit}
    (pending : e.word.drop offset = h::rest) :
    (∃ atom, e.atoms[h.id]? = some atom ∧ PeTTaPresentation.readEquation atom = some h.equation) ∧
    h.equation.head = e.head ∧
    SpaceSemantics.matchValue.matchValues [] h.equation.arguments e.actual = some h.bindings := by
  have present : h ∈ e.word.drop offset := by simp [pending]
  exact (PeTTaStoredApplication.hit_iff _ _ _ _).mp (List.mem_of_mem_drop present)

theorem next_exact (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (out : Configuration) :
    Transition (queued c (h::rest) answers) out ↔ out = entered c h rest answers := by
  rw [← ProgramReplay.LiveRegistry.step_exact, ProgramReplay.LiveRegistry.step_eq_indexed]
  simp [queued, entered, Eval.step, eq_comm]

theorem empty_exact (c : Configuration) (answers : List Atom) (out : Configuration) :
    Transition (queued c [] answers) out ↔ out = { c with control := .returned answers } := by
  rw [← ProgramReplay.LiveRegistry.step_exact, ProgramReplay.LiveRegistry.step_eq_indexed]
  simp [queued, Eval.step, eq_comm]

/-- At return, the next alternatives are still the old suffix, while
the state, input and output are those reached by the completed body. -/
theorem after_return (c : Configuration) (rest : List Hit) (collected answers : List Atom) :
    Transition { c with
      control := .returned answers
      frames := .sequence (rest.map activate) collected :: c.frames }
      (queued c rest (collected ++ answers)) :=
  .indexed _ (SpaceSemantics.index_exact _) (.sequence_return rfl rfl)

theorem remainder {e : Entry} {offset : Nat} {h : Hit} {rest : List Hit}
    (pending : e.word.drop offset = h :: rest) : e.word.drop (offset+1) = rest := by
  rw [← List.drop_drop, pending]
  rfl

/-- Ordinary head availability; a missing head is an actual negative
read of the current declaration presentation, not an exhausted visitor. -/
def callable (atoms : List Atom) (head : String) : Bool :=
  Eval.ioHead head || StdLib.known head || (index atoms).equations.any (·.head == head)

def demanded (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom) (isCall : Bool) : Configuration :=
  { entered c h rest answers with
    control := if isCall then .arguments h.bindings (.function head) args [] 0
               else .arguments h.bindings .data (.symbol head :: args) [] 0 }

/-- The first syntax-directed demand of a saved ordinary body. Its
arguments and substitution come from the old hit, while the sole
program-dependent decision at this cut comes from the current world. -/
theorem demand_exact (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom)
    (body : h.equation.body = .expression (.symbol head :: args))
    (ordinary : DeclarativeSpec.controlForm (.expression (.symbol head :: args)) = false)
    (out : Configuration) :
    Transition (entered c h rest answers) out ↔
      out = demanded c h rest answers head args (callable c.state.core head) := by
  have focus : (entered c h rest answers).control = .evaluate h.bindings (.expression (.symbol head :: args)) :=
    congrArg (Control.evaluate h.bindings) body
  have exact_ : Transition (entered c h rest answers)
      (demanded c h rest answers head args (callable c.state.core head)) := by
    cases decision : callable c.state.core head with
    | false =>
      simpa only [demanded, decision, Bool.false_eq_true, ite_false] using
        (Transition.indexed _ (SpaceSemantics.index_exact _)
          (DeclarativeSpec.Transition.data_enter focus ordinary decision))
    | true =>
      simpa only [demanded, decision, ite_true] using
        (Transition.indexed _ (SpaceSemantics.index_exact _)
          (DeclarativeSpec.Transition.call_enter focus ordinary decision))
  rw [← ProgramReplay.LiveRegistry.step_exact] at exact_ ⊢
  rw [exact_]
  simp [eq_comm]

/-- A budget of one enters the old alternative without deciding how
its body should run. Two steps read demand. The intermediate frame is
not an empty result, and no body effects have run by either cut. -/
theorem cuts (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom)
    (body : h.equation.body = .expression (.symbol head :: args))
    (ordinary : DeclarativeSpec.controlForm (.expression (.symbol head :: args)) = false) :
    advance 1 (queued c (h::rest) answers) = entered c h rest answers ∧
    advance 2 (queued c (h::rest) answers) =
      demanded c h rest answers head args (callable c.state.core head) := by
  have first : step (queued c (h::rest) answers) = some (entered c h rest answers) :=
    (ProgramReplay.LiveRegistry.step_exact ..).mpr ((next_exact ..).mpr rfl)
  have second : step (entered c h rest answers) =
      some (demanded c h rest answers head args (callable c.state.core head)) :=
    (ProgramReplay.LiveRegistry.step_exact ..).mpr
    ((demand_exact c h rest answers head args body ordinary _).mpr rfl)
  constructor
  · simp only [advance, first]
  · simp only [advance, first, second]

/-- Exact relevance for this demand cut, not a sufficient version-clock
heuristic. Later call selection, raw argument demand and effects can
consult additional information. -/
theorem same_demand_iff (c d : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom) :
    (demanded c h rest answers head args (callable c.state.core head)).control =
      (demanded d h rest answers head args (callable d.state.core head)).control ↔
    callable c.state.core head = callable d.state.core head := by
  cases callable c.state.core head <;> cases callable d.state.core head <;> simp [demanded]

/-- Reading an argument declaration is a later cut than recognizing the
head. This step may pass a substituted atom without entering it. The
direction and timing of that read belong to the live-registry policy. -/
def argument (c : Configuration) (env : Subst) (head : String)
    (first : Atom) (rest values : List Atom) (i : Nat) (raw : Bool) : Configuration :=
  { c with
    control := if raw then .returned [applySubst env first] else .evaluate env first
    frames := .argument env (.function head) rest values i :: c.frames }

theorem argument_exact (c : Configuration) (env : Subst) (head : String)
    (first : Atom) (rest values : List Atom) (i : Nat)
    (site : c.control = .arguments env (.function head) (first::rest) values i)
    (out : Configuration) :
    Transition c out ↔
      out = argument c env head first rest values i (Eval.argumentIsRaw (index c.state.core) head i) := by
  rw [← ProgramReplay.LiveRegistry.step_exact, ProgramReplay.LiveRegistry.step_eq_indexed]
  simp only [Eval.step, site, argument]
  split <;> simp [eq_comm]

/-- At the next cut the very same syntax can be held by a declaration
that is live at that point. This does not evaluate the argument and
cannot change the already chosen outer occurrence or its local frame. -/
theorem argument_cut (c : Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (first : Atom) (args : List Atom)
    (body : h.equation.body = .expression (.symbol head :: first :: args))
    (ordinary : DeclarativeSpec.controlForm (.expression (.symbol head :: first :: args)) = false)
    (defined : callable c.state.core head = true) :
    let before := demanded c h rest answers head (first :: args) true
    advance 3 (queued c (h::rest) answers) =
      argument before h.bindings head first args [] 0 (Eval.argumentIsRaw (index c.state.core) head 0) := by
  intro before
  have two := (cuts c h rest answers head (first::args) body ordinary).2
  rw [defined] at two
  have third : step before =
      some (argument before h.bindings head first args [] 0 (Eval.argumentIsRaw (index c.state.core) head 0)) :=
    (ProgramReplay.LiveRegistry.step_exact ..).mpr
      ((argument_exact before h.bindings head first args [] 0 rfl _).mpr rfl)
  rw [show (3 : Nat) = 2+1 by rfl, ← ProgramReplay.LiveRegistry.advance_split, two]
  change advance 1 before = _
  simp only [advance, third]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand
