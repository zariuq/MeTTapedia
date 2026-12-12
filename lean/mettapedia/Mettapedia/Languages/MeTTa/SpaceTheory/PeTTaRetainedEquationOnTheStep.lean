module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveOnTheStep

/-!
# Original equation openings on the existing live Transform program

An entered outer call and later body demand use the same source
configuration semantics. A firing at the first cut cannot also have
performed the second, even when both leave the world unchanged.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open PeTTaStoredApplication (Hit)
open ProgramReplay.LiveRegistry (Transition)
open PeTTaLiveOnTheStep (theory realize_step reflect_step)
open EvalOnTheStep (Shows)

variable {O : Type} [DecidableEq O]

/-- Lift an exact source transition without accepting an unrelated
compiled target. Reflection does not require an infinite supply. -/
private theorem observed {source target : Eval.Configuration} {start final : SState O}
    (shown : Shows source start) (unique : ∀ t, Transition source t ↔ t = target)
    (fired : (theory O).Step start final) :
    Shows target final := by
  obtain ⟨there, execution, readback⟩ := reflect_step shown fired
  exact ((unique there).mp execution) ▸ readback

theorem entry_reflects (c : Eval.Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    {start opened : SState O} (shown : Shows (queued c (h::rest) answers) start)
    (fired : (theory O).Step start opened) :
    Shows (entered c h rest answers) opened :=
  observed shown (next_exact c h rest answers) fired

theorem demand_reflects (c : Eval.Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom)
    (body : h.equation.body = .expression (.symbol head :: args))
    (ordinary : DeclarativeSpec.controlForm (.expression (.symbol head :: args)) = false)
    {opened next : SState O} (shown : Shows (entered c h rest answers) opened)
    (fired : (theory O).Step opened next) :
    Shows (demanded c h rest answers head args (callable c.state.core head)) next :=
  observed shown (demand_exact c h rest answers head args body ordinary) fired

theorem argument_reflects (c : Eval.Configuration) (env : Subst) (head : String)
    (first : Atom) (rest values : List Atom) (i : Nat)
    (site : c.control = .arguments env (.function head) (first::rest) values i)
    {start next : SState O} (shown : Shows c start) (fired : (theory O).Step start next) :
    Shows (argument c env head first rest values i
      (Eval.argumentIsRaw (SpaceSemantics.index c.state.core) head i)) next :=
  observed shown (argument_exact c env head first rest values i site) fired

theorem first_cut_not_second (c : Eval.Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom)
    {start opened : SState O} (shown : Shows (queued c (h::rest) answers) start)
    (fired : (theory O).Step start opened) :
    ¬ Shows (demanded c h rest answers head args (callable c.state.core head)) opened := by
  intro next
  have wrong := congrArg Eval.Configuration.control (EvalOnTheStep.shows_unique
    (entry_reflects c h rest answers shown fired) next)
  cases mode : callable c.state.core head <;>
    simp [entered, PeTTaStoredApplication.activate, demanded, mode] at wrong

/-- Two actual firings with a visible intermediate readback. The
first comes from the fixed suffix; the second consults the reached
program. No matching permission is granted by this result to a
different position or to a different continuation. -/
theorem cuts_realized [Infinite O]
    (c : Eval.Configuration) (h : Hit) (rest : List Hit) (answers : List Atom)
    (head : String) (args : List Atom)
    (body : h.equation.body = .expression (.symbol head :: args))
    (ordinary : DeclarativeSpec.controlForm (.expression (.symbol head :: args)) = false)
    {start : SState O} (shown : Shows (queued c (h::rest) answers) start) :
    ∃ opened next, (theory O).Step start opened ∧ (theory O).Step opened next ∧
      Shows (entered c h rest answers) opened ∧
      Shows (demanded c h rest answers head args (callable c.state.core head)) next := by
  obtain ⟨opened, one, middle⟩ := realize_step shown ((next_exact ..).mpr rfl)
  obtain ⟨next, two, last⟩ := realize_step middle ((demand_exact c h rest answers head args body ordinary _).mpr rfl)
  exact ⟨opened, next, one, two, middle, last⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand
