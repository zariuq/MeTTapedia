module

public import Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremise

/-!
# A successful renewal and a genuinely failed HE unification

The positive case uses the source's retained alias match. The negative
case is not an engine cutoff: the two equations have no finite model.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremise.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Spec.Eval (BindingFrame FrameResult)
open Spec.Eval.Completed.Controls
open Spec.Match.ModelTheory (cyclicMergeLeft)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.BindingTheory (exists_binding_presentation)

local instance : DecidableEq BindingFrame := frameEq

def before : BindingFrame := .historical argumentAliasFrame.bindings
def after : BindingFrame := .historical argumentUnifyBindings
def yesBranch : Atom := .symbol "yes"
def elseBranch : Atom := .symbol "no"

theorem chosen_read : after.Materialization yesBranch yesBranch := by
  obtain ⟨table, presents⟩ :=
    exists_binding_presentation (bindings := argumentUnifyBindings) argumentUnifyFrame.certified.satisfiable
  refine ⟨table, presents, ?_⟩
  symm
  apply TypeSubst.apply_eq_self_of_variables_not_keys
  intro name used
  simp [yesBranch, TypeSubst.typeVars] at used

def accepted : Chosen (.var "y") (.symbol "T") yesBranch before .match_ :=
  ⟨(yesBranch, after), argument_unify_candidate, .historical _ _, chosen_read⟩

def opening : Scope BindingFrame := (Openings.empty : Openings BindingFrame).opened 2 before
def live : Openings BindingFrame := Openings.empty.enter 2 before

theorem success_keeps_the_renewed_frame :
    run live.read 1 ⟨[], plan opening elseBranch .match_ accepted⟩ = .finished (yesBranch, after) :=
  completes_if_live opening live.read (Openings.fresh_is_live ..) elseBranch .match_ accepted

def cycle : BindingFrame := .historical cyclicMergeLeft
def cycleScope : Scope BindingFrame := (Openings.empty : Openings BindingFrame).opened 3 cycle
def cycleLive : Openings BindingFrame := Openings.empty.enter 3 cycle

def failure : Chosen (.var "y") (.expression [.var "x"]) yesBranch cycle .noMatch :=
  ⟨fun output candidate => cyclic_logical_unification_rejected ⟨output, candidate⟩⟩

theorem refutation_selects_else_without_updating_bindings :
    run cycleLive.read 1 ⟨[], plan cycleScope elseBranch .noMatch failure⟩ =
      .finished (elseBranch, cycle) :=
  completes_if_live cycleScope cycleLive.read (Openings.fresh_is_live ..) elseBranch .noMatch failure

theorem zero_fuel_does_not_select_else :
    run cycleLive.read 0 ⟨[], plan cycleScope elseBranch .noMatch failure⟩ =
      .paused ⟨[], plan cycleScope elseBranch .noMatch failure⟩ := by
  rfl

end Mettapedia.Languages.MeTTa.HE.ScopedUnifyPremise.Controls
