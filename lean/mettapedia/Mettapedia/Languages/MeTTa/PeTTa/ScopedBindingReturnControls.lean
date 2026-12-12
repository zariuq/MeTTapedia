module

public import Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturns
import Mettapedia.Tools.KernelReflexivity

/-!
# Let preserves duplicate answers; case keeps its first fit

The same retained return word is used by both consumers. The let pattern
tests a repeated variable, while two overlapping case arms distinguish
first-match commitment from enumerating every arm.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturns.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
open Eval (Control)

def pair (a b : Atom) : Atom := .expression [.symbol "pair", a, b]
def good : Atom := pair (.symbol "a") (.symbol "a")
def bad : Atom := pair (.symbol "a") (.symbol "b")
def incoming : List Atom := [good, bad, good]
def pattern : Atom := pair (.var "x") (.var "x")
def bindings : Subst := []
def frame : Scope Subst := (Openings.empty : Openings Subst).opened 2 bindings
def live : Openings Subst := Openings.empty.enter 2 bindings
def held : Atom := .expression [.symbol "not-run-yet", .var "x"]

def body : Control → Option Atom
  | .evaluate _ term => some term
  | _ => none

theorem same_binding_twice_only_if_the_values_agree :
    SpaceSemantics.matchBinding bindings pattern bad = none := by
  kernel_reflexivity

theorem let_retains_duplicates_and_keeps_body_held :
    (letPlan incoming frame pattern held).conclusion.filterMap body = [held, held] := by
  unfold letPlan
  rw [deliver_conclusion]
  kernel_reflexivity

def first : Atom := .symbol "first"
def second : Atom := .symbol "second"
def arms : SpaceSemantics.Cases := [(.var "x", first), (.var "x", second)]

theorem case_selects_one_arm_for_each_occurrence :
    (casePlan incoming frame arms).conclusion.filterMap body = [first, first, first] := by
  unfold casePlan
  rw [deliver_conclusion]
  kernel_reflexivity

theorem no_budget_is_not_a_completed_empty_dispatch :
    run live.read 0 ⟨[], casePlan incoming frame arms⟩ =
      .paused ⟨[], casePlan incoming frame arms⟩ := by
  kernel_reflexivity

end Mettapedia.Languages.MeTTa.PeTTa.ScopedBindingReturns.Controls
