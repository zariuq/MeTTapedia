module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LambdaExecutionControls
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# Binders and substitution, hosted strictly on the contextual step

`LambdaExecution` places context-indexed lambda reduction (`LambdaContextualRung.Step`: beta, the two congruences of
application, and the congruence of abstraction under its bound variable) on retained contextual states. A state is an
endpoint of the contextual execution with a current occurrence; a transition (`LambdaExecution.Transition`) is the
existing contextual guarded step restricted to the rule of one context, with the inventory that step computes; a
state represents a term when its current occurrence is its only present one, its equations are consistent, and every
model of them reads its current row as the term's encoding (`LambdaExecution.Represents`). This target is another step
than the step of a program at one frame.

* **Strict** (`weak`, `weak_strict`): a weak correspondence with potential zero that observes a state as the term it
  represents. A state represents at most one term (`LambdaExecution.represents_unique`); every transition from a
  representing state is one source step (`LambdaExecution.source_step_reflected`), and every source step is one
  transition (`LambdaExecution.source_step_preserved`).
* **Every term is hosted** (`weak_initial`), by its initial state.
* **Knowledge grows** (`growth`): each transition from a hosting state adds one equation to the configuration and
  advances the current occurrence.
* **Controls** (`Controls.two_binders`, `Controls.variable_stuck`): from `λy. (λz. (λx. x) z) y`, the redex under
  two binders and then the redex under one binder are each one transition, to states that host `λy. (λx. x) y` and
  then `λx. x`; a variable has no source step and its state no transition.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Binders

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open LambdaContextualRung (sig)
open LambdaExecution (State Represents Transition)

/-- **Context-indexed lambda reduction at one context**, as a system. -/
abbrev source (Γ : Ctx sig) : GSLT := equalityGSLT (Term sig Γ .term) (LambdaContextualRung.Step Γ)

/-- **Retained contextual states under their transitions**, as a system. -/
abbrev target (Γ : Ctx sig) : GSLT := equalityGSLT (State Γ) Transition

/-- **A term, hosted by the states that represent it.** -/
def weak (Γ : Ctx sig) : WeakCorrespondence (source Γ) (target Γ) :=
  strictOfMatchingSteps (fun a s => Represents s a)
    (fun {_ _ _} first second => LambdaExecution.represents_unique first second)
    (fun {_ _ _} represented transition => LambdaExecution.source_step_reflected transition _ represented)
    (fun {_ _ _} represented step => LambdaExecution.source_step_preserved step _ represented)

theorem weak_strict (Γ : Ctx sig) : Strict (weak Γ) := fun _ _ _ => rfl

theorem weak_related_iff (Γ : Ctx sig) {a : Term sig Γ .term} {s : State Γ} :
    (weak Γ).related a s ↔ Represents s a :=
  Iff.rfl

/-- **Every term is hosted by its initial state.** -/
theorem weak_initial (Γ : Ctx sig) (a : Term sig Γ .term) : (weak Γ).related a (LambdaExecution.initial a) :=
  LambdaExecution.initial_represents a

/-- **Each transition from a hosting state adds one equation** and advances the current occurrence. -/
theorem growth (Γ : Ctx sig) {a : Term sig Γ .term} {s s' : State Γ} (related : (weak Γ).related a s)
    (transition : Transition s s') :
    s'.1.inventory.configuration.equations.length = s.1.inventory.configuration.equations.length + 1 ∧
      s'.2 = s.2 + 1 :=
  LambdaExecution.equation_count_increases transition a related

namespace Controls

open LambdaExecution.Controls (program middle finalValue firstState secondState first_source_step second_source_step
  first_transition second_transition first_represents final_value_is_the_actual_retained_endpoint
  two_equations_remain_after_the_second_step source_variable_has_no_selected_transition)

/-- **Two source steps, two transitions.** The program is hosted by its initial state; its step under two binders is
the transition to the first retained endpoint, which hosts the middle term; the next step, under one binder, is the
transition to the second endpoint, which hosts the final value and keeps both equations. -/
theorem two_binders :
    (weak []).related program (LambdaExecution.initial program) ∧
      LambdaContextualRung.Step [] program middle ∧ Transition (LambdaExecution.initial program) firstState ∧
      (weak []).related middle firstState ∧
      LambdaContextualRung.Step [] middle finalValue ∧ Transition firstState secondState ∧
      (weak []).related finalValue secondState ∧
      secondState.1.inventory.configuration.equations.length = 2 :=
  ⟨weak_initial [] program, first_source_step, first_transition, first_represents, second_source_step,
    second_transition, final_value_is_the_actual_retained_endpoint, two_equations_remain_after_the_second_step⟩

/-- **A variable is hosted and stuck**: its initial state hosts it and has no transition. -/
theorem variable_stuck {Γ : Ctx sig} (position : Var Γ .term) :
    (weak Γ).related (.var position) (LambdaExecution.initial (.var position)) ∧
      ¬ ∃ after, Transition (LambdaExecution.initial (.var position)) after :=
  ⟨weak_initial Γ (.var position), source_variable_has_no_selected_transition position⟩

end Controls

#print axioms weak
#print axioms weak_strict
#print axioms weak_initial
#print axioms growth
#print axioms Controls.two_binders
#print axioms Controls.variable_stuck

end Mettapedia.GSLT.Compilation.Hosting.Binders
