module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEFootprints
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEFootprints
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.RowWorlds
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits
import all Mettapedia.GSLT.Causality.DiscreteDoublePushout
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedMachines
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryAdmission
import all Mettapedia.Languages.MeTTa.HE.RecursiveExecution
import all Mettapedia.GSLT.Causality.FactLinearResources
import all Mettapedia.Tools.ExposedRepr

/-!
# The race on a row-world machine, and on HE's equation query

* `rowStep_spoiled_by_make_inside`, `rowStep_not_spoiled_outside`: a firing of a row-world machine
  (HE's machine included) carries its complete observation; a commit making a row of its region
  spoils it, one making only rows outside does not write into it. This is the race law of
  `OccurrenceCommits.QueryRace` on a firing.
* `HERace.fixture_race`: on the frontier fixture, a new copy of `(= a result)` lies inside the region
  of HE's equation query `a`, while `(= b missed)` and `(p a)` lie outside.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

open HEOnTheStep.RowWorlds
open MeTTaCalculus.OccurrenceCommits
open HEOnTheStep (Cell)

/-! ## Firings of a row-world machine -/

section Firings

variable {X C F A : Type}

/-- **A commit making a row of a firing's region spoils the firing's observation.** -/
theorem rowStep_spoiled_by_make_inside {ρ : X → Bool} {sel : Selection (RowCell X C F A × ℕ)}
    {d : Commit (RowCell X C F A × ℕ) (RowCell X C F A)} {o : RowCell X C F A × ℕ}
    {row : X × ℕ} (made : o ∈ d.made) (labelled : o.1 = Cell.world row) (inside : ρ row.1 = true) :
    Spoils Prod.fst d (PredicateQueryAdmission.commit sel [observation ρ sel] ()) := by
  refine Or.inr ⟨⟨cellRegion ρ, sel.read.toFinset⟩, ?_, o, Finset.mem_union_right _ made, ?_⟩
  · simp [PredicateQueryAdmission.commit, observation, PredicateQueryAdmission.Query.fixed,
      PredicateQueryAdmission.Query.atSolution]
  · rw [labelled]
    exact inside

/-- **A commit writing only rows outside a firing's region, and nothing else of the region, does
not write into its observation.** -/
theorem rowStep_not_spoiled_outside {ρ : X → Bool} {sel : Selection (RowCell X C F A × ℕ)}
    {d : Commit (RowCell X C F A × ℕ) (RowCell X C F A)}
    (outside : ∀ o ∈ d.taken ∪ d.made, cellRegion ρ o.1 = false) :
    ¬ WritesInto Prod.fst d (PredicateQueryAdmission.commit sel [observation ρ sel] ()) := by
  rintro ⟨read, member, o, written, inRegion⟩
  simp only [PredicateQueryAdmission.commit, observation, PredicateQueryAdmission.Query.fixed,
    PredicateQueryAdmission.Query.atSolution, List.map_cons, List.map_nil,
    List.mem_singleton] at member
  subst member
  exact Bool.false_ne_true ((outside o written).symm.trans inRegion)

end Firings

/-! ## HE's equation query -/

namespace HERace

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.FrontierControls (rule missedRule)

/-- **HE's equation query on the fixture**: a commit that makes a new copy of `(= a result)`, at
position `4`, spoils every firing whose region is the region of the query `a`; one that makes
`(= b missed)` or `(p a)` there does not write into it. -/
theorem fixture_race (live : List Atom)
    {sel : Selection (RowCell Atom Control Continuation Result × ℕ)}
    {copy : Commit (RowCell Atom Control Continuation Result × ℕ)
      (RowCell Atom Control Continuation Result)}
    {o : RowCell Atom Control Continuation Result × ℕ} (made : o ∈ copy.made)
    (labelled : o.1 = Cell.world (rule, 4))
    (others : Commit (RowCell Atom Control Continuation Result × ℕ)
      (RowCell Atom Control Continuation Result))
    (outside : ∀ x ∈ others.taken ∪ others.made,
      x.1 = Cell.world (missedRule, 4) ∨ x.1 = Cell.world (Controls.pa, 4)) :
    Spoils Prod.fst copy (PredicateQueryAdmission.commit sel
      [observation (eqRegion live (.symbol "a") Mettapedia.Languages.MeTTa.HE.Bindings.empty) sel] ()) ∧
      ¬ WritesInto Prod.fst others (PredicateQueryAdmission.commit sel
        [observation (eqRegion live (.symbol "a") Mettapedia.Languages.MeTTa.HE.Bindings.empty) sel]
          ()) := by
  refine ⟨rowStep_spoiled_by_make_inside made labelled (Controls.rule_inside live), ?_⟩
  apply rowStep_not_spoiled_outside
  intro x written
  rcases outside x written with same | same
  · rw [same]
    exact Controls.missed_outside live
  · rw [same]
    exact Controls.pa_outside live _ _

end HERace

#print axioms rowStep_spoiled_by_make_inside
#print axioms rowStep_not_spoiled_outside
#print axioms HERace.fixture_race

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
