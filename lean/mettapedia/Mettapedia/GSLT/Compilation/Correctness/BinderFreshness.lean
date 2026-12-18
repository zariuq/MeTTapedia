module

public import Mettapedia.GSLT.Compilation.Correctness.BinderSupport

/-!
# The independence certified by a binder declaration

A condition that has been discharged by dependency formation leaves
every supplied argument available at its original lexical address.
At a binding occurrence the argument is invariant under every change
of the excluded variables. This holds for explicit arguments as well
as for the projections recovered from the binder names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderArguments

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute)
open TypedOccurrenceReader (Occurrences)
open LocalFreshness (active retain unavailable independent independent_iff)

variable {r : RewriteRule} {dir : Orientation} {spec : RuleBindingSpec}
  {o : MetavariableOccurrence}

/-- The declaration that can supply this argument must be unaffected
by the choice of values at the slots withheld by local freshness. -/
def IndependentAt (r : RewriteRule) (dir : Orientation) (spec : RuleBindingSpec)
    (o : MetavariableOccurrence) : Prop :=
  let dropped := CoreReduction.excluded
    (LocalFreshness.anchors dir r) r.premises o.name
  active dir r o.site ∧
    (receives dir spec o → dropped ≠ [] →
      ∃ labels, labelsAt r o = some labels ∧
        ∀ t ∈ o.arguments, ∀ a b : Assignment,
          (∀ i, unavailable dropped labels i = false → a i = b i) →
            substitute a t = substitute b t)

theorem independentAt_iff :
    guardedAt r dir spec o ↔ IndependentAt r dir spec o := by
  let dropped := CoreReduction.excluded
    (LocalFreshness.anchors dir r) r.premises o.name
  by_cases kept : active dir r o.site
  · by_cases input : receives dir spec o
    · by_cases empty : dropped = []
      · unfold dropped at empty
        simp [guardedAt,IndependentAt,kept,empty]
      · unfold dropped at empty
        cases view : labelsAt r o with
        | none =>
          simp [guardedAt,IndependentAt,kept,input,empty,view]
        | some names =>
          simp [guardedAt,IndependentAt,kept,input,empty,view,
            List.all_eq_true,independent_iff]
    · simp [guardedAt,IndependentAt,kept,input]
  · simp [guardedAt,IndependentAt,kept]

theorem infer_permits {written} {uses : Occurrences r}
    (ok : infer written dir uses = .ok spec) : permitted r dir spec := by
  simp only [infer,bind,Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · cases ok
        assumption
      · contradiction

/-- All occurrences survive removal of a binder constraint. Each
retained operand and its local scope stay at the corresponding site. -/
theorem guarded_declaration {written} {uses : Occurrences r}
    (ok : infer written dir uses = .ok spec) {p : Premise}
    (source : p ∈ r.premises) (absorbed : retain dir r p = false) :
    (LocalFreshness.declaration dir r spec).occurrences =
      spec.occurrences.map (LocalFreshness.occurrence dir r) ∧
    ∀ x ∈ spec.occurrences, IndependentAt r dir spec x ∧
      RuleBinding.sitePattern? (LocalFreshness.project dir r) (LocalFreshness.move dir r x.site) =
        RuleBinding.sitePattern? r x.site ∧
      RuleBinding.siteBinderDepth? (LocalFreshness.project dir r) (LocalFreshness.move dir r x.site) =
        RuleBinding.siteBinderDepth? r x.site := by
  have good := infer_permits ok
  simp only [permitted,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at good
  rcases good.2 with all | clear
  · exact Bool.noConfusion (absorbed.symm.trans (all p source))
  · have independent (x) (inScope : x ∈ spec.occurrences) :=
      independentAt_iff.mp (clear x inScope)
    constructor
    · exact congrArg (List.map _) (List.filter_eq_self.mpr fun x h => (independent x h).1)
    · intro x member
      have actual := independent x member
      exact ⟨actual,LocalFreshness.operand dir r actual.1,LocalFreshness.local_depth dir r actual.1⟩

end Mettapedia.GSLT.Compilation.Correctness.BinderArguments

#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.independentAt_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.guarded_declaration
