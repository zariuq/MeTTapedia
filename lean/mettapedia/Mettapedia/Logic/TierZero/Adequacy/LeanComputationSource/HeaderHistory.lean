module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderRoles
public import Mettapedia.Languages.Lean.Spec.FamilyBasis

/-!
# Declarations that can be checked without older equations

Here the families have formation and layout proofs in the empty
theory. Assumptions still need their canonical predecessors, and
the installation of quotients still needs equality. Every such
publication is admissible exactly when its test succeeds on the
earlier records and permissions with all equations forgotten.
This does not discard equations when checking arbitrary bodies.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)

namespace IndependentSignatures

open LeanDeclarations.Revised (constant_iff family_iff)
open PublicationOrder (Vacant)
open Revision.Core (result)
open ProjectionUniverses (Stable)

inductive HeaderEvent : Event → Prop
  | family {r} : FamilyBasis.Basis .standard .empty r → HeaderEvent (.family r)
  | assumption {n U T risk} : HeaderEvent (.constant (.axiomInfo n U T risk))
  | quotient : HeaderEvent .quotient

variable {t : Theory} {e : Event} {es : List Event}

theorem header_vacant : Vacant (headers t) e ↔ Vacant t e := by cases e <;> rfl

theorem from_empty {p} (history : Revision.History p t) : Grows .empty t := by
  induction history with
  | empty => exact .refl _
  | step prior step ih => exact ih.trans (step.preserves prior.valid).1

theorem HeaderEvent.recheck (kind : HeaderEvent e) (history : Revision.History .standard t) :
    Admits .standard t e ↔ Admits .standard (headers t) e := by
  refine ⟨?_,fun later => (PublicationOrder.reuse (header_subset t) history.valid later).mpr
    (header_vacant.mp (PublicationOrder.vacant later))⟩
  intro step
  cases kind with
  | assumption => exact header_assumption history step
  | quotient => exact header_install history step
  | @family r basis =>
    have early : Admits .standard .empty (.family r) :=
      family_iff.mpr ((FamilyBasis.exact_criterion Theory.init).mp basis)
    have grow : Grows .empty (headers t) := header_growth (from_empty history)
    exact (PublicationOrder.reuse grow (headers_valid history.valid) early).mpr
      (header_vacant.mpr (PublicationOrder.vacant step))

theorem HeaderEvent.advance (kind : HeaderEvent e) (history : Revision.History .standard t)
    (prior : Ranked (headers t)) (step : Admits .standard t e) (stable : Stable (e.commit t)) :
    Ranked (headers (e.commit t)) := by
  have reduced := (kind.recheck history).mp step
  cases kind with
  | assumption =>
    exact prior.header_constant history.valid step
      (stable.restrict (step.step.preserves history.valid).1)
      (assumption_type history (constant_iff.mp step).2.2)
  | quotient =>
    exact prior.header_quotient history.valid step
      (.of_history rfl (.step history step.step)) stable
  | family => exact prior.header_family history.valid rfl reduced stable

theorem headers_iff (history : Revision.History .standard t) (kinds : ∀ e ∈ es, HeaderEvent e) :
    Sequence .standard t es ↔
      ∀ before item after, es = before ++ item::after →
        Admits .standard (headers (result t before)) item := by
  induction es generalizing t with
  | nil =>
    refine ⟨?_,fun _ => .empty⟩
    intro _ before item after eq
    cases before <;> cases eq
  | cons e es ih =>
    have step := (kinds e List.mem_cons_self).recheck history
    have later (d) (used : d ∈ es) := kinds d (.tail _ used)
    constructor
    · intro run before item after eq
      cases run with
      | next issued rest =>
        cases before with
        | nil =>
          cases eq
          exact step.mp issued
        | cons x xs =>
          obtain ⟨rfl,same⟩ := List.cons.inj eq
          rw [result,List.foldl_cons,Event.next_eq]
          exact (ih (.step history issued.step) later).mp rest xs item after same
    · intro tests
      have issued := step.mpr (tests [] e es rfl)
      refine .next issued ((ih (.step history issued.step) later).mpr ?_)
      intro before item after eq
      have next := tests (e::before) item after (congrArg (List.cons e) eq)
      rw [result,List.foldl_cons,Event.next_eq] at next
      exact next

theorem header_ranks (kinds : ∀ e ∈ es, HeaderEvent e) (run : Sequence .standard .empty es)
    (stable : Stable (result .empty es)) : Ranked (headers (result .empty es)) := by
  suffices ∀ {t : Theory}, Revision.History .standard t → Ranked (headers t) →
      Sequence .standard t es → Stable (result t es) → Ranked (headers (result t es)) from
    this .empty Ranked.initial run stable
  clear stable run
  intro t history prior accepted
  induction accepted with
  | empty => exact fun _ => prior
  | @next t e es step rest ih =>
    rw [result,List.foldl_cons,Event.next_eq]
    intro stable
    have next : Revision.History .standard (e.commit t) := .step history step.step
    have current := stable.restrict (rest.grows next.valid).1
    exact ih (fun d m => kinds d (.tail _ m)) next
      ((kinds e List.mem_cons_self).advance history prior step current) stable

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
