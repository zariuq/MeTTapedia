module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeContexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineHistory

/-!
# Type formation through a mixed library

The intermediate signature first accounts for the types of its
records. It still has the old equations. The checked left side of
each new equation then supplies the formation of its type. This
order avoids using an equation to justify its own type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event result)
open LeanDeclarations.Revised
open _root_.Lean (Name)

namespace TypeFormation

variable {t : Theory} {e : Event} {p : AxiomPolicy} {events : List Event}

theorem initial : Signature .empty .safe where
  products := {
    definition := by intro _ _ _ a; cases a
    equation := by rintro _ ⟨_,bad,_⟩; cases bad
  }
  constant := by intro _ _ a; cases a
  rule := by rintro _ ⟨_,bad,_⟩; cases bad

theorem staged_products (valid : t.Valid) (step : Admits p t e)
    (stable : Stable t e) (known : Signature t .safe) :
    RevisionProducts.Signature (stage t e) .safe := by
  have more := extends_prior valid step
  constructor
  · intro name ci v found allowed body U ls wf size
    rw [visible] at found
    rcases TypedSpine.origin valid step found allowed body with prior | ⟨n,A,source,typed⟩
    · exact (known.products.definition prior allowed body wf size).grow more
    have keep := stable.body valid step source
    have applied := keep.apply valid wf size typed
    have parts := RevisionProducts.endpoints valid.hidden known.products applied
      (RevisionProducts.Values.plain [])
    exact parts.1.grow more
  · intro df hit safe U ls wf size
    obtain ⟨l,r⟩ := known.products.equation (old valid hit) safe wf size
    exact ⟨l.grow more,r.grow more⟩

theorem staged (valid : t.Valid) (protectedEq : Protected (e.commit t)) (step : Admits p t e)
    (stable : Stable t e) (known : Signature t .safe) : Signature (stage t e) .safe where
  products := staged_products valid step stable known
  constant := fun ⦃_ _⦄ hit safe ⦃_ _⦄ wf size => at_stage valid protectedEq step stable known hit safe wf size
  rule := fun ⦃_⦄ hit safe ⦃_ _⦄ wf size =>
    grow (known.rule (old valid hit) safe wf size) (extends_prior valid step)

theorem advance (valid : t.Valid) (protectedEq : Protected (e.commit t)) (step : Admits p t e)
    (stable : Stable t e) (known : Signature t .safe) : Signature (e.commit t) .safe := by
  have previous := staged valid protectedEq step stable known
  have more := finish t e
  have both := (step.step.preserves valid).1
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro n ci v hit safe body U ls wf size
    rw [← visible] at hit
    exact (previous.products.definition hit safe body wf size).grow more
  · intro df active safe U ls wf size
    rcases (step.equations_iff valid).mp active with added | prior
    · obtain ⟨⟨_,_,left⟩,_,_,right⟩ := TypedSpine.issued_rule added
      rw [left,right]
      constructor <;> intro _ _ bad <;> cases bad
    obtain ⟨a,b⟩ := known.products.equation prior safe wf size
    exact ⟨a.grow both,b.grow both⟩
  · intro n ci hit safe U ls wf size
    rw [← visible] at hit
    exact grow (previous.constant hit safe wf size) more
  · intro df active safe U ls wf size
    rcases (step.equations_iff valid).mp active with added | prior
    · exact stable.new_domain valid previous step added safe wf size
    · exact grow (known.rule prior safe wf size) both

def StableFile (t : Theory) (events : List Event) :=
  ∀ before e after, events = before ++ e :: after → Stable (result t before) e

theorem sequence (valid : t.Valid) (known : Signature t .safe)
    (file : IndependentFamilies.Sequence p t events) (stable : StableFile t events)
    (protectedEq : Protected (result t events)) : Signature (result t events) .safe := by
  induction file with
  | empty => exact known
  | @next t e es here rest ih =>
    rw [result,List.foldl_cons,Event.next_eq] at protectedEq ⊢
    have after := (here.step.preserves valid).2
    have atStep := protectedEq.restrict (rest.grows after).1
    refine ih after (advance valid atStep here (stable [] e es rfl) known) ?_ protectedEq
    intro before next after split
    have given := stable (e :: before) next after (by rw [split,List.cons_append])
    rw [result,List.foldl_cons,Event.next_eq] at given
    exact given

theorem projected (run : Revision.History p t) (stable : ProjectionUniverses.Stable t)
    (protectedEq : Protected t) : Signature t .safe := by
  induction run with
  | empty => exact initial
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    have more := (here.step.preserves prior.valid).1
    exact advance prior.valid protectedEq here (.projections stable)
      (ih (stable.restrict more) (protectedEq.restrict more))

theorem history (run : Revision.History p t) (quiet : ProjectionFree.Inactive t)
    (protectedEq : Protected t) : Signature t .safe :=
  projected run (.inactive quiet) protectedEq

theorem safe_projected (run : Revision.History p t) (stable : ProjectionUniverses.Stable t)
    (pinned : p.allowUnsafe = false) : Signature t .safe :=
  projected run stable (.of_history pinned run)

theorem safe (run : Revision.History p t) (quiet : ProjectionFree.Inactive t)
    (pinned : p.allowUnsafe = false) : Signature t .safe :=
  history run quiet (.of_history pinned run)

theorem formed_projected {P : Name → Prop} {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (run : Revision.History p t) (stable : ProjectionUniverses.Stable t) (pinned : p.allowUnsafe = false)
    (ctx : ReadbackTerms.Entered .introduced U P t .safe Γ)
    (proof : Revision.Derives t U .safe Γ x y A) : RevisionProducts.Formed t .safe U Γ A :=
  regular run.valid.hidden (safe_projected run stable pinned) ctx proof

theorem formed {P : Name → Prop} {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (run : Revision.History p t) (quiet : ProjectionFree.Inactive t) (pinned : p.allowUnsafe = false)
    (ctx : ReadbackTerms.Entered .introduced U P t .safe Γ)
    (proof : Revision.Derives t U .safe Γ x y A) : RevisionProducts.Formed t .safe U Γ A :=
  formed_projected run (.inactive quiet) pinned ctx proof

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
