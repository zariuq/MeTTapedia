module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineExposure
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeStability

/-!
# Recovering typed application spines after mixed histories

The only declaration step that needs a level stability check is
a transparent, polymorphic, safe definition whose body is an
application. Its typing must be specialized in the earlier theory.
It is enough that any active dependent records already had a
stable structure universe. Later records do not affect a
specialization already obtained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open LeanDeclarations.Revised
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace TypedSpine

variable {t u : Theory} {p : AxiomPolicy} {e : Event} {events : List Event}

def AtIssue (t : Theory) (e : Event) :=
  ∀ n U A f x, e = .constant (.defnInfo n U A (.app f x) .safe) →
    TypeFormation.Uniform t U

def Uniform (t : Theory) :=
  ∀ n U A f x, t.visible.lookup n = some (.defnInfo n U A (.app f x) .safe) →
    TypeFormation.Uniform t U

def Stable (t : Theory) (events : List Event) :=
  ∀ before e after, events = before ++ e :: after → AtIssue (result t before) e

theorem inactive_before (grow : Revision.Grows t u) (quiet : ProjectionFree.Inactive u) :
    ProjectionFree.Inactive t :=
  fun ⦃_ _ _ _ _ _ _ _ _ _ _⦄ seen yes => quiet (grow.visible.lookup seen) (grow.keep yes)

theorem Uniform.before (all : Uniform u) (grow : Revision.Grows t u) : Uniform t :=
  fun _ _ _ _ _ hit => (all _ _ _ _ _ (grow.visible.lookup hit)).restrict grow

theorem Uniform.at_issue (valid : t.Valid) (step : Admits p t e) (all : Uniform (e.commit t)) :
    AtIssue t e := by
  rintro n U A f x rfl
  have added : ((Event.constant (.defnInfo n U A (.app f x) .safe)).commit t).env.lookup n =
      some (.defnInfo n U A (.app f x) .safe) :=
    step.lookup_iff.mpr (.inl ⟨List.mem_cons_self,rfl⟩)
  obtain ⟨grow,next⟩ := step.step.preserves valid
  refine (all n U A f x ?_).restrict grow
  rw [Theory.visible,next.revision]
  exact Option.map_eq_some_iff.mpr ⟨_,added,rfl⟩

theorem initial : Signature .empty .safe where
  definition := by intro n ci v hit; cases hit
  equation := by rintro _ ⟨_,bad,_⟩; cases bad

theorem advance (valid : t.Valid) (step : Admits p t e) (ok : Signature t .safe)
    (stable : AtIssue t e) : Signature (e.commit t) .safe := by
  have grow := (step.step.preserves valid).1
  constructor
  · intro n ci v hit allowed body U ls good size
    rcases origin valid step hit allowed body with old | ⟨name,A,source,typed⟩
    · exact (ok.definition old allowed body good size).grow grow
    cases v with
    | app f x =>
      have applied := (stable name ci.uvars A f x source).apply valid good size typed
      have unbound : Values t U .safe [] := by intro _ _ _ h; cases h
      exact ((endpoints valid.hidden ok applied unbound).1.grow grow)
    | _ => exact .bare (by nofun)
  · intro df used legal U ls good size
    rcases (step.equations_iff valid).mp used with added | old
    · exact (issued_rule added).spines
    · obtain ⟨l,r⟩ := ok.equation old legal good size
      exact ⟨l.grow grow,r.grow grow⟩

theorem history (run : Revision.History p t) (all : Uniform t) : Signature t .safe := by
  induction run with
  | empty => exact initial
  | step prior step ih =>
    obtain ⟨_,published,rfl⟩ := step_iff.mp step
    exact advance prior.valid published (ih (all.before (published.step.preserves prior.valid).1))
      (all.at_issue prior.valid published)

theorem projected (run : Revision.History p t) (stable : ProjectionUniverses.Stable t) :
    Signature t .safe :=
  history run (fun _ _ _ _ _ _ => .inr stable)

theorem inactive (run : Revision.History p t) (quiet : ProjectionFree.Inactive t) :
    Signature t .safe :=
  projected run (.inactive quiet)

theorem sequence (valid : t.Valid) (ok : Signature t .safe)
    (file : IndependentFamilies.Sequence p t events) (stable : Stable t events) :
    Signature (result t events) .safe := by
  induction file with
  | empty => exact ok
  | @next t e es here rest ih =>
    rw [result,List.foldl_cons,Event.next_eq]
    refine ih (here.step.preserves valid).2 (advance valid here ok (stable [] e es rfl)) ?_
    intro before next after split
    have given := stable (e :: before) next after (by rw [split,List.cons_append])
    rw [result,List.foldl_cons,Event.next_eq] at given
    exact given

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
