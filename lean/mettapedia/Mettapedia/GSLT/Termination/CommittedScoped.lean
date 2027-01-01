module

public import Mettapedia.GSLT.Termination.Silence
public import Mettapedia.GSLT.Termination.Covers
public import Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch

/-!
# The scoped compiler: committed contractions and the moves below them

* **The committed relation**, one contraction with conversions at both ends, has exactly the source
  steps, so it is termination exact with the source with no silent step (`Scoped.graph_exact`).
* **The machine moves** take a conversion as a step of its own. They stand for the source up to
  its equations, with nonempty blocks (`Scoped.movesCorrespondence`, `Scoped.moves_positive`).
  Conversion is reflexive, so at a source normal form the reflexive conversion is a silent step
  that never stops (`Scoped.moves_silence_diverges`); the moves are not termination exact once the
  source has a normal form (`Scoped.moves_not_exact`). Termination is a property of the committed
  relation; below it, conversions must be absorbed into the committed step or oriented so that they
  stop.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Committed.Scoped

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source) (mode : ScopedContexts.Reading)
  (select : Nat → Bool)

/-- The committed relation: one contraction with conversions at both ends. -/
abbrev committed : GSLT := BehavioralSearch.Scoped.graph select mode (ScopedContexts.compile env lang)

theorem graph_cover :
    StepCover (ScopedContexts.source env lang mode) (committed env lang mode select) id where
  mapStep := fun step => (BehavioralSearch.Scoped.outgoing_iff select mode env lang _ _).mpr step
  liftStep := fun step =>
    ⟨_, (BehavioralSearch.Scoped.outgoing_iff select mode env lang _ _).mp step, rfl⟩

/-- **The committed relation is termination exact with the source**, with no silent step. -/
theorem graph_exact :
    TerminationExact (A := ScopedContexts.source env lang mode) (B := committed env lang mode select)
      Eq where
  weak := by
    rintro x _ rfl
    exact weaklyNormalizing_iff_of_cover (graph_cover env lang mode select) x
  strong := by
    rintro x _ rfl
    exact stronglyNormalizing_iff_of_cover (graph_cover env lang mode select) x

/-- The machine moves: a firing, or a conversion taken as a step of its own. -/
abbrev moves : GSLT :=
  equalityGSLT Pattern (ScopedContexts.move mode select (ScopedContexts.compile env lang))

theorem conversion_move {s t : Pattern} (same : Equivalent env lang s t) :
    (moves env lang mode select).Step s t :=
  (ScopedContexts.move_iff env lang mode select s t).mpr (.inr same)

/-- **The moves stand for the source up to equivalence.** A conversion stays with the source
state; a firing is a source step. -/
def movesCorrespondence :
    OperationalCorrespondence (ScopedContexts.source env lang mode) (moves env lang mode select) where
  related a t := Equivalent env lang a t
  readStep := by
    intro a t t' here step
    have e := (equivalentSetoid env lang).iseqv
    rcases (ScopedContexts.move_iff env lang mode select t t').mp step with firing | same
    · exact .inr ⟨t', ⟨t, t', here, firing, e.refl t'⟩, e.refl t'⟩
    · exact .inl (e.trans here same)
  forward := by
    intro a b t here step
    have e := (equivalentSetoid env lang).iseqv
    obtain ⟨redex, contractum, before, firing, after⟩ := step
    refine ⟨contractum, (executionPath_nonempty_iff_multiStep _ _ _).mpr ?_, e.symm after⟩
    exact .step (conversion_move env lang mode select (e.trans (e.symm here) before))
      (.step ((ScopedContexts.move_iff env lang mode select redex contractum).mpr (.inl firing))
        (.refl _))

theorem moves_positive :
    PositiveImplementation (movesCorrespondence env lang mode select).related := by
  intro a b t here step
  have e := (equivalentSetoid env lang).iseqv
  obtain ⟨redex, contractum, before, firing, after⟩ := step
  exact ⟨contractum,
    .tail (.single (conversion_move env lang mode select (e.trans (e.symm here) before)))
      ((ScopedContexts.move_iff env lang mode select redex contractum).mpr (.inl firing)),
    e.symm after⟩

/-- At a source normal form the reflexive conversion is silent. -/
theorem moves_silent_at_normal {a : Pattern}
    (normal : (ScopedContexts.source env lang mode).IsNormalForm a) :
    Silent (movesCorrespondence env lang mode select).toOperationalReadback a a a := by
  have e := (equivalentSetoid env lang).iseqv
  exact ⟨e.refl a, conversion_move env lang mode select (e.refl a), e.refl a,
    fun ⟨b, step, _⟩ => normal ⟨b, step⟩⟩

/-- **Silence below the scoped moves never stops at a source normal form.** -/
theorem moves_silence_diverges {a : Pattern}
    (normal : (ScopedContexts.source env lang mode).IsNormalForm a) :
    ¬ Acc (fun next state =>
      Silent (movesCorrespondence env lang mode select).toOperationalReadback a state next) a :=
  not_acc_iff_exists_descending_chain.mpr
    ⟨fun _ => a, rfl, fun _ => moves_silent_at_normal env lang mode select normal⟩

/-- **The moves are not termination exact** once the source has a normal form. -/
theorem moves_not_exact {a : Pattern}
    (normal : (ScopedContexts.source env lang mode).IsNormalForm a) :
    ¬ TerminationExact (movesCorrespondence env lang mode select).related := by
  intro exact
  have silence : ∀ {b : Pattern} {t : Pattern}, Equivalent env lang b t →
      StronglyNormalizing (ScopedContexts.source env lang mode) b →
      Acc (fun next state =>
        Silent (movesCorrespondence env lang mode select).toOperationalReadback b state next) t :=
    (terminationExact_iff_silence (movesCorrespondence env lang mode select)
      (moves_positive env lang mode select)).mp exact
  exact moves_silence_diverges env lang mode select normal
    (silence ((equivalentSetoid env lang).iseqv.refl a) (stronglyNormalizing_of_isNormalForm normal))

#print axioms graph_exact
#print axioms movesCorrespondence
#print axioms moves_positive
#print axioms moves_silence_diverges
#print axioms moves_not_exact

end Mettapedia.GSLT.Termination.Committed.Scoped
