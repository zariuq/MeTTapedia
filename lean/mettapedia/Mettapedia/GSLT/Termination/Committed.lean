module

public import Mettapedia.GSLT.Termination.Deferred
public import Mettapedia.GSLT.Termination.Coherence

/-!
# Silent work below committed steps

A client that observes committed steps sees each as one step: one contraction with conversions at
both ends, or a nonempty block of firings. A machine that executes those steps takes smaller steps.
Each of its steps from a state standing for a committed state either completes a committed step or
is silent: it changes representative, attempts a match, or does other work that no committed step
explains.

* **What a finer machine owes.** Let a correspondence relate committed states to states of the
  finer machine, with at least one fine step for each committed step. Composed with a committed
  level that is exact with the source, the finer machine is exact with the source when its silent
  steps stop at states related to strongly normalizing committed states (`refined_exact`). When
  the committed level is related to the source by a map with a right inverse, this condition is
  also necessary (`refined_exact_iff_of_section`).
* **Possible termination with a specified result needs less.** Silence that stops at states
  related to committed normal forms carries every normal result of the source to a related normal
  form of the finer machine (`refined_normal_results`).
* **Under growth.** When the committed level is the realization of a filtered diagram and the
  finer machine grows with it, by stagewise correspondences natural in the stage with nonempty
  blocks after transport, the same obligation becomes a deferred rank on the strongly normalizing
  committed classes (`refined_exact_of_deferredRank`); with a right inverse it is equivalent to
  exactness with the source (`refined_exact_iff_deferredRank`).

The instances are separate modules: the emitted machine of authored positive paths
(`CommittedPositivePaths`) and the scoped compiler (`CommittedScoped`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Committed

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits

universe u uA uK uM v

/-- **A refinement of an exact committed level is exact with the source** when its silent steps
stop at states related to strongly normalizing committed states. -/
theorem refined_exact {A : GSLT.{uA}} {K : GSLT.{uK}} {M : GSLT.{uM}}
    {first : A.Term → K.Term → Prop} (exact : TerminationExact first)
    (C : OperationalCorrespondence K M) (positive : PositiveImplementation C.related)
    (silence : ∀ {k m}, C.related k m → StronglyNormalizing K k →
      Acc (fun next state => Silent C.toOperationalReadback k state next) m) :
    TerminationExact (Relation.Comp first C.related) :=
  Coherence.TerminationExact.comp exact ((terminationExact_iff_silence C positive).mpr silence)

/-- **With a committed level reached by a map with a right inverse, a finer machine is exact with
the source exactly when its silent steps stop** at states related to strongly normalizing
committed states. -/
theorem refined_exact_iff_of_section {A : GSLT.{uA}} {K : GSLT.{uK}} {M : GSLT.{uM}}
    (f : A.Term → K.Term) (g : K.Term → A.Term) (section_ : ∀ z, f (g z) = z)
    (committedExact : TerminationExact (fun x z => f x = z))
    (C : OperationalCorrespondence K M) (positive : PositiveImplementation C.related) :
    TerminationExact (A := A) (B := M) (fun x m => C.related (f x) m) ↔
      ∀ {z m}, C.related z m → StronglyNormalizing K z →
        Acc (fun next state => Silent C.toOperationalReadback z state next) m := by
  rw [← terminationExact_iff_silence C positive]
  constructor
  · intro refined
    refine ⟨fun {z m} here => ?_, fun {z m} here => ?_⟩
    · have here' : C.related (f (g z)) m := by
        rw [section_ z]
        exact here
      exact (committedExact.weak (section_ z)).symm.trans (refined.weak here')
    · have here' : C.related (f (g z)) m := by
        rw [section_ z]
        exact here
      exact (committedExact.strong (section_ z)).symm.trans (refined.strong here')
  · intro exactC
    exact ⟨fun {_ _} here => (committedExact.weak rfl).trans (exactC.weak here),
      fun {_ _} here => (committedExact.strong rfl).trans (exactC.strong here)⟩

/-- **Normal results are carried below a committed level** when silence stops at states related
to committed normal forms: a source run to a normal form, carried to the committed level by a
translation that keeps normal forms, is matched by a run of the finer machine to a normal form
related to the committed image of the result. -/
theorem refined_normal_results {A : GSLT.{uA}} {K : GSLT.{uK}} {M : GSLT.{uM}}
    (f : OperationalTranslation A K) (keepsNormal : ∀ y, A.IsNormalForm y → K.IsNormalForm (f.mapTerm y))
    (C : OperationalCorrespondence K M)
    (silence : ∀ {z m}, C.related z m → K.IsNormalForm z →
      Acc (fun next state => Silent C.toOperationalReadback z state next) m)
    {x y : A.Term} (path : A.MultiStep x y) (normal : A.IsNormalForm y) {m : M.Term}
    (here : C.related (f.mapTerm x) m) :
    ∃ final, M.MultiStep m final ∧ M.IsNormalForm final ∧ C.related (f.mapTerm y) final :=
  evaluation_preserved_of_silence C silence here (carryPath f path) (keepsNormal y normal)

/-! ## Under growth -/

section Growth

variable {A : GSLT.{uA}} {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
  {K N : J ⥤ OperationalTheory.{u}}

/-- **Below a growing committed level.** If the committed realization is exact with the source and
the finer machine grows with it, with nonempty blocks after transport, a deferred rank on the
strongly normalizing committed classes makes the realized finer machine exact with the source. -/
theorem refined_exact_of_deferredRank {first : A.Term → Term K → Prop}
    (committedExact : TerminationExact (B := theory K) first)
    (C : Filtered.StagewiseCorrespondence K N) (eventually : C.EventuallyPositive)
    {W : Type v} [Preorder W] [WellFoundedLT W]
    (r : Filtered.DeferredRank C (StronglyNormalizing (theory K)) W) :
    TerminationExact (A := A) (B := theory N) (Relation.Comp first C.Related) :=
  Coherence.TerminationExact.comp committedExact (r.terminationExact eventually)

/-- **Below a growing committed level reached by a map with a right inverse, the realized finer
machine is exact with the source exactly when a deferred ordinal rank exists** on the strongly
normalizing committed classes. -/
theorem refined_exact_iff_deferredRank (f : A.Term → Term K) (g : Term K → A.Term)
    (section_ : ∀ z, f (g z) = z)
    (committedExact : TerminationExact (B := theory K) (fun x z => f x = z))
    (C : Filtered.StagewiseCorrespondence K N) (eventually : C.EventuallyPositive) :
    TerminationExact (A := A) (B := theory N) (fun x m => C.Related (f x) m) ↔
      Nonempty (Filtered.DeferredRank C (StronglyNormalizing (theory K)) Ordinal.{u}) := by
  refine (refined_exact_iff_of_section f g section_ committedExact C.correspondence
    (C.positive_of_eventually eventually)).trans ?_
  refine Iff.trans ?_ (C.silence_iff_deferredRank (StronglyNormalizing (theory K)))
  exact ⟨fun silence {_ _} inScope here => silence here inScope,
    fun silence {_ _} here inScope => silence inScope here⟩

end Growth

#print axioms refined_exact
#print axioms refined_exact_iff_of_section
#print axioms refined_normal_results
#print axioms refined_exact_of_deferredRank
#print axioms refined_exact_iff_deferredRank

end Mettapedia.GSLT.Termination.Committed
