module

public import Mettapedia.GSLT.Termination.Committed
public import Mettapedia.GSLT.Compilation.Correctness.NormalResults

/-!
# Below the emitted blocks of authored positive paths

The emitted machine of a filtered diagram of authored positive paths is termination exact with the
source, through a translation with an inverse (`PositivePaths.termination`). The results of
`Committed` apply to it:

* a finer machine is exact with the source exactly when its silent steps stop at states related
  to strongly normalizing emitted states (`PositivePaths.refined_exact_iff`);
* a normal result of the source is reached by the finer machine at a related normal form when
  silence stops at states related to emitted normal forms (`PositivePaths.refined_results`);
* a finer machine that grows with the diagram, with nonempty blocks after transport, is exact with
  the source exactly when a deferred ordinal rank exists on the strongly normalizing emitted
  classes (`PositivePaths.realized_refined_exact_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Committed.PositivePaths

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.PositivePaths
open Mettapedia.GSLT.IndexedOperational.OperationalColimits

universe uM

variable (X : IndDiagram Object) {M : GSLT.{uM}}

/-- **A finer machine below the committed blocks is exact with the source exactly when its silent
steps stop** at states related to strongly normalizing committed states. -/
theorem refined_exact_iff (C : OperationalCorrespondence (machine X) M)
    (positive : PositiveImplementation C.related) :
    TerminationExact (A := theory (steps X)) (B := M)
        (fun x m => C.related ((translate X).mapTerm x) m) ↔
      ∀ {z m}, C.related z m → StronglyNormalizing (machine X) z →
        Acc (fun next state => Silent C.toOperationalReadback z state next) m :=
  refined_exact_iff_of_section (translate X).mapTerm (readback X).mapTerm (machine_roundtrip X)
    (termination X) C positive

/-- **Normal results are carried below the committed blocks** when silence stops at states related
to committed normal forms. -/
theorem refined_results (C : OperationalCorrespondence (machine X) M)
    (silence : ∀ {z m}, C.related z m → (machine X).IsNormalForm z →
      Acc (fun next state => Silent C.toOperationalReadback z state next) m)
    {x y : (theory (steps X)).Term} (result : NormalResult (theory (steps X)) x y) {m : M.Term}
    (here : C.related ((translate X).mapTerm x) m) :
    ∃ final, M.MultiStep m final ∧ M.IsNormalForm final ∧
      C.related ((translate X).mapTerm y) final :=
  refined_normal_results (translate X) (fun y normal => ((cover X).normal_iff y).mp normal) C
    silence result.1 result.2 here

/-- **A finer machine growing with the diagram is exact with the source exactly when a deferred
ordinal rank exists** on the strongly normalizing committed classes, given nonempty blocks after
transport. -/
theorem realized_refined_exact_iff {N : X.I ⥤ OperationalTheory.{0}}
    (C : Filtered.StagewiseCorrespondence (X.F ⋙ emitted) N) (eventually : C.EventuallyPositive) :
    TerminationExact (A := theory (steps X)) (B := theory N)
        (fun x m => C.Related ((translate X).mapTerm x) m) ↔
      Nonempty (Filtered.DeferredRank C (StronglyNormalizing (machine X)) Ordinal.{0}) :=
  refined_exact_iff_deferredRank (translate X).mapTerm (readback X).mapTerm (machine_roundtrip X)
    (termination X) C eventually

#print axioms refined_exact_iff
#print axioms refined_results
#print axioms realized_refined_exact_iff

end Mettapedia.GSLT.Termination.Committed.PositivePaths
