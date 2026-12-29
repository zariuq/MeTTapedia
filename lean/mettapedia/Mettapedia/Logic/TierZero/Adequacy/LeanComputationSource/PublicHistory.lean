module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicFile
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionCatalog

/-!
# Extending the library after level reconstruction

One publication adds exactly its printed records and equations.
The field levels reconstructed for the reference proof leave the
projection test and the four dependency addresses unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Core (Event)
open ThreeFamilies (Symbol)
open StandardDirectory (Directory Matches)
open DeclarationOrder (Library)
open PublicationOrder (Vacant)
open LeanDeclarations.Revised (Admits records)
open CollectedFamilies (Restores Justified)
open ProjectionUniverses (Catalog checked)

namespace PublicArticle

structure Base {N : Type} (f : Symbol → N) (α : AxiomPolicy) (old : Library N) (t : Theory) : Prop where
  history : History α t
  catalog : Catalog t
  ordered : (old.map Prod.fst).Nodup
  addresses : Directory f old t

variable {N : Type} {f : Symbol → N} {α : AxiomPolicy} {old : Library N}
    {t : Theory} {e e' : Event} {es : List Event} {j : N} {line : Files.Says N}

theorem start (f : Symbol → N) (α : AxiomPolicy) : Base f α [] .empty :=
  ⟨.empty,.initial,.nil,StandardDirectory.initial _⟩

theorem edition (run : History α t) : t.earlierGuard = .semEqZero := by
  induction run with
  | empty => rfl
  | step _ event ih => cases event <;> exact ih

theorem Base.prefix (prior : Base f α old t) (pinned : α.allowUnsafe = false) :
    FamilyReading.Prefix t :=
  .of_history prior.history pinned prior.catalog.stable

theorem Base.advance (prior : Base f α old t) (reserved : Matches f old t j line e)
    (apart : j ∉ old.map Prod.fst) (vacant : Vacant t e)
    (distinct : ((records t e).map ConstInfo.name).Nodup)
    (test : ProjectionUniverses.check (records t e) = true) (same : Restores e e') (step : Admits α t e') :
    Base f α ((j,line)::old) (e.commit t) := by
  obtain ⟨next,words,_⟩ := same.action t
  refine ⟨?_,?_,List.nodup_cons.mpr ⟨apart,prior.ordered⟩,
    prior.addresses.advance reserved vacant distinct⟩
  · rw [← next]
    exact .step prior.history step.step
  · rw [← next]
    exact prior.catalog.extend prior.history.valid step (words ▸ test)

theorem prepend (same : Restores e e') (step : Admits α t e') (tail : Justified α (e.commit t) es) :
    Justified α t (e::es) := by
  obtain ⟨final,aligned,done⟩ := tail
  rw [← (same.action t).1] at done
  exact ⟨e'::final,.cons same aligned,.next step done⟩

theorem projection_tests (t : Theory) (e : Event) (es : List Event) :
    checked t (e::es) = true ↔ ProjectionUniverses.check (records t e) = true ∧ checked (e.commit t) es = true := by
  rw [checked,checked,funext (PublicationSlots.records_at t e),List.all_cons,Bool.and_eq_true]

end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
