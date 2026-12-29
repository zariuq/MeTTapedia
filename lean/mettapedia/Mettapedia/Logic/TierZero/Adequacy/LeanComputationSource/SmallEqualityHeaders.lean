module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityNumbers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleHeaders

/-!
# Type and field rankings after changing equality elimination

The component containing equality permits no projection. Its
headers and the headers of any disjoint scheduled article each
carry a ranking of constant types and proof fields. The combined
signature inherits them, regardless of the declaration order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised (Admits)

namespace SmallEquality

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open IndependentSignatures (HeaderEvent headers)
open InertShapeInversion (PropStructTheory)
open MixedArticleAgreement (publications)
open Revision.Core (result)
open BranchSchedule

noncomputable section

namespace Stage

variable {xs : List Command} {zs : List Event} {s : Stage} {large : Bool}

theorem kinds (s : Stage) : ∀ e ∈ s.events, HeaderEvent e := by
  have first := HeaderEvent.family basis
  cases s with
  | equality => exact List.forall_mem_singleton.mpr first
  | classes => exact List.forall_mem_cons.mpr ⟨first,List.forall_mem_singleton.mpr .quotient⟩
  | sound =>
    exact List.forall_mem_cons.mpr ⟨first,
      List.forall_mem_cons.mpr ⟨.quotient,List.forall_mem_singleton.mpr .assumption⟩⟩

theorem headers_ranked (s : Stage) : PropStructTheory (headers s.theory) := by
  have rank := IndependentSignatures.header_ranks s.kinds s.sequence (.inactive s.no_projections)
  exact rank.quiet (IndependentSignatures.headers_valid s.history.valid) s.no_projections
    (fun ⦃_ _⦄ seen => s.no_bodies seen) (IndependentSignatures.no_laws _)

theorem disjoint_model (good : ordered [] xs = true)
    (order : Shuffle s.events (publications (actions large xs)) zs)
    (absent : Entry.standard .equality ∉ published xs) :
    PropStructTheory (headers (result .empty zs)) :=
  (combined good order absent).headers.ranked s.headers_ranked (header_model large good)

theorem header_tests (good : ordered [] xs = true)
    (order : Shuffle s.events (publications (actions large xs)) zs) :
    (∀ before item after, zs = before ++ item::after →
      Admits .standard (headers (result .empty before)) item) ↔
      Entry.standard .equality ∉ published xs := by
  have seen : ∀ e ∈ zs, HeaderEvent e := by
    intro e used
    rcases List.mem_append.mp (order.perm_append.mem_iff.mp used) with left | right
    · exact s.kinds _ left
    rw [issued] at right
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    exact header_event _ _
  exact (IndependentSignatures.headers_iff .empty seen).symm.trans (criterion good order)

theorem retained_headers (good : ordered [] xs = true)
    (order : Shuffle s.events (publications (actions large xs)) zs)
    (support : published xs ⊆ fourTopics) {earlier : Theory} :
    PropStructTheory (headers (IndependentSignatures.keeping earlier (result .empty zs))) :=
  disjoint_model good order (no_original support)

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
