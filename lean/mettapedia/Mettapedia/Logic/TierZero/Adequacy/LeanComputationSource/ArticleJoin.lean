module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleInterleaving
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ClosedRowSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionUniverses

/-!
# Independent signatures for interleaved declarations

Name separation and the two independent histories suffice for all
order-preserving interleavings. The reconstruction also applies
to a permutation which is known separately to be admissible. It
preserves the checked structure permissions of both components.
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
open IndependentFamilies (Sequence)
open _root_.Lean (Name)

namespace IndependentSignatures

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open FamilySchedules (Holds Fact)
open Revision.Core (result)
open ProjectionUniverses (Stable)

variable {p : AxiomPolicy} {xs ys zs : List Event} {n : Name} {ci : ConstInfo}

theorem visible_in_names (accepted : Sequence p .empty xs)
    (seen : (result .empty xs).visible.lookup n = some ci) : n ∈ IndependentFamilies.names .empty xs := by
  rw [Theory.visible,(accepted.grows Theory.init).2.revision] at seen
  change ((result .empty xs).env.lookup n).map ConstInfo.hideProof = some ci at seen
  obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp seen
  rcases (NameCoverage.lookup Theory.init accepted).mp found with here | earlier
  · exact List.mem_map.mpr ⟨_,here⟩
  · cases earlier

variable (left : Sequence p .empty xs) (right : Sequence p .empty ys)
    (apart : List.Disjoint (IndependentFamilies.names .empty xs) (IndependentFamilies.names .empty ys))
include left right apart

theorem joined_order (whole : Sequence p .empty zs) (order : zs.Perm (xs ++ ys)) :
    Join (result .empty xs) (result .empty ys) (result .empty zs) := by
  obtain ⟨first,one⟩ := left.grows Theory.init
  obtain ⟨second,two⟩ := right.grows Theory.init
  obtain ⟨total,all⟩ := whole.grows Theory.init
  have serial := IndependentArticles.join Theory.init left right apart
  have facts (f : Fact) : Holds (result .empty zs) f ↔
      Holds (result .empty xs) f ∨ Holds (result .empty ys) f := by
    rw [(PublicationPermutation.reorder Theory.init whole serial order).1]
    exact IndependentArticles.interleaving_facts Theory.init left right apart (.append _ _) f
  exact join_of_facts one two all (grows first total (fun f h => (facts f).mpr (.inl h)))
    (grows second total (fun f h => (facts f).mpr (.inr h)))
    (fun _ _ _ l r => apart (visible_in_names left l) (visible_in_names right r))
    (fun f => (facts f).mp)

theorem joined_shuffle (order : Shuffle xs ys zs) :
    Join (result .empty xs) (result .empty ys) (result .empty zs) :=
  joined_order left right apart (IndependentArticles.shuffle Theory.init left right apart order)
    order.perm_append

omit left right apart

variable {a b t : Theory}

theorem Join.laws_iff (parts : Join a b t) (df : Equation) :
    t.equations df ↔ a.equations df ∨ b.equations df :=
  ⟨fun h => parts.equations h,fun h => h.elim (fun a => parts.left.laws a) (fun b => parts.right.laws b)⟩

theorem Join.inactive (parts : Join a b t) (l : ProjectionFree.Inactive a)
    (r : ProjectionFree.Inactive b) : ProjectionFree.Inactive t := by
  intro _ _ _ _ _ _ _ _ _ _ _ head grant
  rcases parts.cover head with first | second
  · exact l first (parts.first first grant).1
  · exact r second (parts.second second grant).1

theorem Join.stable (parts : Join a b t) (l : Stable a) (r : Stable b) : Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ head grant _ _ _ _ ctor _ _ shape
  rcases parts.cover head with first | second
  · obtain ⟨eligible,earlier⟩ := parts.first first grant
    exact l first eligible (earlier ctor) shape
  · obtain ⟨eligible,earlier⟩ := parts.second second grant
    exact r second eligible (earlier ctor) shape

theorem Join.no_delta (parts : Join a b t)
    (l : ∀ ⦃n c⦄, a.visible.lookup n = some c → c.deltaValue? = none)
    (r : ∀ ⦃n c⦄, b.visible.lookup n = some c → c.deltaValue? = none)
    (hit : t.visible.lookup n = some ci) : ci.deltaValue? = none :=
  (parts.cover hit).elim (fun h => l h) (fun h => r h)

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
