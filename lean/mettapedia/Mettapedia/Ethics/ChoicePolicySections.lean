module

public import Mettapedia.CategoryTheory.LocalSections
public import Mettapedia.Ethics.FoundationalMeaningChoicePoint

/-! # Local policies over observable situations

A section selects one action per reachable observation and must meet the
same contract in every world with that observation. Policies restrict along
inclusions of observable domains. Over an arbitrary cover the selection
and its pointwise warrant glue uniquely when the selections agree on
overlaps. Constraints coupling distinct decisions across time require
their own semantics.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.FoundationalMeaningChoicePoint.PolicySections
open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory LocalSections

universe u v w i
variable {W : Type u} {K : Type v} {A : Type w} (view : W → K) (contract : W → A → Prop)

/-- Work over reachable observations, so a recommendation always has an
actual preimage. -/
def Section (domain : Set (Set.range view)) :=
  {choose : LocalSections.Section domain A // ∀ k : domain,
    choose k ∈ common contract {world | view world = k.val.val}}

def restrict {small large : Set (Set.range view)} (inc : small ⊆ large)
    (policy : Section view contract large) : Section view contract small :=
  ⟨LocalSections.restrict inc policy.val, fun k => policy.property ⟨k.val,inc k.property⟩⟩

def presheaf : (Set (Set.range view))ᵒᵖ ⥤ Type (max v w) where
  obj U := Section view contract U.unop
  map inclusion := TypeCat.ofHom (restrict view contract inclusion.unop.le)
  map_id _ := by apply TypeCat.Hom.ext; rfl
  map_comp _ _ := by apply TypeCat.Hom.ext; rfl

/-- Both necessity of compatibility and uniqueness are on the observable
domain; a planner never chooses with privileged access to the hidden world. -/
theorem gluing_iff {Index : Type i} (cover : Index → Set (Set.range view))
    (localPolicy : ∀ j, Section view contract (cover j)) :
    FamilyCompatible cover (fun j => (localPolicy j).val) ↔
      ∃! global : Section view contract (⋃ j, cover j),
        ∀ j, restrict view contract (Set.subset_iUnion cover j) global = localPolicy j := by
  constructor
  · intro compatible
    obtain ⟨glued,matchAt,unique⟩ := (family_gluing_iff cover _).mp compatible
    have warrant : ∀ k : (⋃ j, cover j), glued k ∈ common contract {world | view world = k.val.val} := by
      intro k
      obtain ⟨j,inside⟩ := Set.mem_iUnion.mp k.property
      have same := congrFun (matchAt j) ⟨k.val,inside⟩
      change glued k = (localPolicy j).val ⟨k.val,inside⟩ at same
      rw [same]
      exact (localPolicy j).property ⟨k.val,inside⟩
    refine ⟨⟨glued,warrant⟩,fun j => Subtype.ext (matchAt j),?_⟩
    intro other agrees
    exact Subtype.ext (unique other.val (fun j => congrArg Subtype.val (agrees j)))
  · rintro ⟨global,agrees,_⟩
    intro j k obs hj hk
    have l := congrFun (congrArg Subtype.val (agrees j)) ⟨obs,hj⟩
    have r := congrFun (congrArg Subtype.val (agrees k)) ⟨obs,hk⟩
    exact l.symm.trans r

end Mettapedia.Ethics.FoundationalMeaningChoicePoint.PolicySections
