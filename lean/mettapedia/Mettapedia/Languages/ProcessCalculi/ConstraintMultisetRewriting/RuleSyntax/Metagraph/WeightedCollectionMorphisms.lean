module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves

/-!
# Changing the annotation algebra through a move

Changing coefficients does not rematch the collection, choose a
different occurrence, or set a theory's atoms from coefficient
support. A mapping may send a nonzero coefficient to zero; its
member remains in the same underlying collection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans Space)
open CollectionRoutes (Selector)
open CollectionMovement CollectionGradeGeometry

variable {K L : Type*} [Semiring K] [Semiring L]

noncomputable def mapGrade {p : Pattern} (φ : K →+* L) (s : GradedAt K p) : GradedAt L p where
  grade := Ans.mapK φ s.grade
  supported := fun j live => s.supported j (Finsupp.support_mapRange live)

theorem map_erase {I : Type*} [DecidableEq I] (φ : K →+* L) (x : Space K I) (i : I) :
    Ans.mapK φ (x.erase i) = (Ans.mapK φ x).erase i := by
  ext j
  by_cases same : j = i
  · subst j; simp
  · simp [Finsupp.erase_ne same]

theorem map_reindex (φ : K →+* L) (x : Weights K) (f : MemberId → MemberId) :
    Ans.mapK φ (x.mapDomain f) = (Ans.mapK φ x).mapDomain f :=
  (Finsupp.mapDomain_mapRange f x φ φ.map_zero φ.map_add).symm

theorem map_spend {p : Pattern} (φ : K →+* L) (s : GradedAt K p) (pick : Pick) (used : Taken p pick) :
    Ans.mapK φ (spend s pick used).grade = (spend (mapGrade φ s) pick used).grade := by
  simp only [spend,mapGrade,map_reindex,map_erase]

theorem map_give {p q : Pattern} {where_ : Placement} {value : Pattern}
    (φ : K →+* L) (s : GradedAt K p) (placed : Added p where_ value q) (w : K) :
    Ans.mapK φ (give s placed w).grade = (give (mapGrade φ s) placed (φ w)).grade := by
  simp only [give,mapGrade,Ans.mapK_add,Ans.mapK_single,map_reindex]

theorem map_transfer {p q : Pattern} (φ : K →+* L) (s : GradedAt K p) (t : GradedAt K q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : Placement) (coefficient : K) {move : Move}
    (selected : move ∈ moves carry grant p q choose where_) :
    let original := transfer s t carry grant choose where_ coefficient selected
    let interpreted := transfer (mapGrade φ s) (mapGrade φ t)
      carry grant choose where_ (φ coefficient) selected
    Ans.mapK φ original.source.grade = interpreted.source.grade ∧
      Ans.mapK φ original.target.grade = interpreted.target.grade := by
  simp only [transfer,map_spend,map_give,mapGrade,Ans.mapK_apply,map_mul,and_self]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves
