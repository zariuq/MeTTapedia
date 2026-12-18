module

public import Mettapedia.GSLT.Core.IndexedOperational

/-!
# Comparing presentations of a reduction system

The second presentation supplies two relations on the same carrier.
Agreement on conversion and primitive reduction is enough to transport
the laws of a GSLT. The transported theory uses the second presentation
for both operations. No decidability or finiteness is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory

universe u

structure OperationalComparison (S : GSLT.{u}) where
  conversion : S.Term → S.Term → Prop
  reduction : S.Term → S.Term → Prop
  converts : ∀ x y, conversion x y ↔ S.Equiv x y
  steps : ∀ x y, reduction x y ↔ S.Step x y

namespace OperationalComparison

variable {S : GSLT.{u}} (A : OperationalComparison S)

def equations : Setoid S.Term where
  r := A.conversion
  iseqv :=
    let e := S.equations.iseqv
    ⟨fun x => (A.converts _ _).mpr (e.refl x),
      fun h => (A.converts _ _).mpr (e.symm ((A.converts _ _).mp h)),
      fun h k => (A.converts _ _).mpr
        (e.trans ((A.converts _ _).mp h) ((A.converts _ _).mp k))⟩

def target : GSLT where
  Term := S.Term
  equations := A.equations
  rewrites := A.reduction
  rewrites_resp_left := by
    intro x y z h r
    obtain ⟨v,p,q⟩ := S.rewrites_resp_left ((A.converts x y).mp h) ((A.steps x z).mp r)
    exact ⟨v,(A.steps y v).mpr p,(A.converts z v).mpr q⟩
  rewrites_resp_right := by
    intro x y z r h
    exact (A.steps x z).mpr (S.rewrites_resp_right ((A.steps x y).mp r) ((A.converts y z).mp h))

def iso : (⟨S⟩ : OperationalTheory) ≅ ⟨A.target⟩ where
  hom :=
    { mapTerm := id
      mapEquiv := (A.converts _ _).mpr
      mapStep := (A.steps _ _).mpr }
  inv :=
    { mapTerm := id
      mapEquiv := (A.converts _ _).mp
      mapStep := (A.steps _ _).mp }
  hom_inv_id := OperationalTranslation.ext rfl
  inv_hom_id := OperationalTranslation.ext rfl

end OperationalComparison
end Mettapedia.GSLT.IndexedOperational
