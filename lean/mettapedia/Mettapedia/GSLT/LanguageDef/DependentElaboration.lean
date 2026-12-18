module

public import Mettapedia.GSLT.LanguageDef.CompatibleLayers

/-!
# Elaboration inside a fibre

The first reading determines the type of the second reading. The
second procedure receives that information before constructing a
declaration. Its output already belongs to the required fibre.

A local rule for each fixed input suffices to obtain agreement on
the entire source, including failure on either side. The product
description is used in the proof and need never be enumerated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Extension.CoGSLTLayer

universe b u v i j

variable {B : Type b}
  (L : CoGSLTLayer.{b,u,i} B) (R : CoGSLTLayer.{b,v,j} B)
  (C : ∀ a, L.Fiber a → R.Fiber a → Prop)

abbrev Over (a : B) (x : L.Fiber a) := {y : R.Fiber a // C a x y}

/-- A source form for the second declaration can mention the value
of the first. Its type prevents an incompatible result. -/
abbrev FamilyReader :=
  ∀ a (x : L.Fiber a), (R.sourceGSLT a).Term → Option (Over L R C a x)

def readWith (next : FamilyReader L R C) (a : B)
    (s : (L.sourceGSLT a).Term) (t : (R.sourceGSLT a).Term) :
    Option (Σ x, Over L R C a x) :=
  match L.elaborate a s with
  | none => none
  | some x => match next a x t with
    | none => none
    | some y => some ⟨x,y⟩

def pairEquiv (a : B) : (Σ x, Over L R C a x) ≃ Pair L R C a where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (next : FamilyReader L R C)

theorem readWith_iff (a : B) (s : (L.sourceGSLT a).Term) (t : (R.sourceGSLT a).Term)
    (x : L.Fiber a) (y : Over L R C a x) :
    readWith L R C next a s t = some ⟨x,y⟩ ↔
      L.elaborate a s = some x ∧ next a x t = some y := by
  constructor
  · intro read
    unfold readWith at read
    split at read
    · contradiction
    split at read
    · contradiction
    cases read
    exact ⟨by assumption,by assumption⟩
  · rintro ⟨found,chosen⟩
    simp [readWith,found,chosen]

variable [∀ a x y, Decidable (C a x y)]

/-- Local completeness is necessary as well as sufficient. To recover
the local judgment, quote the first declaration and inspect the same
source in the joint language. -/
theorem dependent_iff :
    (∀ a x t (y : Over L R C a x), next a x t = some y ↔ R.elaborate a t = some y.val) ↔
    ∀ a s t, (readWith L R C next a s t).map (pairEquiv L R C a) =
      (compatible L R C).elaborate a (s,t) := by
  have each (a : B) (s : (L.sourceGSLT a).Term) (t : (R.sourceGSLT a).Term)
      (x : L.Fiber a) (y : Over L R C a x) :
      (readWith L R C next a s t).map (pairEquiv L R C a) = some ⟨(x,y.val),y.property⟩ ↔
        L.elaborate a s = some x ∧ next a x t = some y := by
    rw [← readWith_iff,Option.map_eq_some_iff]
    exact ⟨fun ⟨p,h,e⟩ => h.trans (congrArg some ((pairEquiv L R C a).injective e)),
      fun h => ⟨_,h,rfl⟩⟩
  constructor
  · intro exactAt a s t
    apply Option.ext
    rintro ⟨⟨x,y⟩,ok⟩
    exact (each a s t x ⟨y,ok⟩).trans
      ((and_congr Iff.rfl (exactAt a x t ⟨y,ok⟩)).trans (compatible_iff L R C a s t ⟨(x,y),ok⟩).symm)
  · intro all a x t y
    have read := each a (L.quote a x) t x y
    rw [all] at read
    have issued := compatible_iff L R C a (L.quote a x) t ⟨(x,y.val),y.property⟩
    exact (and_iff_right (L.elaborate_quote a x)).symm.trans
      (read.symm.trans (issued.trans (and_iff_right (L.elaborate_quote a x))))

#print axioms readWith_iff
#print axioms dependent_iff

end Mettapedia.GSLT.LanguageDef.Extension.CoGSLTLayer
