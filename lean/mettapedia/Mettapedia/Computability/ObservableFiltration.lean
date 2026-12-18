module

public import Mettapedia.CategoryTheory.ObservationTranslations
public import Mettapedia.Computability.FragmentwiseComputationalTrinityExactness
public import Mettapedia.Computability.OpenComputationalTrinity

/-!
# Fragments of a comparison of realized observations

A substitution-stable restriction on the sources selects a fragment
of each observed face. An invertible translation of records is exact
on these images. Enlarging the permitted sources then gives compatible
inclusions of all three fragments; it need not add a visible record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.ObservableFiltration

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.ObservationPresheaf
open ComputationalTrinity FragmentwiseComputationalTrinity
open FragmentwiseComputationalTrinityExactness OpenComputationalTrinity

universe u v w

variable {C : Type u} [Category.{v} C]
    {X : Face.{u,v,max u v w} C} {A B : C → Type (max u v w)}
    {p : (Mettapedia.CategoryTheory.ObservationPresheaf.forget C).obj X ⟶ A}
    {q : (Mettapedia.CategoryTheory.ObservationPresheaf.forget C).obj X ⟶ B}

theorem exact_image (h : Preserves p q (𝟙 X)) (k : Preserves q p (𝟙 X))
    (fragment : Constraint X) :
    ExactBridge (translate h) (fragment.pushforward (represent p))
      (fragment.pushforward (represent q)) where
  sound := by
    rintro c _ ⟨_,⟨x,yes,rfl⟩,rfl⟩
    exact ⟨x,yes,(translated h c x).symm⟩
  complete := by
    rintro c _ ⟨x,yes,rfl⟩
    exact ⟨_,⟨x,yes,rfl⟩,translated h c x⟩
  faithful := by
    intro c x y _ _ eq
    exact (injective_iff h c).mpr (k c) eq

section General

variable {F : Face.{u,v,w} C} {S T : Constraint F}

def inclusion (sub : S.Entails T) :
    Constraint.constraintSubface S ⟶ Constraint.constraintSubface T where
  app c := TypeCat.ofHom fun x => ⟨x.val,sub c _ x.property⟩
  naturality _ _ _ := rfl

theorem included (sub : S.Entails T) (c : Cᵒᵖ) : Function.Injective ((inclusion sub).app c) := by
  intro x y eq
  apply Subtype.ext
  have h := congrArg (fun z : {w : F.obj c // T.holds c w} => z.val) eq
  exact h

variable {comp : Comparison.{u,v,w} C}

def restrict (slice : ExactFragmentwiseComparison comp) : Comparison C where
  program := Constraint.constraintSubface slice.programFragment
  logic := Constraint.constraintSubface slice.logicFragment
  space := Constraint.constraintSubface slice.spaceFragment
  programToLogic := slice.programLogic.restrictedNatTrans
  logicToSpace := slice.logicSpace.restrictedNatTrans
  programToSpace := slice.programSpace.restrictedNatTrans
  coherence := by
    ext c x
    apply Subtype.ext
    exact comp.coherence_apply c x.val

def grow {small large : ExactFragmentwiseComparison comp}
    (p : small.programFragment.Entails large.programFragment)
    (q : small.logicFragment.Entails large.logicFragment)
    (s : small.spaceFragment.Entails large.spaceFragment) :
    Extension (restrict small) (restrict large) where
  toComparisonMap :=
    { program := inclusion p
      logic := inclusion q
      space := inclusion s
      programLogic := by ext; rfl
      logicSpace := by ext; rfl }
  program_injective := included p
  logic_injective := included q
  space_injective := included s

theorem adds_iff {small large : ExactFragmentwiseComparison comp}
    (p : small.programFragment.Entails large.programFragment)
    (q : small.logicFragment.Entails large.logicFragment)
    (s : small.spaceFragment.Entails large.spaceFragment) (c : Cᵒᵖ) :
    (grow p q s).AddsProgramAt c ↔
      ∃ x, large.programFragment.holds c x ∧ ¬ small.programFragment.holds c x := by
  constructor
  · rintro ⟨⟨x,hx⟩,no⟩
    exact ⟨x,hx,fun h => no ⟨⟨x,h⟩,rfl⟩⟩
  rintro ⟨x,hx,smallNo⟩
  refine ⟨⟨x,hx⟩,?_⟩
  rintro ⟨⟨y,hy⟩,same⟩
  have eq : y = x :=
    congrArg (fun z : {w : comp.program.obj c // large.programFragment.holds c w} => z.val) same
  exact smallNo (eq ▸ hy)

end General

theorem image_mono {F G : Face.{u,v,w} C} {S T : Constraint F}
    (f : F ⟶ G) (sub : S.Entails T) :
    (S.pushforward f).Entails (T.pushforward f) := by
  rintro c _ ⟨x,h,rfl⟩
  exact ⟨x,sub c _ h,rfl⟩

end Mettapedia.Computability.ObservableFiltration
