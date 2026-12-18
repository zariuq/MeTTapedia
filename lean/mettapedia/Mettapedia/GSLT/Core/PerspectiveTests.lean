module

public import Mettapedia.GSLT.Core.StagePerspectiveReconstruction
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Testing reconstruction by transformations

One-stage probes with arbitrary apex detect exactly when a perspective
cone is limiting. Nonseparating observations and incomplete observations
fail different halves of this test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Ultrainfinite.Observations

open CategoryTheory CategoryTheory.Limits

universe u v i

variable {C : Type u} [Category.{v} C]
  {I : Type i} [SmallCategory I] {G : I ⥤ C}

abbrev Single := Discrete Unit
def star : Single := Discrete.mk ()

def source (X : C) : Cocone ((Functor.const Single).obj X) :=
  ⟨X,𝟙 _⟩

def generates (X : C) : IsColimit (source X) where
  desc s := s.ι.app star
  fac s j := by
    obtain ⟨⟨⟩⟩ := j
    exact Category.id_comp _
  uniq s m h := (Category.id_comp m).symm.trans (h star)

def test (s : Cone G) : Observations ((Functor.const Single).obj s.pt) G where
  cell _ k := s.π.app k
  extend {_ _} _ _ := Category.id_comp _
  restrict _ {_ _} f := s.w f

theorem reconstructs_iff (view : PerspectiveCone G) :
    view.Reconstructs ↔ ∀ X : C, Function.Bijective (read (source X) view) := by
  constructor
  · rintro ⟨lim⟩ X
    exact (equivalence (source X) (generates X) view lim).bijective
  · intro detect
    choose lift correct using fun s : Cone G => (detect s.pt).2 (test s)
    refine ⟨⟨lift,?_,?_⟩⟩
    · intro s k
      have e := congrArg (fun o => o.cell star k) (correct s)
      exact (Category.id_comp _).symm.trans e
    · intro s m hm
      apply (detect s.pt).1
      rw [correct]
      ext j k
      exact (Category.id_comp _).trans (hm k)

namespace Examples

def reveal {X Y : Type} (f : X → Y) : PerspectiveCone ((Functor.const Single).obj Y) :=
  ⟨{ pt := X
     π := { app := fun _ => ↾f, naturality := fun _ _ _ =>
        (Category.id_comp _).trans (Category.comp_id _).symm } }⟩

def exactPair : PerspectiveCone ((Functor.const Single).obj (Bool × Bool)) :=
  reveal Prod.swap

theorem pair_recovers : exactPair.Reconstructs := by
  refine ⟨{ lift := fun s => s.π.app star ≫ ↾Prod.swap
            fac := ?_, uniq := ?_ }⟩
  · intro s j
    obtain ⟨⟨⟩⟩ := j
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · intro s m h
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg Prod.swap (ConcreteCategory.congr_hom (h star) x)

/-- Projection has many possible hidden completions. -/
theorem hidden :
    ¬ Function.Injective (read (source Bool) (reveal (Prod.fst : Bool × Bool → Bool))) := by
  intro inj
  let f : Bool ⟶ Bool × Bool := ↾(fun b => (b, false))
  let g : Bool ⟶ Bool × Bool := ↾(fun b => (b, true))
  have e : f = g := inj (a₁ := f) (a₂ := g) (by ext _ _ _; rfl)
  exact Bool.false_ne_true (congrArg Prod.snd (ConcreteCategory.congr_hom e false))

/-- The diagonal remembers its input perfectly, but the observation
that disagrees with itself has no lift. -/
theorem spurious :
    let V := reveal (fun b : Bool => (b,b))
    Function.Injective (read (source Bool) V) ∧ ¬ Function.Surjective (read (source Bool) V) := by
  intro V
  constructor
  · intro f g e
    apply ConcreteCategory.hom_ext
    intro x
    have h : (f x, f x) = (g x, g x) :=
      ConcreteCategory.congr_hom (congrArg (fun o => o.cell star star) e) (show Bool from x)
    exact (Prod.mk.inj h).1
  · intro h
    obtain ⟨f,e⟩ := h (test (reveal (fun _ : Bool => (false,true))).cone)
    have bad : (f false,f false) = (false,true) :=
      ConcreteCategory.congr_hom (congrArg (fun o => o.cell star star) e) false
    exact Bool.false_ne_true ((Prod.mk.inj bad).1.symm.trans (Prod.mk.inj bad).2)

end Examples
end Mettapedia.GSLT.Ultrainfinite.Observations
