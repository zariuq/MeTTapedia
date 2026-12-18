module

public import Mettapedia.GraphTheory.Representation.SourceAmalgamation

/-!
# Comparing records before making an identification

Given any compatible set of readings there is a largest admissible
identification. The universal instance for that identification maps
injectively to the reading, and realizes exactly the reached values.
An untrusted correspondence, unlike an identification, does not have
to hold in every interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GraphTheory.Representation.SourceAmalgamation

open CategoryTheory

universe u

variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  {K : ∀ i, A i ⥤ B} {X : ∀ i, A i ⥤ Type u} {Y : B ⥤ Type u}
  (r : ∀ i, X i ⟶ K i ⋙ Y)

def kernel : Links K X := fun _ p q => read r p = read r q

theorem admissible_iff (L : Links K X) : Compatible L r ↔ L ≤ kernel r :=
  ⟨fun h _ p q => h p q, fun h _ p q => h _ p q⟩

def realize : amalgam (kernel r) ⟶ Y :=
  extend _ r ((admissible_iff r _).mpr le_rfl)

theorem realize_injective (b : B) : Function.Injective ((realize r).app b) := by
  intro x y
  induction x using Quot.inductionOn with
  | h p =>
    induction y using Quot.inductionOn with
    | h q =>
      intro e
      exact Quot.sound (by
        have h : kernel r b p q := e
        simpa using Equation.share (L := kernel r) h (𝟙 b))

theorem reached {b : B} (y : Y.obj b) :
    (∃ x, (realize r).app b x = y) ↔ ∃ p : Ref K X b, read r p = y := by
  constructor
  · rintro ⟨x, e⟩
    induction x using Quot.inductionOn with
    | h p => exact ⟨p, e⟩
  · rintro ⟨p, e⟩
    exact ⟨position (kernel r) p, e⟩

theorem kernel_separated_iff :
    Separated (kernel r) ↔ ∀ i a, Function.Injective ((r i).app a) := by
  constructor
  · intro h i a x y e
    apply (faithful_iff _).mpr h i a
    apply realize_injective r
    change read r (origin K X i a x) = read r (origin K X i a y)
    exact congrArg (Y.map (𝟙 ((K i).obj a))) e
  · intro inj
    exact (separated_iff_model _).mpr ⟨Y, r, (admissible_iff r _).mpr le_rfl, inj⟩

section CommonSchema

variable (T : I → B ⥤ Type u)

/-- Keep each contributor's name inside the disjoint sum, even
when two sources have literally the same tables. -/
def apart : B ⥤ Type u where
  obj b := Σ i, (T i).obj b
  map f := ↾(fun p => ⟨p.1, (T p.1).map f p.2⟩)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    simp only [Functor.map_id]
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    simp only [Functor.map_comp]
    rfl

abbrev here (B : Type u) [Category.{u} B] (_ : I) := 𝟭 B

def tagged (i : I) : T i ⟶ here B i ⋙ apart T where
  app a := ↾(fun x => (⟨i,x⟩ : Σ j, (T j).obj a))
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

theorem separate_sources : Separated (⊥ : Links (here B) T) := by
  apply separated_of_le _ (show (⊥ : Links (here B) T) ≤ kernel (tagged T) from bot_le)
  apply (kernel_separated_iff _).mpr
  intro i a x y h
  change (⟨i,x⟩ : Σ j, (T j).obj a) = ⟨i,y⟩ at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

end CommonSchema

end Mettapedia.GraphTheory.Representation.SourceAmalgamation
