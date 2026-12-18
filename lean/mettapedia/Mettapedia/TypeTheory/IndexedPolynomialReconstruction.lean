module

public import Mettapedia.TypeTheory.IndexedPolynomialGeneratedRepresentation

/-!
# One dependent reconstruction test for indexed induction

An origin witnesses that a represented value comes from a constructor
tree. Selecting some origin at each value is weaker than reconstructing
each constructor from the origins of its children. The latter single
dependent program, with its equations, suffices for arbitrary dependent
elimination. The motive must be able to contain the trees themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial.Algebra

universe uB uI uS uP uX uF

variable {Base : Type uB} {Index : Base → Type uI}
    {P : IndexedPolynomial.{uB,uI,uS,uP} Base Index}
    {X : ∀ b, Index b → Type uX} (A : Algebra P X)

def Origin (b : Base) (i : Index b) (x : X b i) :=
  {t : Fix P b i // Fix.fold P A.act b i t = x}

theorem origin_iff (b : Base) (i : Index b) (x : X b i) :
    Nonempty (A.Origin b i x) ↔ A.Generated b i x := by
  rw [generated_iff_fold]
  exact ⟨fun ⟨t⟩ => ⟨_,t.property⟩,fun ⟨t,h⟩ => ⟨⟨t,h⟩⟩⟩

/-- Assemble the indicated constructor with exactly the supplied
child origins, without choosing an inverse or assuming injectivity. -/
def reconstruction : Displayed A A.Origin where
  act b i shape children recovered := by
    refine ⟨.roll shape (fun p => (recovered p).val),?_⟩
    rw [Fix.fold_roll]
    exact congrArg (fun kids => A.act b i ⟨shape,kids⟩)
      (funext fun p => (recovered p).property)

def decodeOrigins (chosen : A.reconstruction.Section) : Hom A (initial P) where
  toFun b i x := (chosen.toFun b i x).val
  commutes := by
    rintro b i ⟨shape,children⟩
    rw [chosen.commutes]
    rfl

theorem recovers_tree (chosen : A.reconstruction.Section)
    (b : Base) (i : Index b) (t : Fix P b i) :
    (chosen.toFun b i (Fix.fold P A.act b i t)).val = t :=
  (hom_eq_fold _ (Hom.compose (decodeOrigins A chosen) (foldHom A)) b i t).trans
    (hom_eq_fold _ (Hom.identity (initial P)) b i t).symm

/-- No inverse is supplied or chosen. The dependent answer carries
one inverse equation. The constructor equations force the other. -/
noncomputable def ofReconstruction (chosen : A.reconstruction.Section) :
    Representation P A where
  toEquiv b i := {
    toFun := Fix.fold P A.act b i
    invFun := fun x => (chosen.toFun b i x).val
    left_inv := A.recovers_tree chosen b i
    right_inv := fun x => (chosen.toFun b i x).property }
  commutes := (foldHom A).commutes

theorem reconstruction_iff :
    Nonempty A.reconstruction.Section ↔ Nonempty (Representation P A) :=
  ⟨fun ⟨s⟩ => ⟨A.ofReconstruction s⟩, fun ⟨e⟩ => ⟨e.induction A.reconstruction⟩⟩

theorem reconstructs_iff_bijective :
    Nonempty A.reconstruction.Section ↔
      ∀ b i, Function.Bijective (Fix.fold P A.act b i) := by
  constructor
  · rintro ⟨s⟩ b i
    exact ((A.ofReconstruction s).toEquiv b i).bijective
  intro h
  exact A.reconstruction_iff.mpr ⟨{
    toEquiv := fun b i => Equiv.ofBijective _ (h b i)
    commutes := (foldHom A).commutes }⟩

/-- Only one motive in the universe of the trees is needed. The
resulting eliminator works in other universes as well. -/
noncomputable def inductionOfReconstruction (chosen : A.reconstruction.Section)
    {F : ∀ b i, X b i → Sort uF} (D : Displayed A F) : D.Section :=
  (A.ofReconstruction chosen).induction D

theorem all_methods_iff :
    (∀ (F : ∀ b i, X b i → Type (max uI uS uP)) (D : Displayed A F),
      Nonempty D.Section) ↔ Nonempty A.reconstruction.Section := by
  refine ⟨fun every => every _ A.reconstruction,?_⟩
  rintro ⟨s⟩ F D
  exact ⟨A.inductionOfReconstruction s D⟩

/-- Dropping the equations changes the exact requirement to
surjectivity. For the forward implication use the same origin family.
For the reverse, pick preimages and transport values of the initial
section. Different choices need not give the same answer. -/
theorem answers_iff_surjective :
    (∀ (F : ∀ b i, X b i → Type (max uI uS uP)), Displayed A F →
      Nonempty (∀ b i x, F b i x)) ↔
      ∀ b i, Function.Surjective (Fix.fold P A.act b i) := by
  constructor
  · intro every b i x
    obtain ⟨pick⟩ := every _ A.reconstruction
    exact ⟨_,(pick b i x).property⟩
  intro onto F D
  refine ⟨fun b i x => ?_⟩
  let chosen := Classical.choose (onto b i x)
  have eq : (foldHom A).toFun b i chosen = x := Classical.choose_spec (onto b i x)
  exact eq ▸ (D.pullback (foldHom A)).initialSection.toFun b i chosen

/-- Two different source trees at one index cannot be identified
by an interpretation passing the reconstruction test. -/
theorem lost_origin {b : Base} {i : Index b} {x y : Fix P b i} (distinct : x ≠ y)
    (same : Fix.fold P A.act b i x = Fix.fold P A.act b i y) :
    ¬ Nonempty A.reconstruction.Section :=
  fun ok => distinct ((A.reconstructs_iff_bijective.mp ok b i).1 same)

end Mettapedia.TypeTheory.IndexedPolynomial.Algebra
