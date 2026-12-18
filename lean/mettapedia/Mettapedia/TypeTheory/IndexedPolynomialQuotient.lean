module

public import Mettapedia.TypeTheory.IndexedPolynomialCoalgebra

/-!
# Initial algebras of quotients of indexed functors

A pointwise surjective natural transformation presents the target operations
as quotients of the source operations. If the source has an initial algebra,
identify two trees at the same index when every target algebra gives them
the same fold. The quotient carries the initial target algebra.

Representatives are used only to define the action. Its value is independent
of both choices of representative. The projection preserves constructors
and reflects equality exactly up to the stated observational equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial.FamilyQuotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

variable {Base : Type u} {I : Base → Type u}
  {P Q : Family Base I ⥤ Family Base I}
  {W : Endofunctor.Algebra P} (initial : IsInitial W) (π : P ⟶ Q)

/-- A fold into a target algebra, with each source constructor interpreted
by its image under the natural transformation. -/
def fold (B : Endofunctor.Algebra Q) : W.a ⟶ B.a :=
  (initial.to ((Endofunctor.Algebra.functorOfNatTrans π).obj B)).f

theorem fold_commutes (B : Endofunctor.Algebra Q) :
    π.app W.a ≫ Q.map (fold initial π B) ≫ B.str = W.str ≫ fold initial π B := by
  rw [← Category.assoc, ← π.naturality, Category.assoc]
  exact (initial.to ((Endofunctor.Algebra.functorOfNatTrans π).obj B)).h

def agree (b : Base) (i : I b) : Setoid (W.a b i) where
  r x y := ∀ B : Endofunctor.Algebra Q, fold initial π B b i x = fold initial π B b i y
  iseqv :=
    ⟨fun _ _ => rfl,fun xy B => (xy B).symm,fun xy yz B => (xy B).trans (yz B)⟩

abbrev Carrier : Family Base I := fun b i => Quotient (agree initial π b i)

def project : W.a ⟶ Carrier initial π :=
  fun b i => ↾(Quotient.mk (agree initial π b i))

theorem project_eq_iff {b : Base} {i : I b} {x y : W.a b i} :
    project initial π b i x = project initial π b i y ↔
      ∀ B : Endofunctor.Algebra Q, fold initial π B b i x = fold initial π B b i y :=
  ⟨Quotient.exact,@Quotient.sound _ (agree initial π b i) x y⟩

def evaluate (B : Endofunctor.Algebra Q) : Carrier initial π ⟶ B.a :=
  fun b i => ↾(Quotient.lift (fun t => fold initial π B b i t) (fun _ _ h => h B))

/-- The public image of one layer of source constructors. -/
def layer : P.obj W.a ⟶ Q.obj (Carrier initial π) :=
  π.app W.a ≫ Q.map (project initial π)

theorem layer_fold (B : Endofunctor.Algebra Q) :
    layer initial π ≫ Q.map (evaluate initial π B) ≫ B.str = W.str ≫ fold initial π B := by
  rw [layer,Category.assoc,← Q.map_comp_assoc]
  exact fold_commutes initial π B

theorem same_layer (b : Base) (i : I b) {x y : P.obj W.a b i}
    (same : layer initial π b i x = layer initial π b i y) :
    project initial π b i (W.str b i x) = project initial π b i (W.str b i y) := by
  apply (project_eq_iff ..).mpr
  intro B
  have act (z : P.obj W.a b i) :
      B.str b i (Q.map (evaluate initial π B) b i (layer initial π b i z)) =
        fold initial π B b i (W.str b i z) :=
    congrArg (fun m => m b i z) (layer_fold initial π B)
  rw [← act x, ← act y, same]

/-- Every layer is covered. No natural choice of representatives is needed. -/
def Covers : Prop :=
  ∀ (X : Family Base I) b i, Function.Surjective (π.app X b i)

variable (covers : Covers π)

noncomputable section

def representative : Carrier initial π ⟶ W.a :=
  fun _ _ => ↾Quotient.out

theorem section_project : representative initial π ≫ project initial π = 𝟙 _ := by
  funext b i
  apply ConcreteCategory.hom_ext
  exact Quotient.out_eq

include covers in
theorem layer_surjective (b : Base) (i : I b) :
    Function.Surjective (layer initial π b i) := by
  intro z
  obtain ⟨x,hx⟩ := covers W.a b i (Q.map (representative initial π) b i z)
  refine ⟨x,?_⟩
  change Q.map (project initial π) b i (π.app W.a b i x) = z
  rw [hx]
  have id := (Q.map_comp (representative initial π) (project initial π)).symm.trans
    ((congrArg Q.map (section_project initial π)).trans (Q.map_id _))
  exact congrArg (fun m => m b i z) id

def algebra (covers : Covers π) : Endofunctor.Algebra Q where
  a := Carrier initial π
  str := fun b i => ↾(fun z =>
    project initial π b i (W.str b i ((layer_surjective initial π covers b i z).choose)))

include covers in
theorem project_commutes :
    layer initial π ≫ (algebra initial π covers).str = W.str ≫ project initial π := by
  funext b i
  apply ConcreteCategory.hom_ext
  intro z
  exact same_layer initial π b i (layer_surjective initial π covers b i (layer initial π b i z)).choose_spec

def projection (covers : Covers π) :
    W ⟶ (Endofunctor.Algebra.functorOfNatTrans π).obj (algebra initial π covers) where
  f := project initial π
  h := by
    change P.map (project initial π) ≫ π.app _ ≫ (algebra initial π covers).str = _
    erw [← Category.assoc,π.naturality]
    exact project_commutes initial π covers

def lift (covers : Covers π) (B : Endofunctor.Algebra Q) :
    algebra initial π covers ⟶ B where
  f := evaluate initial π B
  h := by
    funext b i
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x,rfl⟩ := layer_surjective initial π covers b i z
    change B.str b i (Q.map (evaluate initial π B) b i (layer initial π b i x)) =
      evaluate initial π B b i ((algebra initial π covers).str b i (layer initial π b i x))
    have step : (algebra initial π covers).str b i (layer initial π b i x) =
        project initial π b i (W.str b i x) :=
      congrArg (fun m => m b i x) (project_commutes initial π covers)
    rw [step]
    exact congrArg (fun m => m b i x) (layer_fold initial π B)

/-- Every interpretation of the quotient agrees after precomposition
with the projection. Every element has a representative. -/
def isInitial (covers : Covers π) : IsInitial (algebra initial π covers) :=
  IsInitial.ofUniqueHom (lift initial π covers) (by
    intro B f
    let restriction := Endofunctor.Algebra.functorOfNatTrans π
    have same := initial.hom_ext
      (projection initial π covers ≫ restriction.map f)
      (initial.to (restriction.obj B))
    apply Endofunctor.Algebra.ext
    funext b i
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (y : Carrier initial π b i)
    exact congrArg (fun m : W ⟶ restriction.obj B => m.f b i x) same)

include covers in
/-- No extra identifications at the root. The quotient identifies two
constructors precisely when their images agree after recursively
projecting the children. -/
theorem constructor_iff (b : Base) (i : I b) (x y : P.obj W.a b i) :
    project initial π b i (W.str b i x) = project initial π b i (W.str b i y) ↔
      layer initial π b i x = layer initial π b i y := by
  refine ⟨?_,same_layer initial π b i⟩
  let A := algebra initial π covers
  let h := isInitial initial π covers
  have inv (z : P.obj W.a b i) :
      Endofunctor.Algebra.Initial.strInv h b i (project initial π b i (W.str b i z)) =
        layer initial π b i z := by
    have step : A.str b i (layer initial π b i z) = project initial π b i (W.str b i z) :=
      congrArg (fun m => m b i z) (project_commutes initial π covers)
    rw [← step]
    exact congrArg (fun m => m b i (layer initial π b i z))
      (Endofunctor.Algebra.Initial.right_inv h)
  intro same
  rw [← inv x, ← inv y, same]

end

namespace Controls

/-- A constant functor with one constructor for each element of X. -/
abbrev constructors (X : Type) : Family Unit (fun _ => Unit) ⥤ Family Unit (fun _ => Unit) :=
  (Functor.const _).obj (fun _ _ => X)

def single : Endofunctor.Algebra (constructors Unit) :=
  ⟨fun _ _ => Unit, 𝟙 _⟩

def singleInitial : IsInitial single :=
  IsInitial.ofUniqueHom (fun B => ⟨B.str,rfl⟩)
    (fun _ f => Endofunctor.Algebra.ext f.h.symm)

/-- Only false has a source constructor. -/
def falseOnly : constructors Unit ⟶ constructors Bool where
  app _ := fun _ _ => ↾(fun _ => false)
  naturality _ _ _ := rfl

theorem uncovered : ¬ Covers falseOnly := by
  intro onto
  obtain ⟨x,h⟩ := onto single.a () () true
  contradiction

/-- Even allowing any algebra structure on the quotient cannot recover
the missing constructor. Thus coverage cannot be dropped in general. -/
theorem no_initial (act : (constructors Bool).obj (Carrier singleInitial falseOnly) ⟶
    Carrier singleInitial falseOnly) :
    ¬ Nonempty (IsInitial (⟨Carrier singleInitial falseOnly, act⟩ : Endofunctor.Algebra (constructors Bool))) := by
  rintro ⟨h⟩
  have same : act () () false = act () () true := by
    obtain ⟨x,hx⟩ := Quotient.exists_rep (act () () false)
    obtain ⟨y,hy⟩ := Quotient.exists_rep (act () () true)
    rw [← hx, ← hy, show x = y from Subsingleton.elim (α := Unit) _ _]
  have inv (b : Bool) : Endofunctor.Algebra.Initial.strInv h () () (act () () b) = b :=
    congrArg (fun m => m () () b) (Endofunctor.Algebra.Initial.right_inv h)
  have impossible := (inv false).symm.trans
    ((congrArg (fun z => Endofunctor.Algebra.Initial.strInv h () () z) same).trans (inv true))
  contradiction

end Controls

end Mettapedia.TypeTheory.IndexedPolynomial.FamilyQuotient
