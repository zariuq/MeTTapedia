module

public import Mettapedia.TypeTheory.DisplayedPresheafComprehension
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Whiskering

/-!
# A Hofmann–Streicher universe of small displayed families

At X the codes are all type-valued functors on the elements of the
representable at X, equivalently presheaves on the slice over X.
A pointed code carries an element at the identity of X. A change of
world acts on that element along the corresponding slice arrow.

The code presheaf lives one host universe above the small site and
its small fibres. No resizing or identification of isomorphic codes
is used. See Steve Awodey, *On Hofmann–Streicher universes*, §§1 and 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.HofmannStreicherUniverse

open CategoryTheory Opposite
open DisplayedPresheafTransport DisplayedPresheafComprehension

universe u

variable {C : Type u} [Category.{u} C] {X Y Z : Cᵒᵖ}

abbrev Code (X : Cᵒᵖ) := DisplayedFamily.{u,u,u,u} (yoneda.obj X.unop)

def here (X : Cᵒᵖ) : (yoneda.obj X.unop).Elements :=
  (yoneda.obj X.unop).elementsMk X (𝟙 X.unop)

def change (f : X ⟶ Y) : (yoneda.obj Y.unop).Elements ⥤ (yoneda.obj X.unop).Elements :=
  (yoneda.map f.unop).mapElements

def path (f : X ⟶ Y) : here X ⟶ (change f).obj (here Y) :=
  Functor.Elements.homMk f (by
    change f.unop ≫ 𝟙 X.unop = 𝟙 Y.unop ≫ f.unop
    simp)

def restrict (f : X ⟶ Y) (A : Code X) : Code Y :=
  reindexDisplayed (yoneda.map f.unop) A

theorem restrict_id (A : Code X) : restrict (𝟙 X) A = A := by
  simp [restrict]

theorem restrict_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Code X) :
    restrict (f ≫ g) A = restrict g (restrict f A) := by
  simp [restrict]

def codes (C : Type u) [Category.{u} C] : Cᵒᵖ ⥤ Type (u+1) where
  obj := Code
  map f := TypeCat.ofHom (restrict f)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    exact fun A => restrict_id A
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun A => restrict_comp f g A

abbrev Pointed (X : Cᵒᵖ) := Σ A : Code X, A.obj (here X)

def move (f : X ⟶ Y) (p : Pointed X) : Pointed Y :=
  ⟨restrict f p.1,p.1.map (path f) p.2⟩

private theorem map_eq (A : Code X) {a b d : (yoneda.obj X.unop).Elements}
    (target : b = d) (f : a ⟶ b) (g : a ⟶ d) (same : HEq f.hom g.hom) (t : A.obj a) :
    HEq (A.map f t) (A.map g t) := by
  cases target
  have eq : f = g := Functor.Elements.hom_ext (eq_of_heq same)
  cases eq
  rfl

theorem move_id (p : Pointed X) : move (𝟙 X) p = p := by
  obtain ⟨A,t⟩ := p
  apply Sigma.ext (restrict_id A)
  have target : (change (𝟙 X)).obj (here X) = here X := by
    simp [change]
    rfl
  exact (map_eq A target (path _) (𝟙 _) (heq_of_eq rfl) t).trans
    (heq_of_eq (by simp))

theorem move_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : Pointed X) :
    move (f ≫ g) p = move g (move f p) := by
  obtain ⟨A,t⟩ := p
  apply Sigma.ext (restrict_comp f g A)
  have target : (change (f ≫ g)).obj (here Z) =
      (change f).obj ((change g).obj (here Z)) := by
    simp [change]
    rfl
  have same := map_eq A target (path (f ≫ g)) (path f ≫ (change f).map (path g))
    (heq_of_eq rfl) t
  exact same.trans (heq_of_eq (by rw [Functor.map_comp]; rfl))

def pointed (C : Type u) [Category.{u} C] : Cᵒᵖ ⥤ Type (u+1) where
  obj := Pointed
  map f := TypeCat.ofHom (move f)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    exact fun p => move_id p
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun p => move_comp f g p

def projection (C : Type u) [Category.{u} C] : pointed C ⟶ codes C where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl

variable {B E : Cᵒᵖ ⥤ Type u}

abbrev large (B : Cᵒᵖ ⥤ Type u) := B ⋙ uliftFunctor.{u+1,u}

def largeMap (p : E ⟶ B) : large E ⟶ large B :=
  Functor.whiskerRight p uliftFunctor.{u+1,u}

/-- Collect the entire family under each generalized element. -/
def atPoint (A : DisplayedFamily.{u,u,u,u} B) (x : B.obj X) : Code X :=
  reindexDisplayed ((yonedaEquiv (X := X.unop) (F := B)).symm x) A

theorem atPoint_natural (A : DisplayedFamily.{u,u,u,u} B) (f : X ⟶ Y) (x : B.obj X) :
    atPoint A (B.map f x) = restrict f (atPoint A x) := by
  unfold atPoint restrict
  rw [← reindexDisplayed_comp,yonedaEquiv_symm_naturality_left]
  rfl

def classify (A : DisplayedFamily.{u,u,u,u} B) : large B ⟶ codes C where
  app _ := TypeCat.ofHom fun x => atPoint A x.down
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    exact fun x => atPoint_natural A f x.down

def name (p : E ⟶ B) : large B ⟶ codes C := classify (observationFibreFamily p)

abbrev codeAt (p : E ⟶ B) (x : B.obj X) : Code X :=
  (name p).app X (ULift.up x)

def attach (p : E ⟶ B) (x : B.obj X) (e : E.obj X) (h : p.app X e = x) : Pointed X :=
  ⟨atPoint (observationFibreFamily p) x,⟨e,by
    change p.app X e = B.map (𝟙 X) x
    simpa using h⟩⟩

private theorem fibre_heq (p : E ⟶ B) {x y : B.obj X} {a b : E.obj X}
    (left : p.app X a = x) (right : p.app X b = y) (same : a = b) :
    HEq (⟨a,left⟩ : {t : E.obj X // p.app X t = x})
        (⟨b,right⟩ : {t : E.obj X // p.app X t = y}) := by
  subst x y b
  rfl

def classifyTerm (p : E ⟶ B) : large E ⟶ pointed C where
  app X := TypeCat.ofHom fun e => attach p (p.app X e.down) e.down rfl
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro e
    change attach p (p.app Y (E.map f e.down)) (E.map f e.down) rfl =
      move f (attach p (p.app X e.down) e.down rfl)
    apply Sigma.ext
    · exact (congrArg (atPoint (observationFibreFamily p))
        (p.naturality_apply f e.down)).trans (atPoint_natural _ f _)
    · exact fibre_heq p _ _ rfl

private theorem attach_injective (p : E ⟶ B) (x : B.obj X) {a b : E.obj X}
    (first : p.app X a = x) (second : p.app X b = x)
    (same : attach p x a first = attach p x b second) : a = b :=
  congrArg Subtype.val (eq_of_heq (Sigma.mk.inj same).2)

private theorem renameBase (p : E ⟶ B) (e : E.obj X) {x y : B.obj X}
    (first : p.app X e = x) (second : p.app X e = y) :
    attach p x e first = attach p y e second := by
  subst x y
  rfl

/-- The display of pointed codes classifies every map of small
presheaves. The large maps are just the host universe lifts. -/
theorem classified (p : E ⟶ B) :
    IsPullback (classifyTerm p) (largeMap p) (projection C) (name p) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply (Limits.Types.isPullback_iff ..).mpr
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨a⟩ ⟨b⟩ ⟨terms,base⟩
    have same : p.app X a = p.app X b := congrArg ULift.down base
    apply congrArg ULift.up
    refine attach_injective p (p.app X a) rfl same.symm ?_
    exact terms.trans (renameBase p b rfl same.symm)
  · rintro ⟨A,t⟩ ⟨b⟩ eq
    change A = atPoint (observationFibreFamily p) b at eq
    subst A
    obtain ⟨e,he⟩ := t
    change p.app X e = B.map (𝟙 X) b at he
    have same : p.app X e = b := by simpa using he
    exact ⟨ULift.up e,renameBase p e rfl same,congrArg ULift.up same⟩

/-- An element at a generalized point of the code is exactly an
element of the original fibre at the restricted base value. -/
def fibre (p : E ⟶ B) (x : B.obj X) (f : X ⟶ Y) :
    ((name p).app X (ULift.up x)).obj ((change f).obj (here Y)) ≃
      {t : E.obj Y // p.app Y t = B.map f x} := by
  change {t : E.obj Y // p.app Y t = B.map (𝟙 Y.unop ≫ f.unop).op x} ≃ _
  rw [Category.id_comp]
  exact Equiv.refl _

section BaseChange

variable {B' E' : Cᵒᵖ ⥤ Type u} {f : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {g : B ⟶ B'}
    (square : IsPullback f p q g)

def mapFibre (square : IsPullback f p q g) (x : B.Elements) :
    (observationFibreFamily p).obj x →
      (reindexDisplayed g (observationFibreFamily q)).obj x :=
  fun e => ⟨f.app _ e.val, by
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app square.w x.obj) e.val
    exact eq.trans (congrArg (g.app x.obj) e.property)⟩

theorem mapFibre_bijective (x : B.Elements) : Function.Bijective (mapFibre square x) := by
  constructor
  · intro a b same
    exact Subtype.ext (Limits.Types.ext_of_isPullback (square.app x.obj)
      (congrArg Subtype.val same) (a.property.trans b.property.symm))
  · intro e
    obtain ⟨a,first,second⟩ := Limits.Types.exists_of_isPullback (square.app x.obj)
      e.val x.val e.property
    exact ⟨⟨a,second⟩,Subtype.ext first⟩

/-- A pullback gives an isomorphism of the displayed families.
The forward map acts on the actual elements via the top arrow. -/
noncomputable def baseChange (square : IsPullback f p q g) :
    observationFibreFamily p ≅ reindexDisplayed g (observationFibreFamily q) :=
  NatIso.ofComponents (fun x => (Equiv.ofBijective _ (mapFibre_bijective square x)).toIso)
    (by
      intro x y h
      apply ConcreteCategory.hom_ext
      intro a
      change {e : E.obj x.obj // p.app x.obj e = x.val} at a
      apply Subtype.ext
      exact f.naturality_apply h.hom a.val)

/-- The two classified codes agree on the entire slice by a natural
isomorphism. Agreement at the identity point alone would be weaker. -/
noncomputable def classifiedIso (square : IsPullback f p q g) (x : B.obj X) :
    codeAt p x ≅ codeAt q (g.app X x) := by
  let α := (yonedaEquiv (X := X.unop) (F := B)).symm x
  have eq : atPoint (observationFibreFamily q) (g.app X x) =
      reindexDisplayed α (reindexDisplayed g (observationFibreFamily q)) := by
    unfold atPoint
    rw [← reindexDisplayed_comp]
    exact congrArg (fun h => reindexDisplayed h (observationFibreFamily q))
      (yonedaEquiv_symm_naturality_right X.unop g x).symm
  exact (Functor.isoWhiskerLeft α.mapElements (baseChange square)) ≪≫ eqToIso eq.symm

end BaseChange

theorem code_restrict (p : E ⟶ B) (x : B.obj X) (f : X ⟶ Y) :
    restrict f (codeAt p x) = codeAt p (B.map f x) :=
  (atPoint_natural (observationFibreFamily p) f x).symm

end Mettapedia.TypeTheory.HofmannStreicherUniverse
