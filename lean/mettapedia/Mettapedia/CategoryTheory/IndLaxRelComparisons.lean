module

public import Mettapedia.CategoryTheory.IndLaxRelActions

/-!
# Comparing presentations, and exactness from the behaviour of legs

**Presentations.** The evidence of a diagram depends on a chosen functorial
transport along its transitions.
* Two presentations of one diagram are always related by the identity
  ind-morphism, in both directions and totally (`act_id_total`).
* When the relations of the transitions are univalent, all presentations
  coincide (`step_eq_of_univalent`).
* The presentation-free alternative identifies elements related along any
  transition: the connected components of the elements over the diagram. It
  identifies every pair related by an identity (`components_identify`). When an
  identity relates two distinct occurrences, as it does for equal members of a
  bag, components forget which occurrence fired, while the identity
  presentation keeps them apart (`components_forget`). Occurrence identity is
  therefore relative to a presentation.
* When every admissible pair is cocartesian, relatedness by the identity is an
  equivalence relation, and its classes are exactly the components
  (`toComponents_eq_iff`, `classesEquiv`). The classes then do not depend on the
  presentation (`presentationEquiv`). Total univalent relations have only
  cocartesian pairs (`cocartesian_of_functional`).

**Exactness from the behaviour of legs.** Composition of the action is exact
when every leg of the first ind-morphism has, for every element, an admissible
image all of whose images are cocartesian (`act_comp_iff_of_cocartesian_legs`).
Nothing about composites is assumed.

**Finite sets of classes.** Finite sets of evidence classes are exactly the
finite stage sets modulo later agreement (`finiteClassesEquiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v u

variable {C : Type u} [Category.{v} C] {R : LaxRelFunctor.{v} C}
variable {X Y Z : IndDiagram C}

namespace Presentation

/-! ## Two presentations of one diagram -/

/-- The identity relates every class of one presentation to some class of another. -/
theorem act_id_total (P P' : Presentation R X) (p : P.Evidence) :
    ∃ q, Act P P' (𝟙 X.value) p q := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  exact ⟨P'.ι i x, i, i, 𝟙 _, x, x, IndDiagram.represents_id X i, rfl, rfl, R.rel_id _ x⟩

/-- When every transition relates each element to at most one element, all presentations of the
diagram have the same transport. -/
theorem step_eq_of_univalent (P P' : Presentation R X)
    (univalent : ∀ {i j : X.I} (u : i ⟶ j), R.Univalent (X.F.map u)) {i j : X.I} (u : i ⟶ j)
    (x : R.obj (X.F.obj i)) : P.step u x = P'.step u x :=
  univalent u x _ _ (P.rel_step u x) (P'.rel_step u x)

/-! ## Elements identified along transitions -/

/-- Two elements over the diagram are connected by a transition when the second is an admissible
image of the first along it. -/
def Linked (R : LaxRelFunctor.{v} C) (X : IndDiagram C) :
    (Σ i : X.I, R.obj (X.F.obj i)) → (Σ i : X.I, R.obj (X.F.obj i)) → Prop :=
  fun p q => ∃ u : p.1 ⟶ q.1, R.rel (X.F.map u) p.2 q.2

/-- The elements over the diagram up to admissible transport: no presentation is chosen. -/
abbrev Components (R : LaxRelFunctor.{v} C) (X : IndDiagram C) := Quot (Linked R X)

/-- Components identify every pair related by an identity. -/
theorem components_identify (X : IndDiagram C) (i : X.I) {x y : R.obj (X.F.obj i)}
    (h : R.rel (𝟙 (X.F.obj i)) x y) :
    (Quot.mk (Linked R X) ⟨i, x⟩ : Components R X) = Quot.mk _ ⟨i, y⟩ :=
  Quot.sound ⟨𝟙 i, by rw [X.F.map_id]; exact h⟩

/-- Each stage element names its component. -/
def componentCocone (P : Presentation R X) : Cocone P.functor where
  pt := Components R X
  ι :=
    { app := fun i => TypeCat.ofHom fun x => Quot.mk (Linked R X) ⟨i, x⟩
      naturality := by
        intro i j u
        have key : ∀ x : R.obj (X.F.obj i),
            (Quot.mk (Linked R X) ⟨j, P.step u x⟩ : Components R X) = Quot.mk _ ⟨i, x⟩ :=
          fun x => (Quot.sound ⟨u, P.rel_step u x⟩).symm
        apply ConcreteCategory.hom_ext
        intro x
        exact key x }

/-- The classes of a presentation map onto the components. -/
noncomputable def toComponents (P : Presentation R X) : P.Evidence → Components R X :=
  colimit.desc P.functor P.componentCocone

theorem toComponents_ι (P : Presentation R X) (i : X.I) (x : R.obj (X.F.obj i)) :
    P.toComponents (P.ι i x) = Quot.mk (Linked R X) ⟨i, x⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc P.componentCocone i) x

/-- **Components forget occurrences that a presentation keeps.** If an identity relates two
distinct elements that the presentation keeps apart, the components identify them. -/
theorem components_forget (P : Presentation R X) (i : X.I) {x y : R.obj (X.F.obj i)}
    (h : R.rel (𝟙 (X.F.obj i)) x y) (apart : P.ι i x ≠ P.ι i y) :
    P.ι i x ≠ P.ι i y ∧ P.toComponents (P.ι i x) = P.toComponents (P.ι i y) :=
  ⟨apart, by rw [toComponents_ι, toComponents_ι]; exact components_identify X i h⟩

/-! ## Classes when every admissible pair is cocartesian -/

section Classes

variable (hR : ∀ {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d), R.rel a x y →
  R.Cocartesian a x y)
include hR

theorem cocartesian_of_all (P : Presentation R X) : P.Cocartesian :=
  fun u x => hR _ x _ (P.rel_step u x)

theorem act_id_symm (P : Presentation R X) {p q : P.Evidence}
    (h : Act P P (𝟙 X.value) p q) : Act P P (𝟙 X.value) q p := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  obtain ⟨l, u, z, hz, rfl⟩ := (P.act_id_iff (cocartesian_of_all hR P) i x q).mp h
  refine (P.act_id_iff (cocartesian_of_all hR P) l z (P.ι i x)).mpr
    ⟨l, 𝟙 l, P.step u x, ?_, P.ι_step u x⟩
  rw [X.F.map_id]
  exact hR _ x z hz (𝟙 _) _ (by rw [Category.comp_id]; exact P.rel_step u x)

theorem act_id_trans (P : Presentation R X) {p q r : P.Evidence}
    (h : Act P P (𝟙 X.value) p q) (k : Act P P (𝟙 X.value) q r) : Act P P (𝟙 X.value) p r := by
  have c := P.act_comp P P (cocartesian_of_all hR P) h k
  rwa [Category.id_comp] at c

/-- Evidence related by the identity. -/
def sameClass (P : Presentation R X) : Setoid P.Evidence where
  r := Act P P (𝟙 X.value)
  iseqv := ⟨P.act_id_self, act_id_symm hR P, act_id_trans hR P⟩

/-- **Classes are components.** Two classes of a presentation are identified exactly when their
elements are connected by admissible transport. -/
theorem toComponents_eq_iff (P : Presentation R X) (p q : P.Evidence) :
    P.toComponents p = P.toComponents q ↔ Act P P (𝟙 X.value) p q := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  obtain ⟨j, y, rfl⟩ := P.exists_ι q
  rw [toComponents_ι, toComponents_ι]
  constructor
  · intro h
    have chain := Quot.eqvGen_exact h
    have link (a b : Σ i : X.I, R.obj (X.F.obj i)) (hab : Relation.EqvGen (Linked R X) a b) :
        Act P P (𝟙 X.value) (P.ι a.1 a.2) (P.ι b.1 b.2) := by
      induction hab with
      | rel a b hl =>
        obtain ⟨u, hu⟩ := hl
        exact (P.act_id_iff (cocartesian_of_all hR P) a.1 a.2 _).mpr ⟨b.1, u, b.2, hu, rfl⟩
      | refl a => exact P.act_id_self _
      | symm a b _ ih => exact act_id_symm hR P ih
      | trans a b c _ _ ih ih' => exact act_id_trans hR P ih ih'
    exact link ⟨i, x⟩ ⟨j, y⟩ chain
  · intro h
    obtain ⟨l, u, z, hz, e⟩ := (P.act_id_iff (cocartesian_of_all hR P) i x (P.ι j y)).mp h
    have here : (Quot.mk (Linked R X) ⟨l, z⟩ : Components R X) = Quot.mk _ ⟨j, y⟩ := by
      rw [← toComponents_ι, ← toComponents_ι, e]
    exact (Quot.sound ⟨u, hz⟩).trans here

/-- The classes of any presentation are the components: they do not depend on the
presentation. -/
noncomputable def classesEquiv (P : Presentation R X) :
    Quotient (sameClass hR P) ≃ Components R X :=
  Equiv.ofBijective
    (Quotient.lift P.toComponents fun p q h => (toComponents_eq_iff hR P p q).mpr h)
    ⟨fun a b h => by
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((toComponents_eq_iff hR P _ _).mp h),
     fun c => by
      induction c using Quot.inductionOn with
      | h a => exact ⟨Quotient.mk _ (P.ι a.1 a.2), toComponents_ι P a.1 a.2⟩⟩

/-- Two presentations of one diagram have the same classes. -/
noncomputable def presentationEquiv (P P' : Presentation R X) :
    Quotient (sameClass hR P) ≃ Quotient (sameClass hR P') :=
  (classesEquiv hR P).trans (classesEquiv hR P').symm

end Classes

/-- A total univalent relation relates only cocartesian pairs. -/
theorem cocartesian_of_functional (h : ∀ {c d : C} (a : c ⟶ d) (x : R.obj c), ∃! y, R.rel a x y)
    {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d) (hxy : R.rel a x y) :
    R.Cocartesian a x y := by
  intro e b z hz
  obtain ⟨z', hz'⟩ := (h b y).exists
  rw [(h (a ≫ b) x).unique hz (R.rel_comp a b hxy hz')]
  exact hz'

/-! ## Exactness from the behaviour of legs -/

variable (P : Presentation R X) (Q : Presentation R Y) (S : Presentation R Z)

/-- **Exact composition from the legs of the first ind-morphism.** If along every leg of `f`
every element has an admissible image that is cocartesian, the composite relates exactly the
pairs that pass through an intermediate class. -/
theorem act_comp_iff_of_cocartesian_legs (hP : P.Cocartesian) (hQ : Q.Cocartesian)
    {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (legs : ∀ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a →
      ∀ x, ∃ y, R.rel a x y ∧ R.Cocartesian a x y)
    (p : P.Evidence) (r : S.Evidence) :
    Act P S (f ≫ g) p r ↔ ∃ q, Act P Q f p q ∧ Act Q S g q r :=
  act_comp_iff P Q S hP hQ
    (fun i j _ a b ha _ => R.exact_of_cocartesian a b (legs i j a ha)) p r

/-! ## Finite sets of classes -/

/-- Finite sets of elements, with direct images. -/
def finiteSets : Type v ⥤ Type v where
  obj α := {s : Set α // s.Finite}
  map f := TypeCat.ofHom fun s => ⟨(fun x => f x) '' s.1, s.2.image _⟩
  map_id α := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (Set.image_id' s.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (Set.image_image (fun x => g x) (fun x => f x) s.1).symm

/-- Direct images of finite stage sets in the evidence. -/
noncomputable def finiteCocone (P : Presentation R X) : Cocone (P.functor ⋙ finiteSets) where
  pt := {s : Set P.Evidence // s.Finite}
  ι :=
    { app := fun i => TypeCat.ofHom fun s => ⟨P.ι i '' s.1, s.2.image _⟩
      naturality := by
        intro i j u
        have key : ∀ t : Set (R.obj (X.F.obj i)),
            P.ι j '' ((fun x => P.step u x) '' t) = P.ι i '' t := by
          intro t
          rw [Set.image_image]
          exact Set.image_congr fun x _ => P.ι_step u x
        apply ConcreteCategory.hom_ext
        intro s
        exact Subtype.ext (key s.1) }

/-- Direct images of finite stage sets of elements. -/
noncomputable def finiteImages (P : Presentation R X) :
    colimit (P.functor ⋙ finiteSets) → {s : Set P.Evidence // s.Finite} :=
  colimit.desc (P.functor ⋙ finiteSets) P.finiteCocone

theorem finiteImages_ι (P : Presentation R X) (i : X.I)
    (s : {t : Set (R.obj (X.F.obj i)) // t.Finite}) :
    (P.finiteImages (colimit.ι (P.functor ⋙ finiteSets) i s)).1 = P.ι i '' s.1 :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (colimit.ι_desc P.finiteCocone i) s)

theorem finiteImages_bijective (P : Presentation R X) : Function.Bijective P.finiteImages := by
  constructor
  · intro c c' h
    obtain ⟨i, s, rfl⟩ := Types.jointly_surjective' c
    obtain ⟨i', s', rfl⟩ := Types.jointly_surjective' c'
    let u := IsFiltered.leftToMax i i'
    let u' := IsFiltered.rightToMax i i'
    let t : {t : Set (R.obj (X.F.obj (IsFiltered.max i i'))) // t.Finite} :=
      (P.functor ⋙ finiteSets).map u s
    let t' : {t : Set (R.obj (X.F.obj (IsFiltered.max i i'))) // t.Finite} :=
      (P.functor ⋙ finiteSets).map u' s'
    have hs : colimit.ι (P.functor ⋙ finiteSets) i s =
        colimit.ι (P.functor ⋙ finiteSets) (IsFiltered.max i i') t :=
      (ConcreteCategory.congr_hom (colimit.w (P.functor ⋙ finiteSets) u) s).symm
    have hs' : colimit.ι (P.functor ⋙ finiteSets) i' s' =
        colimit.ι (P.functor ⋙ finiteSets) (IsFiltered.max i i') t' :=
      (ConcreteCategory.congr_hom (colimit.w (P.functor ⋙ finiteSets) u') s').symm
    rw [hs, hs'] at h ⊢
    have same : P.ι _ '' t.1 = P.ι _ '' t'.1 :=
      (P.finiteImages_ι _ t).symm.trans ((congrArg Subtype.val h).trans (P.finiteImages_ι _ t'))
    obtain ⟨m, w, hw⟩ := P.finite_sets_eventually_eq t.1 t'.1 t.2 t'.2 same
    apply (Types.FilteredColimit.colimit_eq_iff (P.functor ⋙ finiteSets)).mpr
    exact ⟨m, w, w, Subtype.ext hw⟩
  · intro s
    obtain ⟨i, t, ht, he⟩ := P.finite_classes s.1 s.2
    exact ⟨colimit.ι (P.functor ⋙ finiteSets) i ⟨t, ht⟩,
      Subtype.ext ((P.finiteImages_ι i ⟨t, ht⟩).trans he)⟩

/-- **Finite sets of classes are finite stage sets up to later agreement.** -/
noncomputable def finiteClassesEquiv (P : Presentation R X) :
    colimit (P.functor ⋙ finiteSets) ≃ {s : Set P.Evidence // s.Finite} :=
  Equiv.ofBijective _ P.finiteImages_bijective

end Presentation

end Mettapedia.CategoryTheory.LaxRelFunctor
