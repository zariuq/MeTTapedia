module

public import Mettapedia.CategoryTheory.LaxRelFunctors
public import Mettapedia.CategoryTheory.IndExtension
public import Mettapedia.CategoryTheory.FilteredDetection
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# Ind-morphisms acting on elements of a lax functor into relations

Let a lax functor into relations give, for each object, the evidence at that
stage and, for each arrow, the admissible images of that evidence. A filtered
diagram is presented when its transitions carry evidence by a chosen
functorial transport admitted by the relations. Its evidence is the filtered
colimit of this transport.

An ind-morphism relates two classes of evidence when some stage
representative of the source class has an admissible image along some leg
representing the ind-morphism. The two diagrams may have different indexing
categories.

* Two legs at one stage that agree at a common later stage have the same
  eventual images. Hence the eventual images of a stage element do not depend
  on the chosen representative. No hypothesis is needed.
* When the transported elements of the source presentation are cocartesian,
  the eventual images depend only on the class of the element, and every stage
  element and every leg compute the whole action (`act_iff`). This hypothesis
  is sufficient; `presentation_dependence` shows the conclusion fails without it.
* The identity relates every class to itself.
* Composition is lax when the middle presentation is cocartesian (`act_comp`;
  `lax_needs_cocartesian_middle` shows this hypothesis cannot be dropped). With
  cocartesian source and middle presentations it is exact whenever every pair
  of composable legs is exact (`act_comp_exact`); `act_comp_exact_iff` unfolds
  exactness through `act_iff`.
* For a cocartesian source presentation, cofinal reindexing of either
  presentation changes nothing up to the canonical bijection of evidence.
* For a cocartesian source presentation, finitely many related pairs are
  witnessed by a single leg at a single stage of each diagram.
* For the graph of a functor into types the action is the graph of the
  descended map.
* The set of images of a class is the directed union of the images of the
  stage sets. It is a set of elements of the colimit, not a filtered colimit of
  stage sets. Finite sets of classes are images of finite stage sets, and two
  finite stage sets with the same classes agree at a later stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v u

variable {C : Type u} [Category.{v} C] {R : LaxRelFunctor.{v} C}

/-- A functorial transport of evidence along the transitions of a diagram, admitted by the
relations. -/
structure Presentation (R : LaxRelFunctor.{v} C) (X : IndDiagram C) where
  step : ∀ {i j : X.I}, (i ⟶ j) → R.obj (X.F.obj i) → R.obj (X.F.obj j)
  step_id : ∀ (i : X.I) (x : R.obj (X.F.obj i)), step (𝟙 i) x = x
  step_comp : ∀ {i j k : X.I} (u : i ⟶ j) (w : j ⟶ k) (x : R.obj (X.F.obj i)),
    step (u ≫ w) x = step w (step u x)
  rel_step : ∀ {i j : X.I} (u : i ⟶ j) (x : R.obj (X.F.obj i)), R.rel (X.F.map u) x (step u x)

variable {X Y Z : IndDiagram C}

theorem represents_transition {f : X.value ⟶ Y.value} {i : X.I} {j l : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (u : j ⟶ l) :
    Represents f i l (a ≫ Y.F.map u) := by
  unfold Represents at *
  rw [Functor.map_comp, Category.assoc, IndDiagram.ι_naturality, ha]

theorem represents_before {f : X.value ⟶ Y.value} {i i' : X.I} {l : Y.I}
    {b : X.F.obj i' ⟶ Y.F.obj l} (hb : Represents f i' l b) (u : i ⟶ i') :
    Represents f i l (X.F.map u ≫ b) := by
  unfold Represents at *
  rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, IndDiagram.ι_naturality]

namespace Presentation

/-- The evidence functor on the indexing category. -/
def functor (P : Presentation R X) : X.I ⥤ Type v where
  obj i := R.obj (X.F.obj i)
  map u := TypeCat.ofHom (P.step u)
  map_id i := by
    ext x
    exact P.step_id i x
  map_comp u w := by
    ext x
    exact P.step_comp u w x

/-- The evidence of the presented diagram. -/
abbrev Evidence (P : Presentation R X) := colimit P.functor

/-- The class of an element given at a stage. -/
noncomputable def ι (P : Presentation R X) (i : X.I) (x : R.obj (X.F.obj i)) : P.Evidence :=
  colimit.ι P.functor i x

variable (P : Presentation R X) (Q : Presentation R Y) (S : Presentation R Z)

theorem ι_step {i j : X.I} (u : i ⟶ j) (x : R.obj (X.F.obj i)) : P.ι j (P.step u x) = P.ι i x :=
  ConcreteCategory.congr_hom (colimit.w P.functor u) x

theorem ι_eq_iff {i j : X.I} (x : R.obj (X.F.obj i)) (y : R.obj (X.F.obj j)) :
    P.ι i x = P.ι j y ↔ ∃ (k : X.I) (u : i ⟶ k) (w : j ⟶ k), P.step u x = P.step w y :=
  Types.FilteredColimit.colimit_eq_iff P.functor

theorem exists_ι (p : P.Evidence) : ∃ (i : X.I) (x : R.obj (X.F.obj i)), P.ι i x = p :=
  Types.jointly_surjective' p

/-- Every transported element is cocartesian. -/
def Cocartesian : Prop :=
  ∀ {i j : X.I} (u : i ⟶ j) (x : R.obj (X.F.obj i)), R.Cocartesian (X.F.map u) x (P.step u x)

/-! ## The action of an ind-morphism -/

/-- Some stage representative of the source class has an admissible image, along some leg
representing the ind-morphism, that represents the target class. -/
def Act (f : X.value ⟶ Y.value) (p : P.Evidence) (q : Q.Evidence) : Prop :=
  ∃ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j) (x : R.obj (X.F.obj i))
    (z : R.obj (Y.F.obj j)), Represents f i j a ∧ P.ι i x = p ∧ Q.ι j z = q ∧ R.rel a x z

/-- The eventual images of one stage element along one leg. -/
def Along {i : X.I} {j : Y.I} (a : X.F.obj i ⟶ Y.F.obj j) (x : R.obj (X.F.obj i))
    (q : Q.Evidence) : Prop :=
  ∃ (l : Y.I) (u : j ⟶ l) (z : R.obj (Y.F.obj l)), R.rel (a ≫ Y.F.map u) x z ∧ Q.ι l z = q

variable {P Q S}

theorem along_of_rel {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j} {x : R.obj (X.F.obj i)}
    {z : R.obj (Y.F.obj j)} (h : R.rel a x z) : Q.Along a x (Q.ι j z) :=
  ⟨j, 𝟙 j, z, by simpa using h, rfl⟩

/-- Two legs that agree at a common later stage have the same eventual images. -/
theorem along_congr {i : X.I} {j k : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    {b : X.F.obj i ⟶ Y.F.obj k} (same : Y.EventuallyEqual a b) (x : R.obj (X.F.obj i))
    (q : Q.Evidence) : Q.Along a x q → Q.Along b x q := by
  obtain ⟨n, s, t, hst⟩ := same
  rintro ⟨l, w, z, hz, rfl⟩
  let m := IsFiltered.max l n
  let e := IsFiltered.leftToMax l n
  let e' := IsFiltered.rightToMax l n
  let h := IsFiltered.coeqHom (w ≫ e) (s ≫ e')
  have hco : (w ≫ e) ≫ h = (s ≫ e') ≫ h := IsFiltered.coeq_condition (w ≫ e) (s ≫ e')
  refine ⟨IsFiltered.coeq (w ≫ e) (s ≫ e'), t ≫ e' ≫ h, Q.step (e ≫ h) z, ?_, Q.ι_step _ _⟩
  have r := R.rel_comp _ _ hz (Q.rel_step (e ≫ h) z)
  have eq : (a ≫ Y.F.map w) ≫ Y.F.map (e ≫ h) = b ≫ Y.F.map (t ≫ e' ≫ h) := by
    calc (a ≫ Y.F.map w) ≫ Y.F.map (e ≫ h) = a ≫ Y.F.map ((w ≫ e) ≫ h) := by simp
      _ = a ≫ Y.F.map ((s ≫ e') ≫ h) := by rw [hco]
      _ = (a ≫ Y.F.map s) ≫ Y.F.map (e' ≫ h) := by simp
      _ = (b ≫ Y.F.map t) ≫ Y.F.map (e' ≫ h) := by rw [hst]
      _ = b ≫ Y.F.map (t ≫ e' ≫ h) := by simp
  rwa [eq] at r

/-- **Independence of the representative.** At a fixed stage element, any two legs representing
the same ind-morphism have the same eventual images. No condition on the relations is needed. -/
theorem along_iff_of_represents {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k} (ha : Represents f i j a)
    (hb : Represents f i k b) (x : R.obj (X.F.obj i)) (q : Q.Evidence) :
    Q.Along a x q ↔ Q.Along b x q :=
  ⟨along_congr ((hb.iff a).mp ha) x q, along_congr ((ha.iff b).mp hb) x q⟩

theorem along_transition_iff {i : X.I} {j l : Y.I} (a : X.F.obj i ⟶ Y.F.obj j) (u : j ⟶ l)
    (x : R.obj (X.F.obj i)) (q : Q.Evidence) :
    Q.Along (a ≫ Y.F.map u) x q ↔ Q.Along a x q := by
  constructor
  · rintro ⟨m, w, z, hz, rfl⟩
    exact ⟨m, u ≫ w, z, by simpa using hz, rfl⟩
  · exact along_congr ⟨l, u, 𝟙 l, by simp⟩ x q

variable (P Q S)

/-- **The action of a class.** When transported elements are cocartesian, every stage
element and every representing leg compute the whole action on its class. -/
theorem act_iff (hP : P.Cocartesian) {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (x : R.obj (X.F.obj i))
    (q : Q.Evidence) : Act P Q f (P.ι i x) q ↔ Q.Along a x q := by
  constructor
  · rintro ⟨i', j', b, x', z', hb, hx, rfl, hr⟩
    obtain ⟨k, w', w, hstep⟩ := (P.ι_eq_iff x' x).mp hx
    obtain ⟨m, c, hc⟩ := IndDiagram.exists_rep f k
    obtain ⟨l, s, z, hz, hq⟩ := (along_iff_of_represents hb (represents_before hc w') x' _).mp
      (along_of_rel hr)
    rw [Category.assoc] at hz
    have moved : R.rel (c ≫ Y.F.map s) (P.step w x) z := by
      rw [← hstep]
      exact hP w' x' _ _ hz
    have back : R.rel (X.F.map w ≫ (c ≫ Y.F.map s)) x z := R.rel_comp _ _ (P.rel_step w x) moved
    refine (along_iff_of_represents (represents_before hc w) ha x _).mp ⟨l, s, z, ?_, hq⟩
    simpa using back
  · rintro ⟨l, u, z, hr, rfl⟩
    exact ⟨i, l, a ≫ Y.F.map u, x, z, represents_transition ha u, rfl, rfl, hr⟩

/-- The action computed from any two stage elements of one class agrees. -/
theorem along_iff_of_ι_eq (hP : P.Cocartesian) {f : X.value ⟶ Y.value} {i i' : X.I} {j j' : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i' ⟶ Y.F.obj j'} (ha : Represents f i j a)
    (hb : Represents f i' j' b) {x : R.obj (X.F.obj i)} {x' : R.obj (X.F.obj i')}
    (same : P.ι i x = P.ι i' x') (q : Q.Evidence) : Q.Along a x q ↔ Q.Along b x' q := by
  rw [← act_iff P Q hP ha, ← act_iff P Q hP hb, same]

/-! ## Identity and composition -/

theorem act_id_self (p : P.Evidence) : Act P P (𝟙 X.value) p p := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  exact ⟨i, i, 𝟙 _, x, x, IndDiagram.represents_id X i, rfl, rfl, R.rel_id _ x⟩

theorem act_id_iff (hP : P.Cocartesian) (i : X.I) (x : R.obj (X.F.obj i)) (p : P.Evidence) :
    Act P P (𝟙 X.value) (P.ι i x) p ↔
      ∃ (l : X.I) (u : i ⟶ l) (z : R.obj (X.F.obj l)), R.rel (X.F.map u) x z ∧ P.ι l z = p := by
  rw [act_iff P P hP (IndDiagram.represents_id X i)]
  simp only [Along, Category.id_comp]

/-- The identity acts as the identity exactly when admissible images along transitions are
eventually equal to the given element. -/
theorem act_id_eq_iff (hP : P.Cocartesian) :
    (∀ p q, Act P P (𝟙 X.value) p q ↔ p = q) ↔
      ∀ (i j : X.I) (u : i ⟶ j) (x : R.obj (X.F.obj i)) (z : R.obj (X.F.obj j)),
        R.rel (X.F.map u) x z → P.ι j z = P.ι i x := by
  constructor
  · intro h i j u x z r
    exact ((h _ _).mp ((act_id_iff P hP i x _).mpr ⟨j, u, z, r, rfl⟩)).symm
  · intro h p q
    obtain ⟨i, x, rfl⟩ := P.exists_ι p
    constructor
    · intro a
      obtain ⟨l, u, z, r, rfl⟩ := (act_id_iff P hP i x q).mp a
      exact (h i l u x z r).symm
    · rintro rfl
      exact act_id_self P _

/-- **Lax composition.** Related pairs compose when the middle presentation is cocartesian. -/
theorem act_comp (hQ : Q.Cocartesian) {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {p : P.Evidence} {q : Q.Evidence} {r : S.Evidence} (hf : Act P Q f p q) (hg : Act Q S g q r) :
    Act P S (f ≫ g) p r := by
  obtain ⟨i, j, a, x, z, ha, rfl, rfl, hxz⟩ := hf
  obtain ⟨k, b, hb⟩ := IndDiagram.exists_rep g j
  obtain ⟨l, u, w, hw, rfl⟩ := (act_iff Q S hQ hb z r).mp hg
  exact ⟨i, l, a ≫ (b ≫ Z.F.map u), x, w, ha.comp (represents_transition hb u), rfl, rfl,
    R.rel_comp _ _ hxz hw⟩

/-- **Exact composition.** If every pair of composable legs is exact, every pair related by the
composite passes through an intermediate class. -/
theorem act_comp_exact (hP : P.Cocartesian) {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (exact : ∀ (i : X.I) (j : Y.I) (k : Z.I) (a : X.F.obj i ⟶ Y.F.obj j)
      (b : Y.F.obj j ⟶ Z.F.obj k), Represents f i j a → Represents g j k b → R.Exact a b)
    {p : P.Evidence} {r : S.Evidence} (h : Act P S (f ≫ g) p r) :
    ∃ q, Act P Q f p q ∧ Act Q S g q r := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
  obtain ⟨k, b, hb⟩ := IndDiagram.exists_rep g j
  obtain ⟨l, u, w, hw, rfl⟩ := (act_iff P S hP (ha.comp hb) x r).mp h
  rw [Category.assoc] at hw
  obtain ⟨y, hy, hyw⟩ := exact i j l a (b ≫ Z.F.map u) ha (represents_transition hb u) x w hw
  exact ⟨Q.ι j y, ⟨i, j, a, x, y, ha, rfl, rfl, hy⟩,
    ⟨j, l, b ≫ Z.F.map u, y, w, represents_transition hb u, rfl, rfl, hyw⟩⟩

/-- **Unfolding exactness through legs.** With cocartesian presentations of the source and the
middle, the composite relates only pairs that pass through an intermediate class exactly when
every image along a composite of legs is reached, at some later stages, through an image along
the first leg. The right side is the left side with `Act` unfolded by `act_iff`; conditions on
the behaviour of the legs that imply it are in `IndLaxRelComparisons`. -/
theorem act_comp_exact_iff (hP : P.Cocartesian) (hQ : Q.Cocartesian) {f : X.value ⟶ Y.value}
    {g : Y.value ⟶ Z.value} :
    (∀ p r, Act P S (f ≫ g) p r → ∃ q, Act P Q f p q ∧ Act Q S g q r) ↔
      ∀ (i : X.I) (j : Y.I) (k : Z.I) (a : X.F.obj i ⟶ Y.F.obj j) (b : Y.F.obj j ⟶ Z.F.obj k)
        (x : R.obj (X.F.obj i)) (z : R.obj (Z.F.obj k)), Represents f i j a → Represents g j k b →
        R.rel (a ≫ b) x z →
        ∃ (l : Y.I) (u : j ⟶ l) (y : R.obj (Y.F.obj l)) (m : Z.I) (c : Y.F.obj l ⟶ Z.F.obj m)
          (z' : R.obj (Z.F.obj m)), Represents g l m c ∧ R.rel (a ≫ Y.F.map u) x y ∧
            R.rel c y z' ∧ S.ι m z' = S.ι k z := by
  constructor
  · intro h i j k a b x z ha hb r
    obtain ⟨q, hq, hr⟩ := h _ _ ⟨i, k, a ≫ b, x, z, ha.comp hb, rfl, rfl, r⟩
    obtain ⟨l, u, y, hy, rfl⟩ := (act_iff P Q hP ha x q).mp hq
    obtain ⟨m, c, hc⟩ := IndDiagram.exists_rep g l
    obtain ⟨n, w, z', hz', he⟩ := (act_iff Q S hQ hc y _).mp hr
    exact ⟨l, u, y, n, c ≫ Z.F.map w, z', represents_transition hc w, hy, hz', he⟩
  · intro h p r hpr
    obtain ⟨i, x, rfl⟩ := P.exists_ι p
    obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
    obtain ⟨k, b, hb⟩ := IndDiagram.exists_rep g j
    obtain ⟨n, w, z, hz, rfl⟩ := (act_iff P S hP (ha.comp hb) x r).mp hpr
    rw [Category.assoc] at hz
    obtain ⟨l, u, y, m, c, z', hc, hy, hz', he⟩ :=
      h i j n a (b ≫ Z.F.map w) x z ha (represents_transition hb w) hz
    exact ⟨Q.ι l y, ⟨i, l, a ≫ Y.F.map u, x, y, represents_transition ha u, rfl, rfl, hy⟩,
      ⟨l, m, c, y, z', hc, rfl, he, hz'⟩⟩

theorem act_comp_iff (hP : P.Cocartesian) (hQ : Q.Cocartesian) {f : X.value ⟶ Y.value}
    {g : Y.value ⟶ Z.value}
    (exact : ∀ (i : X.I) (j : Y.I) (k : Z.I) (a : X.F.obj i ⟶ Y.F.obj j)
      (b : Y.F.obj j ⟶ Z.F.obj k), Represents f i j a → Represents g j k b → R.Exact a b)
    (p : P.Evidence) (r : S.Evidence) :
    Act P S (f ≫ g) p r ↔ ∃ q, Act P Q f p q ∧ Act Q S g q r :=
  ⟨act_comp_exact P Q S hP exact, fun ⟨_, l, r⟩ => act_comp P Q S hQ l r⟩

/-! ## When the relation is a function -/

/-- For a cocartesian source presentation, the action is the graph of a function exactly when,
along each representing leg, every stage element has eventual images and all of them are equal
in the colimit. -/
theorem act_functional_iff (hP : P.Cocartesian) (f : X.value ⟶ Y.value) :
    (∀ p, ∃! q, Act P Q f p q) ↔
      ∀ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a →
        ∀ x : R.obj (X.F.obj i),
          (∃ q, Q.Along a x q) ∧ ∀ q q', Q.Along a x q → Q.Along a x q' → q = q' := by
  constructor
  · intro h i j a ha x
    obtain ⟨q, hq, uniq⟩ := h (P.ι i x)
    refine ⟨⟨q, (act_iff P Q hP ha x q).mp hq⟩, fun q₁ q₂ h₁ h₂ => ?_⟩
    exact (uniq q₁ ((act_iff P Q hP ha x q₁).mpr h₁)).trans
      (uniq q₂ ((act_iff P Q hP ha x q₂).mpr h₂)).symm
  · intro h p
    obtain ⟨i, x, rfl⟩ := P.exists_ι p
    obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
    obtain ⟨⟨q, hq⟩, uniq⟩ := h i j a ha x
    exact ⟨q, (act_iff P Q hP ha x q).mpr hq,
      fun q' h' => uniq q' q ((act_iff P Q hP ha x q').mp h') hq⟩

/-- Total actions with a univalent composite compose exactly, with no condition on the legs. -/
theorem act_comp_iff_of_functional (hQ : Q.Cocartesian) {f : X.value ⟶ Y.value}
    {g : Y.value ⟶ Z.value} (hf : ∀ p, ∃ q, Act P Q f p q) (hg : ∀ q, ∃ r, Act Q S g q r)
    (hfg : ∀ p r r', Act P S (f ≫ g) p r → Act P S (f ≫ g) p r' → r = r')
    (p : P.Evidence) (r : S.Evidence) :
    Act P S (f ≫ g) p r ↔ ∃ q, Act P Q f p q ∧ Act Q S g q r := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := hf p
    obtain ⟨r', hr'⟩ := hg q
    obtain rfl := hfg p r r' h (act_comp P Q S hQ hq hr')
    exact ⟨q, hq, hr'⟩
  · rintro ⟨q, hq, hr⟩
    exact act_comp P Q S hQ hq hr

/-! ## Finite simultaneous support -/

/-- **Finite simultaneous support.** For a cocartesian source presentation, finitely many
related pairs are witnessed by one leg at one stage of each diagram. -/
theorem finite_support (hP : P.Cocartesian) (f : X.value ⟶ Y.value) :
    ∀ pairs : List (P.Evidence × Q.Evidence), (∀ pq ∈ pairs, Act P Q f pq.1 pq.2) →
      ∃ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j), Represents f i j a ∧
        ∀ pq ∈ pairs, ∃ (x : R.obj (X.F.obj i)) (z : R.obj (Y.F.obj j)),
          P.ι i x = pq.1 ∧ Q.ι j z = pq.2 ∧ R.rel a x z
  | [], _ => by
      obtain ⟨i⟩ := IsFiltered.nonempty (C := X.I)
      obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
      exact ⟨i, j, a, ha, by simp⟩
  | pq :: rest, h => by
      obtain ⟨i, j, a, ha, old⟩ :=
        finite_support hP f rest (fun pq' m => h pq' (List.mem_cons_of_mem _ m))
      obtain ⟨i₁, j₁, b, x₁, z₁, hb, hx₁, hz₁, hr₁⟩ := h pq List.mem_cons_self
      let u := IsFiltered.leftToMax i i₁
      let u₁ := IsFiltered.rightToMax i i₁
      obtain ⟨m, c, hc⟩ := IndDiagram.exists_rep f (IsFiltered.max i i₁)
      obtain ⟨n, t, t', htt⟩ := (ha.iff _).mp (represents_before hc u)
      obtain ⟨n₁, s, s', hss⟩ := (hb.iff _).mp (represents_before hc u₁)
      let e := IsFiltered.leftToMax n n₁
      let e₁ := IsFiltered.rightToMax n n₁
      let h₀ := IsFiltered.coeqHom (t ≫ e) (s ≫ e₁)
      have hco : (t ≫ e) ≫ h₀ = (s ≫ e₁) ≫ h₀ := IsFiltered.coeq_condition (t ≫ e) (s ≫ e₁)
      refine ⟨IsFiltered.max i i₁, IsFiltered.coeq (t ≫ e) (s ≫ e₁), c ≫ Y.F.map (t ≫ e ≫ h₀),
        represents_transition hc _, ?_⟩
      intro pq' m'
      rcases List.mem_cons.mp m' with rfl | m'
      · refine ⟨P.step u₁ x₁, Q.step (s' ≫ e₁ ≫ h₀) z₁, by rw [P.ι_step, hx₁],
          by rw [Q.ι_step, hz₁], ?_⟩
        have r := R.rel_comp _ _ hr₁ (Q.rel_step (s' ≫ e₁ ≫ h₀) z₁)
        have eq : b ≫ Y.F.map (s' ≫ e₁ ≫ h₀) = X.F.map u₁ ≫ (c ≫ Y.F.map (t ≫ e ≫ h₀)) := by
          calc b ≫ Y.F.map (s' ≫ e₁ ≫ h₀) = (b ≫ Y.F.map s') ≫ Y.F.map (e₁ ≫ h₀) := by simp
            _ = ((X.F.map u₁ ≫ c) ≫ Y.F.map s) ≫ Y.F.map (e₁ ≫ h₀) := by rw [hss]
            _ = X.F.map u₁ ≫ (c ≫ Y.F.map ((s ≫ e₁) ≫ h₀)) := by simp
            _ = X.F.map u₁ ≫ (c ≫ Y.F.map ((t ≫ e) ≫ h₀)) := by rw [hco]
            _ = X.F.map u₁ ≫ (c ≫ Y.F.map (t ≫ e ≫ h₀)) := by simp
        rw [eq] at r
        exact hP u₁ x₁ _ _ r
      · obtain ⟨x, z, hx, hz, hr⟩ := old pq' m'
        refine ⟨P.step u x, Q.step (t' ≫ e ≫ h₀) z, by rw [P.ι_step, hx],
          by rw [Q.ι_step, hz], ?_⟩
        have r := R.rel_comp _ _ hr (Q.rel_step (t' ≫ e ≫ h₀) z)
        have eq : a ≫ Y.F.map (t' ≫ e ≫ h₀) = X.F.map u ≫ (c ≫ Y.F.map (t ≫ e ≫ h₀)) := by
          calc a ≫ Y.F.map (t' ≫ e ≫ h₀) = (a ≫ Y.F.map t') ≫ Y.F.map (e ≫ h₀) := by simp
            _ = ((X.F.map u ≫ c) ≫ Y.F.map t) ≫ Y.F.map (e ≫ h₀) := by rw [htt]
            _ = X.F.map u ≫ (c ≫ Y.F.map (t ≫ e ≫ h₀)) := by simp
        rw [eq] at r
        exact hP u x _ _ r

/-! ## Sets of images -/

/-- For a cocartesian source presentation, the images of a class form the directed union of the
images of the stage sets. Only the inclusions of the stages into the colimit are used. -/
theorem act_set_eq_iUnion (hP : P.Cocartesian) {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (x : R.obj (X.F.obj i)) :
    {q | Act P Q f (P.ι i x) q} =
      ⋃ (l : Y.I) (u : j ⟶ l), Q.ι l '' {z | R.rel (a ≫ Y.F.map u) x z} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  rw [act_iff P Q hP ha]
  constructor
  · rintro ⟨l, u, z, hz, rfl⟩
    exact ⟨l, u, z, hz, rfl⟩
  · rintro ⟨l, u, z, hz, rfl⟩
    exact ⟨l, u, z, hz, rfl⟩

/-- The stage sets grow along the transitions of the target. -/
theorem stage_images_mono {i : X.I} {j l l' : Y.I} (a : X.F.obj i ⟶ Y.F.obj j)
    (x : R.obj (X.F.obj i)) (u : j ⟶ l) (w : l ⟶ l') :
    Q.ι l '' {z | R.rel (a ≫ Y.F.map u) x z} ⊆
      Q.ι l' '' {z | R.rel (a ≫ Y.F.map (u ≫ w)) x z} := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Q.step w z, ?_, Q.ι_step w z⟩
  have r := R.rel_comp _ _ hz (Q.rel_step w z)
  simpa using r

/-- **Finite sets of classes are supported at a stage.** -/
theorem finite_classes (s : Set P.Evidence) (hs : s.Finite) :
    ∃ (i : X.I) (t : Set (R.obj (X.F.obj i))), t.Finite ∧ P.ι i '' t = s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      obtain ⟨i⟩ := IsFiltered.nonempty (C := X.I)
      exact ⟨i, ∅, Set.finite_empty, Set.image_empty _⟩
  | @insert a s _ _ ih =>
      obtain ⟨i, t, ht, rfl⟩ := ih
      obtain ⟨j, y, rfl⟩ := P.exists_ι a
      let u := IsFiltered.leftToMax i j
      let w := IsFiltered.rightToMax i j
      refine ⟨IsFiltered.max i j, insert (P.step w y) (P.step u '' t),
        (ht.image _).insert _, ?_⟩
      rw [Set.image_insert_eq, Set.image_image, P.ι_step]
      congr 1
      exact Set.image_congr fun x _ => P.ι_step u x

/-- **Finite stage sets with the same classes agree at a later stage.** -/
theorem finite_sets_eventually_eq {i : X.I} (t t' : Set (R.obj (X.F.obj i))) (ht : t.Finite)
    (ht' : t'.Finite) (h : P.ι i '' t = P.ι i '' t') :
    ∃ (k : X.I) (u : i ⟶ k), P.step u '' t = P.step u '' t' := by
  classical
  have : Finite t := ht.to_subtype
  have : Finite t' := ht'.to_subtype
  let Pairs := {e : (t ⊕ t') × (t ⊕ t') //
    P.ι i (Sum.elim Subtype.val Subtype.val e.1) = P.ι i (Sum.elim Subtype.val Subtype.val e.2)}
  have : Finite Pairs := Subtype.finite
  obtain ⟨k, p, ok⟩ := IndDiagram.detects_at (E := Pairs) (fun _ => P.functor) i
    (fun e => Sum.elim Subtype.val Subtype.val e.val.1)
    (fun e => Sum.elim Subtype.val Subtype.val e.val.2)
  have meet (e : Pairs) : P.step p (Sum.elim Subtype.val Subtype.val e.val.1) =
      P.step p (Sum.elim Subtype.val Subtype.val e.val.2) := by
    have := (ok e k (𝟙 k)).mp e.property
    rw [Category.comp_id] at this
    exact this
  refine ⟨k, p, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := (Set.ext_iff.mp h (P.ι i x)).mp ⟨x, hx, rfl⟩
    exact ⟨x', hx', (meet ⟨(.inl ⟨x, hx⟩, .inr ⟨x', hx'⟩), e.symm⟩).symm⟩
  · rintro _ ⟨x', hx', rfl⟩
    obtain ⟨x, hx, e⟩ := (Set.ext_iff.mp h (P.ι i x')).mpr ⟨x', hx', rfl⟩
    exact ⟨x, hx, meet ⟨(.inl ⟨x, hx⟩, .inr ⟨x', hx'⟩), e⟩⟩

/-! ## Cofinal reindexing -/

section Cofinal

variable {J K : Type v} [SmallCategory J] [IsFiltered J] [SmallCategory K] [IsFiltered K]

/-- The transport restricted along a functor of indexing categories. -/
def reindex (p : J ⥤ X.I) : Presentation R (X.reindex p) where
  step u := P.step (p.map u)
  step_id j x := by
    rw [p.map_id]
    exact P.step_id _ x
  step_comp u w x := by
    rw [p.map_comp]
    exact P.step_comp _ _ x
  rel_step u x := P.rel_step (p.map u) x

theorem reindex_cocartesian (hP : P.Cocartesian) (p : J ⥤ X.I) : (P.reindex p).Cocartesian :=
  fun u x => hP (p.map u) x

/-- Cofinal reindexing does not change the evidence. -/
noncomputable def reindexEquiv (p : J ⥤ X.I) [p.Final] : (P.reindex p).Evidence ≃ P.Evidence :=
  (Functor.Final.colimitIso p P.functor).toEquiv

theorem reindexEquiv_ι (p : J ⥤ X.I) [p.Final] (j : J) (x : R.obj (X.F.obj (p.obj j))) :
    P.reindexEquiv p ((P.reindex p).ι j x) = P.ι (p.obj j) x :=
  ConcreteCategory.congr_hom (Functor.Final.ι_colimitIso_hom p P.functor j) x

/-- **Reindexing the source.** For a cocartesian source presentation, the canonical comparison of
presentations acts through the canonical bijection of evidence. -/
theorem act_reindex_source (hP : P.Cocartesian) (p : J ⥤ X.I) [p.Final] (f : X.value ⟶ Y.value)
    (e : (P.reindex p).Evidence) (q : Q.Evidence) :
    Act (P.reindex p) Q ((X.reindexIso p).hom ≫ f) e q ↔ Act P Q f (P.reindexEquiv p e) q := by
  obtain ⟨j, x, rfl⟩ := (P.reindex p).exists_ι e
  rw [reindexEquiv_ι]
  obtain ⟨l, a, ha⟩ := IndDiagram.exists_rep f (p.obj j)
  have hb : Represents ((X.reindexIso p).hom ≫ f) j l (𝟙 _ ≫ a) :=
    (X.reindex_rep p j).comp ha
  rw [act_iff (P.reindex p) Q (P.reindex_cocartesian hP p) hb, act_iff P Q hP ha,
    Category.id_comp]
  exact Iff.rfl

theorem represents_reindexIso_inv (q : K ⥤ Y.I) [q.Final] {l : Y.I} {k : K} (u : l ⟶ q.obj k) :
    Represents (Y.reindexIso q).inv l k (Y.F.map u) := by
  unfold Represents
  rw [← cancel_mono (Y.reindexIso q).hom]
  have h := Y.reindex_rep q k
  unfold Represents at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  simp

theorem along_reindex_target (q : K ⥤ Y.I) [q.Final] {i : X.I} {k : K}
    (b : X.F.obj i ⟶ Y.F.obj (q.obj k)) (x : R.obj (X.F.obj i)) (e : (Q.reindex q).Evidence) :
    (Q.reindex q).Along (X := X) b x e ↔ Q.Along b x (Q.reindexEquiv q e) := by
  constructor
  · rintro ⟨k', v, z, hz, rfl⟩
    exact ⟨q.obj k', q.map v, z, hz, (Q.reindexEquiv_ι q k' z).symm⟩
  · rintro ⟨l, u, z, hz, he⟩
    let t : l ⟶ q.obj (Functor.Final.lift q l) := Functor.Final.homToLift q l
    let e₀ := IsFiltered.leftToMax k (Functor.Final.lift q l)
    let e₂ := IsFiltered.rightToMax k (Functor.Final.lift q l)
    obtain ⟨k', τ, hτ⟩ := Functor.Final.exists_coeq q (u ≫ t ≫ q.map e₂) (q.map e₀)
    refine ⟨k', e₀ ≫ τ, Q.step (t ≫ q.map (e₂ ≫ τ)) z, ?_, ?_⟩
    · have r := R.rel_comp _ _ hz (Q.rel_step (t ≫ q.map (e₂ ≫ τ)) z)
      have eq : (b ≫ Y.F.map u) ≫ Y.F.map (t ≫ q.map (e₂ ≫ τ)) =
          b ≫ (Y.reindex q).F.map (e₀ ≫ τ) := by
        calc (b ≫ Y.F.map u) ≫ Y.F.map (t ≫ q.map (e₂ ≫ τ)) =
            b ≫ Y.F.map ((u ≫ t ≫ q.map e₂) ≫ q.map τ) := by simp
          _ = b ≫ Y.F.map (q.map e₀ ≫ q.map τ) := by rw [hτ]
          _ = b ≫ (Y.reindex q).F.map (e₀ ≫ τ) := by simp
      rwa [eq] at r
    · apply (Q.reindexEquiv q).injective
      rw [Q.reindexEquiv_ι, Q.ι_step, he]

/-- **Reindexing the target.** For a cocartesian source presentation, reindexing the target
presentation acts through the canonical bijection of evidence. -/
theorem act_reindex_target (hP : P.Cocartesian) (q : K ⥤ Y.I) [q.Final] (f : X.value ⟶ Y.value)
    (p : P.Evidence) (e : (Q.reindex q).Evidence) :
    Act P (Q.reindex q) (f ≫ (Y.reindexIso q).inv) p e ↔ Act P Q f p (Q.reindexEquiv q e) := by
  obtain ⟨i, x, rfl⟩ := P.exists_ι p
  obtain ⟨l, a, ha⟩ := IndDiagram.exists_rep f i
  have hb : Represents (f ≫ (Y.reindexIso q).inv) i (Functor.Final.lift q l)
      (a ≫ Y.F.map (Functor.Final.homToLift q l)) :=
    ha.comp (represents_reindexIso_inv q _)
  rw [act_iff P (Q.reindex q) hP hb, act_iff P Q hP ha, along_reindex_target,
    along_transition_iff]

end Cofinal

end Presentation

/-! ## Graphs of functors: the deterministic action -/

section Graph

variable (E : C ⥤ Type v)

/-- The transport of a functor along the transitions of a diagram. -/
def graphPresentation (X : IndDiagram C) : Presentation (graph E) X where
  step u x := E.map (X.F.map u) x
  step_id i x := by
    change E.map (X.F.map (𝟙 i)) x = x
    rw [X.F.map_id, E.map_id]
    rfl
  step_comp u w x := by
    change E.map (X.F.map (u ≫ w)) x = E.map (X.F.map w) (E.map (X.F.map u) x)
    rw [X.F.map_comp, E.map_comp]
    rfl
  rel_step _ _ := rfl

theorem graphPresentation_cocartesian (X : IndDiagram C) :
    (graphPresentation E X).Cocartesian := by
  intro i j u x e b z h
  change E.map (X.F.map u ≫ b) x = z at h
  change E.map b (E.map (X.F.map u) x) = z
  rw [Functor.map_comp] at h
  exact h

theorem graphPresentation_functor (X : IndDiagram C) :
    (graphPresentation E X).functor = X.F ⋙ E := rfl

/-- **The deterministic action is a specialization.** For the graph of a functor into types,
an ind-morphism relates exactly the pairs of its descended map. -/
theorem act_graph_iff {X Y : IndDiagram C} (f : X.value ⟶ Y.value)
    (p : (graphPresentation E X).Evidence) (q : (graphPresentation E Y).Evidence) :
    Presentation.Act (graphPresentation E X) (graphPresentation E Y) f p q ↔
      IndDiagram.descend E (IndDiagram.canonical E X) (IndDiagram.canonical E Y) f p = q := by
  obtain ⟨i, x, rfl⟩ := (graphPresentation E X).exists_ι p
  obtain ⟨j, a, ha⟩ := IndDiagram.exists_rep f i
  have carried : IndDiagram.descend E (IndDiagram.canonical E X) (IndDiagram.canonical E Y) f
      ((graphPresentation E X).ι i x) = (graphPresentation E Y).ι j (E.map a x) :=
    ConcreteCategory.congr_hom
      (IndDiagram.ι_descend E (IndDiagram.canonical E X) (IndDiagram.canonical E Y) ha) x
  rw [carried, Presentation.act_iff _ _ (graphPresentation_cocartesian E X) ha]
  constructor
  · rintro ⟨l, u, z, hz, rfl⟩
    change E.map (a ≫ Y.F.map u) x = z at hz
    subst hz
    rw [Functor.map_comp]
    exact ((graphPresentation E Y).ι_step u (E.map a x)).symm
  · rintro rfl
    exact Presentation.along_of_rel (rfl : E.map a x = E.map a x)

end Graph

end Mettapedia.CategoryTheory.LaxRelFunctor
