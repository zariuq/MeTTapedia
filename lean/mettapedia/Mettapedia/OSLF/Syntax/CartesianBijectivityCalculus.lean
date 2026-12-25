module

public import Mettapedia.OSLF.Syntax.CartesianContextProducts
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Two-sided inverses in models of a cartesian theory

A product-preserving model of a category with finite products assigns to an
arrow `f : Γ ⨯ X ⟶ X` one function of the carrier of `X` for each index in the
carrier of `Γ`. These functions form a monoid under composition, the unary
polynomials of the model at `X`. If the carrier of `X` is finite, a one-sided
inverse in this monoid is two-sided: the monoid is Dedekind-finite.

The calculus `Derives K E` adds the corresponding rule to equational deduction
from `E`. From "`g`, then `f`, is the identity at every index" it concludes
"`f`, then `g`, is the identity at every index", for families of endomorphisms
of an object in the set `K`. For every `K` the calculus derives exactly the
equations of the models whose unary polynomials at the objects of `K` form
Dedekind-finite monoids (`derives_iff`). With `K` the single sorts of a
signature this is the rule for single values; a larger `K` adds the rule for
pairs, triples and so on.

The completeness proof builds one model for each source context `A`. Its
elements at `X` are classes of arrows into `X` from `A` together with finitely
many further variables, where a variable of sort `Y` is allowed only if `A`
already has an arrow to `Y`. Such variables add no new equations between arrows
out of `A`, and every carrier that has an element has infinitely many variables.
Two polynomials that are inverse on one side are therefore so at a fresh
variable, where the rule applies.

Carriers may be empty, and a context may have any number of sorts. First-order
terms over a signature give one such category; the metavariable contexts of a
signature with binding operators give another, where an object of `K` may be a
sort of expressions under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.CartesianContextModels

open CategoryTheory
open CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [HasFiniteProducts C]

/-! ## The calculus -/

/-- Composition of two families of endomorphisms of `X` over the same index:
first `g`, then `f`. -/
noncomputable def after {Γ X : C} (f g : Γ ⨯ X ⟶ X) : Γ ⨯ X ⟶ X :=
  prod.lift prod.fst g ≫ f

/-- Equational deduction between the arrows of a category with finite products,
with one further rule: a one-sided inverse of a family of endomorphisms of an
object in `K` is two-sided. -/
inductive Derives (K : Set C) (E : HomRel C) : ∀ ⦃X Y : C⦄, (X ⟶ Y) → (X ⟶ Y) → Prop where
  | ofAxiom ⦃X Y : C⦄ {f g : X ⟶ Y} : E f g → Derives K E f g
  | refl ⦃X Y : C⦄ (f : X ⟶ Y) : Derives K E f f
  | symm ⦃X Y : C⦄ {f g : X ⟶ Y} : Derives K E f g → Derives K E g f
  | trans ⦃X Y : C⦄ {f g h : X ⟶ Y} : Derives K E f g → Derives K E g h → Derives K E f h
  | comp ⦃X Y Z : C⦄ {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
      Derives K E f f' → Derives K E g g' → Derives K E (f ≫ g) (f' ≫ g')
  | lift ⦃Z X Y : C⦄ {f f' : Z ⟶ X} {g g' : Z ⟶ Y} :
      Derives K E f f' → Derives K E g g' → Derives K E (prod.lift f g) (prod.lift f' g')
  | rotate ⦃Γ X : C⦄ (member : X ∈ K) (f g : Γ ⨯ X ⟶ X) :
      Derives K E (after f g) prod.snd → Derives K E (after g f) prod.snd

theorem Derives.mono {K L : Set C} (h : K ⊆ L) {E : HomRel C} {X Y : C} {f g : X ⟶ Y}
    (derived : Derives K E f g) : Derives L E f g := by
  induction derived with
  | ofAxiom member => exact .ofAxiom member
  | refl f => exact .refl f
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | lift _ _ ih₁ ih₂ => exact .lift ih₁ ih₂
  | rotate member f g _ ih => exact .rotate (h member) f g ih

/-- Equal arrows are derivably equal. -/
theorem Derives.of_eq {K : Set C} {E : HomRel C} {X Y : C} {f g : X ⟶ Y} (h : f = g) :
    Derives K E f g :=
  h ▸ .refl f

/-- The rule for two endomorphisms without parameters. -/
theorem Derives.rotate_endo {K : Set C} {E : HomRel C} {X : C} (member : X ∈ K) {f g : X ⟶ X}
    (h : Derives K E (g ≫ f) (𝟙 X)) : Derives K E (f ≫ g) (𝟙 X) := by
  have there : Derives K E (after (Γ := ⊤_ C) (prod.snd ≫ f) (prod.snd ≫ g)) prod.snd := by
    refine .trans (.of_eq ?_) ((Derives.comp (.refl (prod.snd : (⊤_ C) ⨯ X ⟶ X)) h).trans
      (.of_eq (Category.comp_id _)))
    simp [after]
  have back := Derives.comp (.refl (prod.lift (terminal.from X) (𝟙 X)))
    (Derives.rotate member _ _ there)
  refine .trans (.of_eq ?_) (back.trans (.of_eq (prod.lift_snd _ _)))
  simp [after]

/-- The rule for an arbitrary product `P` of the parameters and the carrier. The
arrows `f'` and `g'` keep the parameters and act by `f` and `g`. -/
theorem Derives.rotate_product {K : Set C} {E : HomRel C} {Γ X P : C} (member : X ∈ K)
    {p : P ⟶ Γ} {q : P ⟶ X} (product : IsLimit (BinaryFan.mk p q)) {f g : P ⟶ X}
    {f' g' : P ⟶ P} (f_p : f' ≫ p = p) (f_q : f' ≫ q = f) (g_p : g' ≫ p = p) (g_q : g' ≫ q = g)
    (h : Derives K E (g' ≫ f) q) : Derives K E (f' ≫ g) q := by
  let back : Γ ⨯ X ⟶ P := product.lift (BinaryFan.mk prod.fst prod.snd)
  have back_p : back ≫ p = prod.fst := product.fac (BinaryFan.mk prod.fst prod.snd) ⟨.left⟩
  have back_q : back ≫ q = prod.snd := product.fac (BinaryFan.mk prod.fst prod.snd) ⟨.right⟩
  have inverse : prod.lift p q ≫ back = 𝟙 P := by
    refine BinaryFan.IsLimit.hom_ext product ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg _ back_p).trans
        ((prod.lift_fst _ _).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg _ back_q).trans
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm))
  have acts : ∀ {k : P ⟶ X} {k' : P ⟶ P}, k' ≫ p = p → k' ≫ q = k →
      prod.lift prod.fst (back ≫ k) ≫ back = back ≫ k' := by
    intro k k' k_p k_q
    refine BinaryFan.IsLimit.hom_ext product ?_ ?_
    · change (_ ≫ back) ≫ p = (back ≫ k') ≫ p
      rw [Category.assoc, back_p, prod.lift_fst, Category.assoc, k_p, back_p]
    · change (_ ≫ back) ≫ q = (back ≫ k') ≫ q
      rw [Category.assoc, back_q, prod.lift_snd, Category.assoc, k_q]
  have there : Derives K E (after (back ≫ f) (back ≫ g)) prod.snd := by
    refine .trans (.of_eq ?_) ((Derives.comp (.refl back) h).trans (.of_eq back_q))
    rw [after, ← Category.assoc, acts g_p g_q, Category.assoc]
  have turned := Derives.comp (.refl (prod.lift p q)) (Derives.rotate member _ _ there)
  refine .trans (.of_eq ?_) (turned.trans (.of_eq (prod.lift_snd _ _)))
  rw [after, ← Category.assoc (prod.lift prod.fst (back ≫ f)), acts f_p f_q, Category.assoc,
    ← Category.assoc (prod.lift p q), inverse, Category.id_comp]

/-! ## Unary polynomials of a model -/

/-- The function that `f` names at the index `γ`. -/
noncomputable def polynomial (M : Models C) {Γ X : C} (f : Γ ⨯ X ⟶ X) (γ : M.1.obj Γ) :
    Function.End (M.1.obj X) :=
  fun x => M.1.map f ((modelProductElements C M Γ X).symm (γ, x))

theorem map_prodLift (M : Models C) {Z X Y : C} (f : Z ⟶ X) (g : Z ⟶ Y) (z : M.1.obj Z) :
    M.1.map (prod.lift f g) z =
      (modelProductElements C M X Y).symm (M.1.map f z, M.1.map g z) := by
  rw [Equiv.eq_symm_apply]
  apply Prod.ext
  · rw [modelProductElements_fst, ← Functor.map_comp_apply, prod.lift_fst]
  · rw [modelProductElements_snd, ← Functor.map_comp_apply, prod.lift_snd]

theorem map_fst_pair (M : Models C) {X Y : C} (x : M.1.obj X) (y : M.1.obj Y) :
    M.1.map prod.fst ((modelProductElements C M X Y).symm (x, y)) = x := by
  rw [← modelProductElements_fst, Equiv.apply_symm_apply]

theorem map_snd_pair (M : Models C) {X Y : C} (x : M.1.obj X) (y : M.1.obj Y) :
    M.1.map prod.snd ((modelProductElements C M X Y).symm (x, y)) = y := by
  rw [← modelProductElements_snd, Equiv.apply_symm_apply]

theorem polynomial_snd (M : Models C) {Γ X : C} (γ : M.1.obj Γ) :
    polynomial M (prod.snd : Γ ⨯ X ⟶ X) γ = 1 :=
  funext fun x => map_snd_pair M γ x

theorem polynomial_after (M : Models C) {Γ X : C} (f g : Γ ⨯ X ⟶ X) (γ : M.1.obj Γ) :
    polynomial M (after f g) γ = polynomial M f γ * polynomial M g γ := by
  funext x
  change M.1.map (prod.lift prod.fst g ≫ f) _ = M.1.map f _
  rw [Functor.map_comp_apply, map_prodLift, map_fst_pair]
  rfl

/-- Indices may be renamed. -/
theorem polynomial_reindex (M : Models C) {Δ Γ X : C} (k : Δ ⟶ Γ) (f : Γ ⨯ X ⟶ X)
    (δ : M.1.obj Δ) :
    polynomial M (prod.lift (prod.fst ≫ k) prod.snd ≫ f) δ =
      polynomial M f (M.1.map k δ) := by
  funext x
  change M.1.map (prod.lift (prod.fst ≫ k) prod.snd ≫ f) _ = M.1.map f _
  rw [Functor.map_comp_apply, map_prodLift, Functor.map_comp_apply, map_fst_pair,
    map_snd_pair]

/-- The unary polynomials of a model at `X`, as a monoid under composition. -/
def unaryPolynomials (M : Models C) (X : C) : Submonoid (Function.End (M.1.obj X)) where
  carrier := {p | ∃ (Γ : C) (f : Γ ⨯ X ⟶ X) (γ : M.1.obj Γ), polynomial M f γ = p}
  one_mem' := by
    by_cases inhabited : Nonempty (M.1.obj X)
    · exact ⟨X, prod.snd, inhabited.some, polynomial_snd M _⟩
    · refine ⟨⊤_ C, prod.snd, ?_, polynomial_snd M _⟩
      have : PreservesFiniteProducts M.1 := M.property
      exact (isLimitOfHasTerminalOfPreservesLimit M.1).from PUnit PUnit.unit
  mul_mem' := by
    rintro _ _ ⟨Γ, f, γ, rfl⟩ ⟨Δ, g, δ, rfl⟩
    refine ⟨Γ ⨯ Δ, after (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ f)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ g),
      (modelProductElements C M Γ Δ).symm (γ, δ), ?_⟩
    rw [polynomial_after, polynomial_reindex, polynomial_reindex, map_fst_pair, map_snd_pair]

/-- At the objects of `K`, one-sided inverses among the unary polynomials of the
model are two-sided. -/
def TwoSided (K : Set C) (M : Models C) : Prop :=
  ∀ X ∈ K, IsDedekindFiniteMonoid (unaryPolynomials M X)

theorem TwoSided.polynomial_mul_eq_one {K : Set C} {M : Models C} (h : TwoSided K M)
    {Γ Δ X : C} (member : X ∈ K)
    {f : Γ ⨯ X ⟶ X} {g : Δ ⨯ X ⟶ X} {γ : M.1.obj Γ} {δ : M.1.obj Δ}
    (there : polynomial M f γ * polynomial M g δ = 1) :
    polynomial M g δ * polynomial M f γ = 1 := by
  have := h X member
  have same : (⟨_, Γ, f, γ, rfl⟩ : unaryPolynomials M X) * ⟨_, Δ, g, δ, rfl⟩ = 1 :=
    Subtype.ext there
  exact congrArg Subtype.val (mul_eq_one_symm same)

/-- On a finite carrier a one-sided inverse is two-sided. -/
theorem twoSided_of_finite {K : Set C} (M : Models C) (finite : ∀ X ∈ K, Finite (M.1.obj X)) :
    TwoSided K M := fun X member =>
  have := finite X member
  { mul_eq_one_symm := fun {f g} there => Subtype.ext <| funext fun x => by
      have left : Function.LeftInverse f.1 g.1 := congrFun (congrArg Subtype.val there)
      obtain ⟨y, rfl⟩ := left.injective.bijective_of_finite.surjective x
      exact congrArg g.1 (left y) }

/-- A one-sided inverse of an equivariant function is two-sided when there are
finitely many orbits: the function permutes the orbits and maps each onto its
image. -/
theorem leftInverse_symm_of_finite_orbits {G X : Type*} [Group G] [MulAction G X]
    [Finite (MulAction.orbitRel.Quotient G X)] {p q : X → X}
    (equivariant : ∀ (a : G) x, q (a • x) = a • q x) (h : Function.LeftInverse p q) :
    Function.LeftInverse q p := by
  let onOrbits : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X :=
    Quotient.map' q (by
      rintro x y ⟨a, rfl⟩
      exact ⟨a, (equivariant a y).symm⟩)
  have injective : Function.Injective onOrbits := by
    intro x y
    induction x using Quotient.inductionOn' with
    | _ x =>
    induction y using Quotient.inductionOn' with
    | _ y =>
    intro same
    obtain ⟨a, moved⟩ : (MulAction.orbitRel G X) (q x) (q y) := Quotient.exact' same
    exact Quotient.sound' ⟨a, h.injective (by rw [equivariant]; exact moved)⟩
  intro y
  obtain ⟨x, reached⟩ := Finite.surjective_of_injective injective (Quotient.mk'' y)
  induction x using Quotient.inductionOn' with
  | _ x =>
  obtain ⟨a, moved⟩ : (MulAction.orbitRel G X) (q x) y := Quotient.exact' reached
  have : y = q (a⁻¹ • x) := by rw [equivariant, ← moved]; simp
  rw [this, h]

/-- A carrier may be infinite if it is finite up to symmetries that commute with
the polynomials in question, as the expressions over infinitely many names are
up to renaming. -/
theorem twoSided_of_finite_orbits {K : Set C} (M : Models C)
    (symmetric : ∀ X ∈ K, ∀ g ∈ unaryPolynomials M X,
      ∃ (G : Type) (_ : Group G) (_ : MulAction G (M.1.obj X)),
        Finite (MulAction.orbitRel.Quotient G (M.1.obj X)) ∧
          ∀ (a : G) x, g (a • x) = a • g x) :
    TwoSided K M := fun X member =>
  { mul_eq_one_symm := fun {f g} there => Subtype.ext <| funext <| by
      obtain ⟨G, _, _, _, equivariant⟩ := symmetric X member g.1 g.2
      exact leftInverse_symm_of_finite_orbits (p := f.1) (q := g.1) equivariant
        (congrFun (congrArg Subtype.val there)) }

/-- Every derivable equation holds in every model of the axioms whose one-sided
inverses are two-sided. -/
theorem Derives.sound {K : Set C} {E : HomRel C} {M : Models C} (twoSided : TwoSided K M)
    (valid : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), E f g → M.1.map f = M.1.map g)
    {X Y : C} {f g : X ⟶ Y} (h : Derives K E f g) : M.1.map f = M.1.map g := by
  induction h with
  | ofAxiom member => exact valid _ _ member
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => rw [Functor.map_comp, Functor.map_comp, ih₁, ih₂]
  | lift _ _ ih₁ ih₂ =>
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rw [map_prodLift, map_prodLift, ih₁, ih₂]
  | @rotate Γ X member f g _ ih =>
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨⟨γ, x⟩, rfl⟩ := (modelProductElements C M Γ X).symm.surjective z
    have there : polynomial M f γ * polynomial M g γ = 1 := by
      rw [← polynomial_after, ← polynomial_snd M γ]
      exact funext fun x => ConcreteCategory.congr_hom ih _
    have back := twoSided.polynomial_mul_eq_one member there
    rw [← polynomial_after, ← polynomial_snd M γ] at back
    exact congrFun back x

/-! ## Arrows modulo derivable equality -/

section Completeness

variable (K : Set C) (E : HomRel C)

/-- Derivability, as a relation between parallel arrows. -/
def derivable : HomRel C := Derives K E

instance : Congruence (derivable K E) where
  equivalence := ⟨fun f => .refl f, fun h => .symm h, fun h₁ h₂ => .trans h₁ h₂⟩
  comp_left f _ _ h := .comp (.refl f) h
  comp_right g h := .comp h (.refl g)

/-- The passage from arrows to their classes modulo derivable equality. -/
abbrev classes : C ⥤ CategoryTheory.Quotient (derivable K E) :=
  Quotient.functor (derivable K E)

theorem classes_map_eq_iff {X Y : C} {f g : X ⟶ Y} :
    (classes K E).map f = (classes K E).map g ↔ Derives K E f g :=
  Quotient.functor_map_eq_iff _ f g

/-- A product context is still a product after passing to classes. -/
noncomputable def classesProductIsLimit (X Y : C) :
    IsLimit (BinaryFan.mk ((classes K E).map (prod.fst : X ⨯ Y ⟶ X))
      ((classes K E).map (prod.snd : X ⨯ Y ⟶ Y))) := by
  refine BinaryFan.isLimitMk
    (fun cone => (classes K E).map
      (prod.lift ((classes K E).preimage (X := cone.pt.as) cone.fst)
        ((classes K E).preimage (X := cone.pt.as) cone.snd))) ?_ ?_ ?_
  · intro cone
    exact ((classes K E).map_comp _ _).symm.trans
      ((congrArg _ (prod.lift_fst _ _)).trans ((classes K E).map_preimage cone.fst))
  · intro cone
    exact ((classes K E).map_comp _ _).symm.trans
      ((congrArg _ (prod.lift_snd _ _)).trans ((classes K E).map_preimage cone.snd))
  · intro cone arrow first second
    obtain ⟨raw, rfl⟩ := (classes K E).map_surjective (X := cone.pt.as) arrow
    rw [← (classes K E).map_preimage (X := cone.pt.as) cone.fst] at first
    rw [← (classes K E).map_preimage (X := cone.pt.as) cone.snd] at second
    have first' := (classes_map_eq_iff K E).1 (((classes K E).map_comp raw prod.fst).trans first)
    have second' := (classes_map_eq_iff K E).1 (((classes K E).map_comp raw prod.snd).trans second)
    have both := Derives.lift first' second'
    rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id] at both
    exact (classes_map_eq_iff K E).2 both

instance : PreservesFiniteProducts (classes K E) := by
  have pairs : PreservesLimitsOfShape (Discrete WalkingPair) (classes K E) := by
    refine ⟨fun {factors} => ?_⟩
    have : PreservesLimit (pair (factors.obj ⟨.left⟩) (factors.obj ⟨.right⟩)) (classes K E) :=
      preservesLimit_of_preserves_limit_cone (prodIsProd _ _)
        ((isLimitMapConeBinaryFanEquiv _ _ _).symm (classesProductIsLimit K E _ _))
    exact preservesLimit_of_iso_diagram (classes K E) (diagramIsoPair factors).symm
  have terminal : PreservesLimit (Functor.empty.{0} C) (classes K E) := by
    refine preservesLimit_of_preserves_limit_cone terminalIsTerminal
      ((isLimitMapConeEmptyConeEquiv (classes K E) (⊤_ C)).symm
        (IsTerminal.ofUniqueHom (fun X => (classes K E).map (terminal.from X.as)) ?_))
    intro X arrow
    obtain ⟨raw, rfl⟩ := (classes K E).map_surjective (X := X.as) arrow
    exact congrArg _ (terminal.hom_ext _ _)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (classes K E)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-! ## Finitely many further variables -/

variable (A : C)

/-- Names for further variables: infinitely many of each sort to which `A` has
an arrow. -/
abbrev Name : Type := {X : C // Nonempty (A ⟶ X)} × ℕ

variable {A}

/-- The context `A` with the variables in `s`. -/
noncomputable abbrev stage (s : Finset (Name A)) : C :=
  A ⨯ ∏ᶜ fun n : s => n.1.1.1

/-- An arrow into a stage gives a value to every variable. -/
noncomputable def tuple {Z : C} (a : Z ⟶ A) (v : ∀ n : Name A, Z ⟶ n.1.1)
    (s : Finset (Name A)) : Z ⟶ stage s :=
  prod.lift a (Pi.lift fun n : s => v n.1)

open Classical in
/-- The value of a variable at a stage. A variable outside the stage gets a
value that `A` supplies. -/
noncomputable def value (s : Finset (Name A)) (n : Name A) : stage s ⟶ n.1.1 :=
  if h : n ∈ s then prod.snd ≫ Pi.π (fun n : s => n.1.1.1) ⟨n, h⟩
  else prod.fst ≫ n.1.2.some

theorem comp_tuple {Y Z : C} (k : Y ⟶ Z) (a : Z ⟶ A) (v : ∀ n : Name A, Z ⟶ n.1.1)
    (s : Finset (Name A)) :
    k ≫ tuple a v s = tuple (k ≫ a) (fun n => k ≫ v n) s := by
  unfold tuple stage
  rw [prod.comp_lift]
  congr 1
  apply Pi.hom_ext
  intro n
  simp

theorem tuple_fst {Z : C} (a : Z ⟶ A) (v : ∀ n : Name A, Z ⟶ n.1.1) (s : Finset (Name A)) :
    tuple a v s ≫ (prod.fst : stage s ⟶ A) = a :=
  prod.lift_fst _ _

theorem tuple_value {Z : C} (a : Z ⟶ A) (v : ∀ n : Name A, Z ⟶ n.1.1) {s : Finset (Name A)}
    {n : Name A} (h : n ∈ s) : tuple a v s ≫ value s n = v n := by
  rw [value, dite_eq_left h]
  unfold tuple stage
  rw [prod.lift_snd_assoc]
  exact limit.lift_π _ _

theorem tuple_congr {Z : C} (a : Z ⟶ A) {v w : ∀ n : Name A, Z ⟶ n.1.1} {s : Finset (Name A)}
    (h : ∀ n ∈ s, v n = w n) : tuple a v s = tuple a w s := by
  unfold tuple
  congr 2
  exact funext fun n => h n.1 n.2

theorem tuple_self (s : Finset (Name A)) : tuple prod.fst (value s) s = 𝟙 (stage s) := by
  unfold tuple stage
  apply prod.hom_ext
  · rw [prod.lift_fst, Category.id_comp]
  · rw [prod.lift_snd, Category.id_comp]
    apply Pi.hom_ext
    intro n
    refine (limit.lift_π _ _).trans ?_
    exact dite_eq_left n.2

/-- From one stage to another: common variables keep their values. -/
noncomputable def pass (s t : Finset (Name A)) : stage t ⟶ stage s :=
  tuple prod.fst (value t) s

theorem tuple_pass {Z : C} (a : Z ⟶ A) (v : ∀ n : Name A, Z ⟶ n.1.1) {s t : Finset (Name A)}
    (h : s ⊆ t) : tuple a v t ≫ pass s t = tuple a v s := by
  rw [pass, comp_tuple, tuple_fst]
  exact tuple_congr a fun n member => tuple_value a v (h member)

theorem pass_pass {s t u : Finset (Name A)} (h : s ⊆ t) : pass t u ≫ pass s t = pass s u :=
  tuple_pass _ _ h

theorem pass_section {s t : Finset (Name A)} (h : s ⊆ t) : pass t s ≫ pass s t = 𝟙 (stage s) :=
  (tuple_pass _ _ h).trans (tuple_self s)

variable (A) in
/-- The stages and the projections between them. -/
noncomputable def stages : Finset (Name A) ⥤ Cᵒᵖ where
  obj s := .op (stage s)
  map {s t} _ := (pass s t).op
  map_id s := congrArg Quiver.Hom.op (tuple_self s)
  map_comp f _ := congrArg Quiver.Hom.op (pass_pass (leOfHom f)).symm

/-! ## The generic model over a context -/

variable (A) in
/-- For each stage, the classes of arrows out of it. -/
noncomputable def stageModels : Finset (Name A) ⥤ C ⥤ Type :=
  stages A ⋙ (classes K E).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft C (CategoryTheory.Quotient (derivable K E)) Type).obj (classes K E)

variable (A) in
/-- Classes of arrows out of `A` and finitely many further variables. -/
noncomputable def genericFunctor : C ⥤ Type :=
  (stageModels K E A).flip ⋙ colim

open Classical in
instance : PreservesFiniteProducts (genericFunctor K E A) := by
  have flipped : PreservesFiniteProducts (stageModels K E A).flip := by
    refine ⟨fun n => ?_⟩
    apply preservesLimitsOfShape_of_evaluation (stageModels K E A).flip (Discrete (Fin n))
    intro s
    change PreservesLimitsOfShape (Discrete (Fin n))
      (classes K E ⋙ coyoneda.obj (.op ((classes K E).obj (stage s))))
    infer_instance
  have filtered : PreservesFiniteLimits (colim : (Finset (Name A) ⥤ Type) ⥤ Type) :=
    inferInstance
  have : PreservesFiniteProducts (colim : (Finset (Name A) ⥤ Type) ⥤ Type) := inferInstance
  exact inferInstanceAs (PreservesFiniteProducts ((stageModels K E A).flip ⋙ colim))

variable (A) in
/-- The generic model over `A`. -/
noncomputable def generic : Models C :=
  ⟨genericFunctor K E A, (inferInstance : PreservesFiniteProducts (genericFunctor K E A))⟩

/-- The element that an arrow out of a stage names. -/
noncomputable def point {X : C} (s : Finset (Name A)) (a : stage s ⟶ X) :
    (generic K E A).1.obj X :=
  colimit.ι ((stageModels K E A).flip.obj X) s ((classes K E).map a)

theorem exists_point {X : C} (m : (generic K E A).1.obj X) :
    ∃ (s : Finset (Name A)) (a : stage s ⟶ X), point K E s a = m := by
  obtain ⟨s, a, rfl⟩ := Types.jointly_surjective' (F := (stageModels K E A).flip.obj X) m
  obtain ⟨raw, rfl⟩ := (classes K E).map_surjective (X := stage s) a
  exact ⟨s, raw, rfl⟩

theorem map_point {X Y : C} (f : X ⟶ Y) (s : Finset (Name A)) (a : stage s ⟶ X) :
    (generic K E A).1.map f (point K E s a) = point K E s (a ≫ f) := by
  have natural := ConcreteCategory.congr_hom
    (colimit.ι_map ((stageModels K E A).flip.map f) s) ((classes K E).map a)
  refine natural.trans ?_
  exact congrArg (colimit.ι ((stageModels K E A).flip.obj Y) s) ((classes K E).map_comp a f).symm

theorem point_pass {X : C} {s t : Finset (Name A)} (h : s ⊆ t) (a : stage s ⟶ X) :
    point K E t (pass s t ≫ a) = point K E s a := by
  have natural := ConcreteCategory.congr_hom
    (colimit.w ((stageModels K E A).flip.obj X) (homOfLE h)) ((classes K E).map a)
  refine Eq.trans ?_ natural
  exact congrArg (colimit.ι ((stageModels K E A).flip.obj X) t) ((classes K E).map_comp _ a)

open Classical in
theorem point_eq_iff {X : C} {s : Finset (Name A)} {a b : stage s ⟶ X} :
    point K E s a = point K E s b ↔ Derives K E a b := by
  refine ⟨fun same => ?_, fun same => congrArg (colimit.ι ((stageModels K E A).flip.obj X) s)
    ((classes_map_eq_iff K E).2 same)⟩
  obtain ⟨t, left, right, same⟩ :=
    (Types.FilteredColimit.colimit_eq_iff ((stageModels K E A).flip.obj X)).1 same
  have later : Derives K E (pass s t ≫ a) (pass s t ≫ b) :=
    (classes_map_eq_iff K E).1
      (((classes K E).map_comp _ a).trans (same.trans ((classes K E).map_comp _ b).symm))
  have back := Derives.comp (.refl (pass t s)) later
  rwa [← Category.assoc, ← Category.assoc, pass_section (leOfHom left), Category.id_comp,
    Category.id_comp] at back

theorem polynomial_point {Γ X : C} (f : Γ ⨯ X ⟶ X) {s : Finset (Name A)} (c : stage s ⟶ Γ)
    (a : stage s ⟶ X) :
    polynomial (generic K E A) f (point K E s c) (point K E s a) = point K E s (prod.lift c a ≫ f) := by
  have paired := map_prodLift (generic K E A) c a (point K E s (𝟙 _))
  rw [map_point, map_point, map_point, Category.id_comp, Category.id_comp, Category.id_comp]
    at paired
  rw [← map_point, paired]
  rfl

/-- The generic model satisfies the axioms. -/
theorem generic_valid {X Y : C} (f g : X ⟶ Y) (axiom_ : E f g) :
    (generic K E A).1.map f = (generic K E A).1.map g := by
  refine ConcreteCategory.hom_ext _ _ fun m => ?_
  obtain ⟨s, a, rfl⟩ := exists_point K E m
  rw [map_point, map_point, point_eq_iff]
  exact .comp (.refl a) (.ofAxiom axiom_)

open Classical in
/-- One-sided inverses among the unary polynomials of the generic model are
two-sided: compare them at a variable of a later stage, and apply `rotate`. -/
theorem generic_twoSided : TwoSided K (generic K E A) := by
  intro X member
  refine { mul_eq_one_symm := ?_ }
  rintro ⟨_, Γ, f, γ, rfl⟩ ⟨_, Δ, g, δ, rfl⟩ there
  have there : polynomial (generic K E A) f γ * polynomial (generic K E A) g δ = 1 :=
    congrArg Subtype.val there
  refine Subtype.ext (funext fun m => ?_)
  change polynomial (generic K E A) g δ (polynomial (generic K E A) f γ m) = m
  -- a common stage for the two indices and the argument
  obtain ⟨s₁, c, rfl⟩ := exists_point K E γ
  obtain ⟨s₂, d, rfl⟩ := exists_point K E δ
  obtain ⟨s₃, a, rfl⟩ := exists_point K E m
  obtain ⟨s, h₁, h₂, h₃⟩ : ∃ s, s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s :=
    ⟨s₁ ∪ s₂ ∪ s₃, fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
  rw [← point_pass K E h₁ c, ← point_pass K E h₂ d] at there ⊢
  rw [← point_pass K E h₃ a]
  generalize pass s₁ s ≫ c = c at there ⊢
  generalize pass s₂ s ≫ d = d at there ⊢
  generalize pass s₃ s ≫ a = a at there ⊢
  -- a variable outside that stage
  have inhabited : Nonempty (A ⟶ X) := ⟨tuple (𝟙 A) (fun n => n.1.2.some) s ≫ a⟩
  obtain ⟨k, fresh⟩ := Infinite.exists_notMem_finset (s.image Prod.snd)
  let n : Name A := (⟨X, inhabited⟩, k)
  have new : n ∉ s := fun member => fresh (Finset.mem_image_of_mem Prod.snd member)
  let t := insert n s
  have h : s ⊆ t := Finset.subset_insert n s
  let e : stage s ⨯ X ⟶ stage t :=
    tuple (prod.fst ≫ prod.fst)
      (Function.update (fun m => prod.fst ≫ value s m) n prod.snd) t
  have e_pass : e ≫ pass s t = prod.fst := by
    rw [tuple_pass _ _ h, tuple_congr (w := fun m => prod.fst ≫ value s m), ← comp_tuple,
      tuple_self, Category.comp_id]
    intro m member
    exact Function.update_of_ne (by rintro rfl; exact new member) _ _
  have e_value : e ≫ value t n = prod.snd :=
    (tuple_value _ _ (Finset.mem_insert_self n s)).trans (Function.update_self ..)
  -- the hypothesis there
  have here := congrFun there (point K E t (value t n))
  change polynomial (generic K E A) f _ (polynomial (generic K E A) g _ _) =
    point K E t (value t n) at here
  rw [← point_pass K E h c, ← point_pass K E h d, polynomial_point, polynomial_point,
    point_eq_iff] at here
  have derived := Derives.comp (.refl e) here
  rw [e_value] at derived
  have turned := Derives.rotate (E := E) member (prod.lift (prod.fst ≫ c) prod.snd ≫ f)
    (prod.lift (prod.fst ≫ d) prod.snd ≫ g) (by
      refine (Eq.subst (motive := fun arrow => Derives K E arrow prod.snd) ?_ derived)
      simp only [after, prod.comp_lift, prod.lift_fst, prod.lift_snd, ← Category.assoc, e_pass,
        e_value])
  have result := Derives.comp (.refl (prod.lift (𝟙 (stage s)) a)) turned
  rw [polynomial_point, polynomial_point, point_eq_iff]
  rw [prod.lift_snd] at result
  refine (Eq.subst (motive := fun arrow => Derives K E arrow a) ?_ result)
  simp only [after, prod.comp_lift, prod.lift_fst, prod.lift_snd, ← Category.assoc,
    Category.id_comp]

/-- **Completeness.** The calculus derives exactly the equations that hold in
every product-preserving model of the axioms whose one-sided inverse unary
polynomials are two-sided. -/
theorem derives_iff {A B : C} {f g : A ⟶ B} :
    Derives K E f g ↔
      ∀ M : Models C, TwoSided K M →
        (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), E f g → M.1.map f = M.1.map g) →
        M.1.map f = M.1.map g := by
  refine ⟨fun h M twoSided valid => h.sound twoSided valid, fun h => ?_⟩
  have same := h (generic K E A) (generic_twoSided K E) fun _ _ => generic_valid K E
  have same := ConcreteCategory.congr_hom same (point K E ∅ prod.fst)
  rw [map_point, map_point, point_eq_iff] at same
  have back := Derives.comp (.refl (tuple (𝟙 A) (fun n => n.1.2.some) ∅)) same
  rwa [← Category.assoc, ← Category.assoc, tuple_fst, Category.id_comp, Category.id_comp] at back

/-- An equation of all finite models that the calculus does not derive fails in
a model that has an infinite carrier, although its one-sided inverses are
two-sided. -/
theorem exists_infinite_model_of_not_derives {A B : C} {f g : A ⟶ B}
    (finite : ∀ M : Models C, (∀ X, Finite (M.1.obj X)) →
      (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), E f g → M.1.map f = M.1.map g) →
      M.1.map f = M.1.map g)
    (open_ : ¬ Derives K E f g) :
    ∃ M : Models C, TwoSided K M ∧ (∃ X, Infinite (M.1.obj X)) ∧
      (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), E f g → M.1.map f = M.1.map g) ∧
      M.1.map f ≠ M.1.map g := by
  rw [derives_iff] at open_
  push Not at open_
  obtain ⟨M, twoSided, valid, different⟩ := open_
  refine ⟨M, twoSided, ?_, valid, different⟩
  by_contra none
  push Not at none
  exact different (finite M (fun X => not_infinite_iff_finite.1 (by simpa using none X)) valid)

end Completeness

end Mettapedia.OSLF.CartesianContextModels
