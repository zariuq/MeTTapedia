module

public import Mettapedia.TypeTheory.ContextualImageFactorization
public import Mettapedia.TypeTheory.ContextualSmallFamilyUniverse
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.CoveredFuturePowerClassifier

/-!
# Constructed contextual equivalence quotients and Heyting quantifiers

Every restriction-stable family of equivalence relations has its actual
pointwise quotient, quotient projection and effective kernel. Quotient
elimination constructs every compatible natural factor and proves uniqueness.
For a family indexed by the quotient, the same construction identifies its
sections with compatible sections over the original contexts. Fibre values
are compared after transport, without selecting representatives.

Stable predicates admit inverse image, existential image and universal
image. Universal image quantifies over all future worlds and actual arrows,
so it remains stable under restriction. The two order adjunctions and literal
pullback comparisons are proved on these actual constructions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.ContextualPresheafExactness

open CategoryTheory ContextualWitnessCover ContextualImageFactorization
open Mettapedia.TypeTheory.MaterialSets.Hypersets.CoveredFuturePowerClassifier

universe u v w z
variable {D : Type u} [Category.{u} D]
variable (A : D ⥤ Type v)

structure StableEquivalence where
  relation : ∀ point, Setoid (A.obj point)
  restricted : ∀ {first second} (step : first ⟶ second) {left right : A.obj first},
    (relation first).r left right → (relation second).r (A.map step left) (A.map step right)

namespace StableEquivalence

variable (relation : StableEquivalence A)

def quotient : D ⥤ Type v where
  obj point := Quotient (relation.relation point)
  map step := TypeCat.ofHom
    (Quotient.map (A.map step) (fun {_ _} same => relation.restricted step same))
  map_id point := by
    apply ConcreteCategory.hom_ext
    intro value
    refine Quotient.inductionOn value fun argument => ?_
    exact congrArg (Quotient.mk _) (A.map_id_apply point argument)
  map_comp {first _middle last} earlier later := by
    apply ConcreteCategory.hom_ext
    intro value
    refine Quotient.inductionOn value fun argument => ?_
    exact congrArg (Quotient.mk (relation.relation last)) (A.map_comp_apply earlier later argument)

def projection : NaturalHom A (quotient A relation) where
  app point := Quotient.mk (relation.relation point)
  naturality _ _ := rfl

theorem projection_surjective (point : D) : Function.Surjective ((projection A relation).app point) := by
  intro value
  exact Quotient.inductionOn value fun argument => ⟨argument, rfl⟩

theorem effective_kernel (point : D) (first second : A.obj point) :
    (projection A relation).app point first = (projection A relation).app point second ↔
      (relation.relation point).r first second := ⟨Quotient.exact, Quotient.sound⟩

def respects {B : D ⥤ Type w} (operation : NaturalHom A B) : Prop :=
  ∀ point {first second}, (relation.relation point).r first second →
    operation.app point first = operation.app point second

def descend {B : D ⥤ Type w} (operation : NaturalHom A B)
    (compatible : respects A relation operation) : NaturalHom (quotient A relation) B where
  app point := Quotient.lift (operation.app point) (fun _ _ same => compatible point same)
  naturality step value := Quotient.inductionOn value fun argument => operation.naturality step argument

theorem descend_projection {B : D ⥤ Type w} (operation : NaturalHom A B)
    (compatible : respects A relation operation) :
    (projection A relation).comp (descend A relation operation compatible) = operation := by
  apply NaturalHom.ext
  intro _ _
  rfl

theorem descend_unique {B : D ⥤ Type w} (operation : NaturalHom A B)
    (compatible : respects A relation operation) (other : NaturalHom (quotient A relation) B)
    (factorization : (projection A relation).comp other = operation) :
    other = descend A relation operation compatible := by
  apply NaturalHom.ext
  intro point value
  refine Quotient.inductionOn value fun argument => ?_
  exact congrArg (fun map : NaturalHom A B => map.app point argument) factorization

theorem quotient_universal {B : D ⥤ Type w} (operation : NaturalHom A B)
    (compatible : respects A relation operation) :
    ∃! factor : NaturalHom (quotient A relation) B,
      (projection A relation).comp factor = operation :=
  ⟨descend A relation operation compatible, descend_projection A relation operation compatible,
    fun other factors => descend_unique A relation operation compatible other factors⟩

def relationObject : D ⥤ Type v where
  obj point := {pair : A.obj point × A.obj point // (relation.relation point).r pair.1 pair.2}
  map step := TypeCat.ofHom fun receipt =>
    ⟨(A.map step receipt.val.1, A.map step receipt.val.2), relation.restricted step receipt.property⟩
  map_id point := by
    apply ConcreteCategory.hom_ext
    intro receipt
    exact Subtype.ext (Prod.ext (A.map_id_apply point receipt.val.1) (A.map_id_apply point receipt.val.2))
  map_comp earlier later := by
    apply ConcreteCategory.hom_ext
    intro receipt
    exact Subtype.ext (Prod.ext (A.map_comp_apply earlier later receipt.val.1)
      (A.map_comp_apply earlier later receipt.val.2))

def first : NaturalHom (relationObject A relation) A where
  app _ receipt := receipt.val.1
  naturality _ _ := rfl

def second : NaturalHom (relationObject A relation) A where
  app _ receipt := receipt.val.2
  naturality _ _ := rfl

def relationToKernel : NaturalHom (relationObject A relation)
    (ContextualKernelQuotients.kernelPair (projection A relation)) where
  app point receipt := ⟨receipt.val, (effective_kernel A relation point receipt.val.1 receipt.val.2).mpr
    receipt.property⟩
  naturality _ _ := Subtype.ext rfl

def kernelToRelation : NaturalHom (ContextualKernelQuotients.kernelPair (projection A relation))
    (relationObject A relation) where
  app point receipt := ⟨receipt.val, (effective_kernel A relation point receipt.val.1 receipt.val.2).mp
    receipt.property⟩
  naturality _ _ := Subtype.ext rfl

theorem relation_kernel_left (point : D) (receipt : (relationObject A relation).obj point) :
    (kernelToRelation A relation).app point ((relationToKernel A relation).app point receipt) = receipt :=
  Subtype.ext rfl

theorem relation_kernel_right (point : D)
    (receipt : (ContextualKernelQuotients.kernelPair (projection A relation)).obj point) :
    (relationToKernel A relation).app point ((kernelToRelation A relation).app point receipt) = receipt :=
  Subtype.ext rfl

def relationKernelEquiv (point : D) : (relationObject A relation).obj point ≃
    (ContextualKernelQuotients.kernelPair (projection A relation)).obj point where
  toFun := (relationToKernel A relation).app point
  invFun := (kernelToRelation A relation).app point
  left_inv := relation_kernel_left A relation point
  right_inv := relation_kernel_right A relation point

theorem relationToKernel_first : (relationToKernel A relation).comp
    (ContextualKernelQuotients.kernelFirst (projection A relation)) = first A relation := by
  apply NaturalHom.ext
  intro _ _
  rfl

theorem relationToKernel_second : (relationToKernel A relation).comp
    (ContextualKernelQuotients.kernelSecond (projection A relation)) = second A relation := by
  apply NaturalHom.ext
  intro _ _
  rfl

section Dependent

open ContextualSmallFamilyUniverse (elementMap)

variable (B : (quotient A relation).Elements ⥤ Type w)

/-- The family seen by a program that still has the original argument. -/
abbrev onSource :=
  Mettapedia.GSLT.Topos.ConstructivePresheaf.restrict (elementMap (projection A relation)) B

def restrictSection (s : B.sections) : (onSource A relation B).sections :=
  ⟨fun p => s.val ((elementMap (projection A relation)).obj p),
    fun step => s.property ((elementMap (projection A relation)).map step)⟩

/-- The fibres may be different expressions. The equivalence relation
identifies their indices, and a section must respect this identification. -/
def respectsSection (s : (onSource A relation B).sections) : Prop :=
  ∀ world {x y : A.obj world}, (relation.relation world).r x y →
    HEq (s.val (A.elementsMk world x)) (s.val (A.elementsMk world y))

theorem respectsSection_iff (s : (onSource A relation B).sections) :
    respectsSection A relation B s ↔
      ∀ world {x y : A.obj world} (h : (relation.relation world).r x y),
        cast (congrArg (fun q => B.obj ((quotient A relation).elementsMk world q))
          ((effective_kernel A relation world x y).mpr h)) (s.val (A.elementsMk world x)) =
            s.val (A.elementsMk world y) := by
  constructor
  · intro respect world x y h
    exact eq_of_heq ((cast_heq _ _).trans (respect world h))
  · intro transport world x y h
    exact (cast_heq _ _).symm.trans (heq_of_eq (transport world h))

theorem restrict_respects (s : B.sections) :
    respectsSection A relation B (restrictSection A relation B s) := by
  intro world x y h
  have compare (q r : (quotient A relation).obj world) (same : q = r) :
      HEq (s.val ((quotient A relation).elementsMk world q))
        (s.val ((quotient A relation).elementsMk world r)) := by
    cases same
    rfl
  exact compare _ _ ((effective_kernel A relation world x y).mpr h)

/-- Quotient elimination constructs the whole natural section. The
restriction equation uses the given section at the actual source arrow. -/
def descendSection (s : (onSource A relation B).sections)
    (h : respectsSection A relation B s) : B.sections :=
  ⟨fun p => Quotient.hrecOn'
      (φ := fun q : Quotient (relation.relation p.obj) =>
        B.obj ((quotient A relation).elementsMk p.obj q))
      p.val (fun x => s.val (A.elementsMk p.obj x)) (fun _ _ same => h p.obj same), by
    rintro @⟨d, a⟩ @⟨e, b⟩ ⟨step, same⟩
    change d ⟶ e at step
    change (quotient A relation).map step a = b at same
    subst b
    obtain ⟨x, rfl⟩ := projection_surjective A relation d a
    exact s.property (Functor.Elements.homMk (x := A.elementsMk d x)
      (y := A.elementsMk e (A.map step x)) step rfl)⟩

theorem descendSection_beta (s : (onSource A relation B).sections)
    (h : respectsSection A relation B s) :
    restrictSection A relation B (descendSection A relation B s h) = s := by
  apply Subtype.ext
  funext p
  cases p
  rfl

theorem restrictSection_injective : Function.Injective (restrictSection A relation B) := by
  intro s t same
  apply Subtype.ext
  funext p
  rcases p with @⟨d, q⟩
  obtain ⟨x, rfl⟩ := projection_surjective A relation d q
  exact congrArg (fun u => u.val (A.elementsMk d x)) same

def sectionEquiv :
    B.sections ≃ {s : (onSource A relation B).sections // respectsSection A relation B s} where
  toFun s := ⟨restrictSection A relation B s, restrict_respects A relation B s⟩
  invFun s := descendSection A relation B s.val s.property
  left_inv _ := restrictSection_injective A relation B (descendSection_beta A relation B _ _)
  right_inv _ := Subtype.ext (descendSection_beta A relation B _ _)

theorem dependent_iff (s : (onSource A relation B).sections) :
    (∃! t, restrictSection A relation B t = s) ↔ respectsSection A relation B s := by
  constructor
  · rintro ⟨t, rfl, _⟩
    exact restrict_respects A relation B t
  · intro h
    have beta := descendSection_beta A relation B s h
    exact ⟨_, beta, fun _ same => restrictSection_injective A relation B (same.trans beta.symm)⟩

/-- A squash into a family of propositions needs no extra equality data. -/
theorem dependent_mere (unique : ∀ p, Subsingleton (B.obj p))
    (s : (onSource A relation B).sections) :
    ∃! t, restrictSection A relation B t = s := by
  rw [dependent_iff, respectsSection_iff]
  intro world x y h
  exact (unique _).elim _ _

section Substitution

variable {X : D ⥤ Type z} (R : StableEquivalence X) (f : NaturalHom X A)
  (preserves : ∀ world {x y : X.obj world}, (R.relation world).r x y →
    (relation.relation world).r (f.app world x) (f.app world y))

/-- Substituting representatives induces a substitution of classes. -/
def mapClasses : NaturalHom (quotient X R) (quotient A relation) :=
  descend X R (f.comp (projection A relation))
    (fun world _ _ h => (effective_kernel A relation world _ _).mpr (preserves world h))

abbrev substituteFamily :=
  Mettapedia.GSLT.Topos.ConstructivePresheaf.restrict (elementMap (mapClasses A relation R f preserves)) B

def substituteSection (s : (onSource A relation B).sections) :
    (onSource X R (substituteFamily A relation B R f preserves)).sections :=
  ⟨fun p => s.val ((elementMap f).obj p), fun step => s.property ((elementMap f).map step)⟩

theorem substitute_respects (s : (onSource A relation B).sections)
    (h : respectsSection A relation B s) :
    respectsSection X R (substituteFamily A relation B R f preserves)
      (substituteSection A relation B R f preserves s) :=
  fun world _ _ same => h world (preserves world same)

/-- Descent commutes with every relation-preserving substitution,
including those that introduce new identifications. -/
theorem descend_substitute (s : (onSource A relation B).sections)
    (h : respectsSection A relation B s) :
    descendSection X R (substituteFamily A relation B R f preserves)
        (substituteSection A relation B R f preserves s)
        (substitute_respects A relation B R f preserves s h) =
      ⟨fun p => (descendSection A relation B s h).val
        ((elementMap (mapClasses A relation R f preserves)).obj p),
       fun step => (descendSection A relation B s h).property
        ((elementMap (mapClasses A relation R f preserves)).map step)⟩ := by
  apply restrictSection_injective
  rw [descendSection_beta]
  apply Subtype.ext
  funext p
  cases p
  rfl

end Substitution

end Dependent

/-! ## Choosing representatives over a fixed vocabulary

A list of candidates need only meet each class. It may have repetitions
and the vocabulary itself can be infinite. A test at each world suffices
for making choices within that world. A natural choice requires the
answers to agree along every change of world. -/

structure Representatives where
  pick : NaturalHom (quotient A relation) A
  right : ∀ i y, (projection A relation).app i (pick.app i y) = y

theorem Representatives.equal_iff (s : Representatives A relation)
    (i : D) (x y : A.obj i) :
    s.pick.app i ((projection A relation).app i x) =
        s.pick.app i ((projection A relation).app i y) ↔ (relation.relation i).r x y := by
  rw [← effective_kernel]
  constructor
  · intro h
    simpa only [s.right] using congrArg ((projection A relation).app i) h
  exact congrArg (s.pick.app i)

namespace Fixed

/-- The names stay fixed while their equivalence relation changes.
Write the functor laws explicitly to keep the choice audit constructive. -/
abbrev names (D : Type u) [Category.{u} D] (X : Type v) : D ⥤ Type v where
  obj _ := X
  map _ := TypeCat.ofHom id
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X : Type v} {R : StableEquivalence (names D X)}

structure Test (R : StableEquivalence (names D X)) where
  ask : D → X → X → Bool
  correct : ∀ i x y, ask i x y = true ↔ (R.relation i).r x y
  natural : ∀ {i j : D} (_ : i ⟶ j) (x y : X), ask i x y = ask j x y

def fromSection [DecidableEq X] (s : Representatives _ R) : Test R where
  ask i x y := decide ((s.pick.app i ((projection _ R).app i x) : X) =
    s.pick.app i ((projection _ R).app i y))
  correct i x y := by rw [decide_eq_true_iff]; exact s.equal_iff _ _ i x y
  natural {i j} e x y := by
    have move (t : X) : s.pick.app i ((projection _ R).app i t) =
        s.pick.app j ((projection _ R).app j t) :=
      s.pick.naturality e ((projection _ R).app i t)
    rw [move x,move y]

def Meets (R : StableEquivalence (names D X)) (xs : List X) : Prop :=
  ∀ i (x : X), ∃ y ∈ xs, (R.relation i).r x y

variable (t : Test R) (xs : List X) (enough : Meets R xs)

def select : NaturalHom (names D X) (names D X) where
  app i x := (xs.find? (t.ask i x)).getD x
  naturality {i j} e x := by
    change (xs.find? (t.ask i x)).getD x = (xs.find? (t.ask j x)).getD x
    rw [funext (t.natural e x)]

include enough in
theorem selected (i : D) (x : X) :
    ∃ y, xs.find? (t.ask i x) = some y ∧ (R.relation i).r x y := by
  cases yes : xs.find? (t.ask i x) with
  | none =>
    obtain ⟨y,mem,rel⟩ := enough i x
    exact False.elim (List.find?_eq_none.mp yes y mem ((t.correct i x y).mpr rel))
  | some y => exact ⟨y,rfl,(t.correct i x y).mp (List.find?_some yes)⟩

include enough in
theorem select_respects : respects _ R (select t xs) := by
  intro i x y related
  have same : t.ask i x = t.ask i y := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [t.correct,t.correct]
    exact ⟨(R.relation i).trans ((R.relation i).symm related), (R.relation i).trans related⟩
  obtain ⟨z,found,_⟩ := selected t xs enough i y
  change (xs.find? (t.ask i x)).getD x = (xs.find? (t.ask i y)).getD y
  rw [same,found]
  rfl

def representatives (covered : Meets R xs) : Representatives _ R where
  pick := descend _ R (select t xs) (select_respects t xs covered)
  right i value := by
    obtain ⟨x,rfl⟩ := projection_surjective _ R i value
    obtain ⟨y,found,rel⟩ := selected t xs covered i x
    apply (effective_kernel _ R i _ x).mpr
    change (R.relation i).r ((xs.find? (t.ask i x)).getD x) x
    rw [found]
    exact (R.relation i).symm rel

include enough in
theorem splits_iff [DecidableEq X] :
    Nonempty (Representatives _ R) ↔ Nonempty (Test R) :=
  ⟨fun ⟨s⟩ => ⟨fromSection s⟩, fun ⟨test⟩ => ⟨representatives test xs enough⟩⟩

/-- Identify two generators once a stable proposition holds. The
quotient is formed at every world, including those before a change. -/
def identify (P : D → Prop) (stable : ∀ {i j : D}, (i ⟶ j) → P i → P j) :
    StableEquivalence (names D Bool) where
  relation i :=
    { r := fun x y => x = y ∨ P i
      iseqv :=
        { refl := fun _ => .inl rfl
          symm := fun h => h.imp Eq.symm id
          trans := by
            rintro x y z (rfl | h) hz
            · exact hz
            · exact .inr h } }
  restricted := by
    intro i j e x y h
    exact Or.imp id (stable e) h

/-- Choice of representatives for this one quotient is equivalent
to a decision for P that survives every arrow, with no global choice
or classical logic needed in either construction. -/
theorem identify_iff (P : D → Prop) (stable : ∀ {i j : D}, (i ⟶ j) → P i → P j) :
    Nonempty (Representatives _ (identify P stable)) ↔
      ∃ verdict : D → Bool, (∀ i, verdict i = true ↔ P i) ∧
        ∀ {i j : D}, (i ⟶ j) → verdict i = verdict j := by
  have covers : Meets (identify P stable) [false,true] := by
    intro i x
    exact ⟨x,by cases x <;> simp,.inl rfl⟩
  rw [splits_iff _ covers]
  constructor
  · rintro ⟨t⟩
    refine ⟨fun i => t.ask i false true,fun i => ?_,fun e => t.natural e false true⟩
    rw [t.correct]
    exact or_iff_right (by decide : ¬ false = true)
  · rintro ⟨v,h,stableV⟩
    refine ⟨⟨fun i x y => decide (x = y) || v i,?_,?_⟩⟩
    · intro i x y
      rw [Bool.or_eq_true,decide_eq_true_iff,h]
      rfl
    · intro i j e x y
      rw [stableV e]

/-- At each separate world a local decision gives a section, even
if the decisions cannot form a natural transformation. -/
def localPick (P : D → Prop) (stable : ∀ {i j : D}, (i ⟶ j) → P i → P j)
    (i : D) (test : Decidable (P i)) : (quotient _ (identify P stable)).obj i → Bool :=
  if known : P i then fun _ => false
  else Quotient.lift (fun x => x) (by intro x y h; exact Or.resolve_right h known)

theorem localPick_right (P : D → Prop) (stable : ∀ {i j : D}, (i ⟶ j) → P i → P j)
    (i : D) (test : Decidable (P i)) (y : (quotient _ (identify P stable)).obj i) :
    (projection _ (identify P stable)).app i (localPick P stable i test y) = y := by
  obtain ⟨x,rfl⟩ := projection_surjective _ (identify P stable) i y
  cases test with
  | isTrue yes => exact (effective_kernel _ (identify P stable) i false x).mpr (.inr yes)
  | isFalse _ => rfl

end Fixed

end StableEquivalence

/-- A monic relation presentation and the actual equivalence laws of its
image. The record does not contain a quotient or a quotient inverse. -/
structure MonicEquivalence {A : D ⥤ Type v} (R : D ⥤ Type w) where
  inclusion : NaturalHom R (product A A)
  injective : ∀ point, Function.Injective (inclusion.app point)
  laws : ∀ point, Equivalence (fun first second : A.obj point =>
    ∃ receipt, inclusion.app point receipt = (first, second))

namespace MonicEquivalence

variable {A : D ⥤ Type v} {R : D ⥤ Type w} (presentation : MonicEquivalence (A := A) R)

def relation : StableEquivalence A where
  relation point :=
    { r := fun first second => ∃ receipt, presentation.inclusion.app point receipt = (first, second)
      iseqv := presentation.laws point }
  restricted {first second} step {_ _} available := by
    obtain ⟨receipt, same⟩ := available
    exact ⟨R.map step receipt, (presentation.inclusion.naturality step receipt).symm.trans
      (congrArg ((product A A).map step) same)⟩

def left : NaturalHom R A := presentation.inclusion.comp (firstProjection A A)

def right : NaturalHom R A := presentation.inclusion.comp (secondProjection A A)

theorem image_effective (point : D) (first second : A.obj point) :
    (StableEquivalence.projection A presentation.relation).app point first =
      (StableEquivalence.projection A presentation.relation).app point second ↔
        ∃ receipt, presentation.inclusion.app point receipt = (first, second) :=
  StableEquivalence.effective_kernel A presentation.relation point first second

theorem equalizes : presentation.left.comp (StableEquivalence.projection A presentation.relation) =
    presentation.right.comp (StableEquivalence.projection A presentation.relation) := by
  apply NaturalHom.ext
  intro point receipt
  exact (presentation.image_effective point _ _).mpr ⟨receipt, Prod.ext rfl rfl⟩

theorem compatible_iff {B : D ⥤ Type z} (operation : NaturalHom A B) :
    StableEquivalence.respects A presentation.relation operation ↔
      presentation.left.comp operation = presentation.right.comp operation := by
  constructor
  · intro compatible
    apply NaturalHom.ext
    intro point receipt
    exact compatible point ⟨receipt, Prod.ext rfl rfl⟩
  · intro equalizes point first second available
    obtain ⟨receipt, same⟩ := available
    have law := congrArg (fun map : NaturalHom R B => map.app point receipt) equalizes
    exact (congrArg (operation.app point) (congrArg Prod.fst same)).symm.trans
      (law.trans (congrArg (operation.app point) (congrArg Prod.snd same)))

/-- Quotient elimination, rather than selection of a relation receipt,
constructs every natural coequalizing map. -/
theorem quotient_universal {B : D ⥤ Type z} (operation : NaturalHom A B)
    (equalizes : presentation.left.comp operation = presentation.right.comp operation) :
    ∃! factor : NaturalHom (StableEquivalence.quotient A presentation.relation) B,
      (StableEquivalence.projection A presentation.relation).comp factor = operation :=
  StableEquivalence.quotient_universal A presentation.relation operation
    ((presentation.compatible_iff operation).mpr equalizes)

end MonicEquivalence

def Included {A : D ⥤ Type v} (first second : StablePredicate A) : Prop :=
  ∀ point, first.holds point → second.holds point

instance stablePredicateOrder {A : D ⥤ Type v} : PartialOrder (StablePredicate A) where
  le := Included
  le_refl _ := fun _ available => available
  le_trans _ _ _ first second := fun point available => second point (first point available)
  le_antisymm first second forward backward :=
    StablePredicate.ext first second (fun point => ⟨forward point, backward point⟩)

def conjunction {A : D ⥤ Type v} (first second : StablePredicate A) : StablePredicate A where
  holds point := first.holds point ∧ second.holds point
  closed step available := ⟨first.closed step available.1, second.closed step available.2⟩

def inverseImage {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B)
    (predicate : StablePredicate B) : StablePredicate A where
  holds point := predicate.holds { obj := point.obj, val := operation.app point.obj point.val }
  closed {first second} step available := predicate.closed
    (Functor.Elements.homMk (F := B) step.hom
      ((operation.naturality step.hom first.val).trans (congrArg (operation.app second.obj) step.map_val))) available

def existsImage {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B)
    (predicate : StablePredicate A) : StablePredicate B where
  holds point := ∃ argument : A.obj point.obj,
    operation.app point.obj argument = point.val ∧ predicate.holds { obj := point.obj, val := argument }
  closed {first second} step available := by
    obtain ⟨argument, same, holds⟩ := available
    exact ⟨A.map step.hom argument,
      (operation.naturality step.hom argument).symm.trans
        ((congrArg (B.map step.hom) same).trans step.map_val),
      predicate.closed (Functor.Elements.homMk (F := A) step.hom rfl) holds⟩

/-- All future arrows are necessary for a stable universal quantifier. -/
def forallImage {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B)
    (predicate : StablePredicate A) : StablePredicate B where
  holds point := ∀ (future : D) (arrival : point.obj ⟶ future) (argument : A.obj future),
    operation.app future argument = B.map arrival point.val → predicate.holds { obj := future, val := argument }
  closed {first second} step available := by
    intro future arrival argument same
    exact available future (step.hom ≫ arrival) argument
      (same.trans ((congrArg (B.map arrival) step.map_val).symm.trans
        (B.map_comp_apply step.hom arrival first.val).symm))

theorem exists_inverse_adjunction {A : D ⥤ Type v} {B : D ⥤ Type w}
    (operation : NaturalHom A B) (first : StablePredicate A) (second : StablePredicate B) :
    Included (existsImage operation first) second ↔ Included first (inverseImage operation second) := by
  constructor
  · intro bound point available
    exact bound { obj := point.obj, val := operation.app point.obj point.val } ⟨point.val, rfl, available⟩
  · intro bound point available
    cases point; rename_i obj val
    obtain ⟨argument, same, holds⟩ := available
    have truth := bound { obj := obj, val := argument } holds
    change second.holds { obj := obj, val := operation.app obj argument } at truth
    dsimp only at same
    exact same ▸ truth

theorem inverse_forall_adjunction {A : D ⥤ Type v} {B : D ⥤ Type w}
    (operation : NaturalHom A B) (first : StablePredicate B) (second : StablePredicate A) :
    Included (inverseImage operation first) second ↔ Included first (forallImage operation second) := by
  constructor
  · intro bound point available future arrival argument same
    have transported := first.closed
      (Functor.Elements.homMk (F := B) (x := point) (y := { obj := future, val := B.map arrival point.val }) arrival rfl) available
    apply bound { obj := future, val := argument }
    change first.holds { obj := future, val := operation.app future argument }
    exact same.symm ▸ transported
  · intro bound point available
    exact bound { obj := point.obj, val := operation.app point.obj point.val } available point.obj (𝟙 point.obj) point.val
      (B.map_id_apply point.obj (operation.app point.obj point.val)).symm

theorem existsInverseGalois {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B) :
    GaloisConnection (existsImage operation) (inverseImage operation) :=
  exists_inverse_adjunction operation

theorem inverseForallGalois {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B) :
    GaloisConnection (inverseImage operation) (forallImage operation) :=
  inverse_forall_adjunction operation

def implication {A : D ⥤ Type v} (antecedent consequent : StablePredicate A) : StablePredicate A where
  holds point := ∀ (future : D) (arrival : point.obj ⟶ future),
    antecedent.holds { obj := future, val := A.map arrival point.val } →
      consequent.holds { obj := future, val := A.map arrival point.val }
  closed {first second} step available := by
    intro future arrival holds
    have equality : A.map (step.hom ≫ arrival) first.val = A.map arrival second.val :=
      (A.map_comp_apply step.hom arrival first.val).trans (congrArg (A.map arrival) step.map_val)
    have truth := available future (step.hom ≫ arrival) (equality.symm ▸ holds)
    exact equality ▸ truth

theorem implication_adjunction {A : D ⥤ Type v}
    (first second third : StablePredicate A) :
    Included (conjunction first second) third ↔ Included first (implication second third) := by
  constructor
  · intro bound point available future arrival holds
    exact bound { obj := future, val := A.map arrival point.val }
      ⟨first.closed (Functor.Elements.homMk (F := A) arrival rfl) available, holds⟩
  · intro bound point available
    cases point; rename_i obj val
    have truth := bound { obj := obj, val := val } available.1 obj (𝟙 obj)
      ((A.map_id_apply obj val).symm ▸ available.2)
    exact (A.map_id_apply obj val) ▸ truth

theorem exists_frobenius {A : D ⥤ Type v} {B : D ⥤ Type w} (operation : NaturalHom A B)
    (first : StablePredicate A) (second : StablePredicate B) :
    existsImage operation (conjunction first (inverseImage operation second)) =
      conjunction (existsImage operation first) second := by
  apply StablePredicate.ext
  intro point
  cases point; rename_i obj val
  constructor
  · rintro ⟨argument, same, available, truth⟩
    refine ⟨⟨argument, same, available⟩, ?_⟩
    dsimp only at same
    exact same ▸ truth
  · rintro ⟨⟨argument, same, available⟩, truth⟩
    refine ⟨argument, same, available, ?_⟩
    change second.holds { obj := obj, val := operation.app obj argument }
    exact same.symm ▸ truth

theorem exists_pullback {A : D ⥤ Type v} {B : D ⥤ Type w} {C : D ⥤ Type z}
    (operation : NaturalHom A B) (change : NaturalHom C B) (predicate : StablePredicate A) :
    existsImage (pullbackSecond operation change) (inverseImage (pullbackFirst operation change) predicate) =
      inverseImage change (existsImage operation predicate) := by
  apply StablePredicate.ext
  intro point
  constructor
  · rintro ⟨receipt, same, truth⟩
    exact ⟨receipt.val.1, receipt.property.trans (congrArg (change.app point.1) same), truth⟩
  · rintro ⟨argument, same, truth⟩
    exact ⟨⟨(argument, point.2), same⟩, rfl, truth⟩

theorem forall_pullback {A : D ⥤ Type v} {B : D ⥤ Type w} {C : D ⥤ Type z}
    (operation : NaturalHom A B) (change : NaturalHom C B) (predicate : StablePredicate A) :
    forallImage (pullbackSecond operation change) (inverseImage (pullbackFirst operation change) predicate) =
      inverseImage change (forallImage operation predicate) := by
  apply StablePredicate.ext
  intro point
  constructor
  · intro available future arrival argument same
    exact available future arrival
      ⟨(argument, C.map arrival point.2), same.trans (change.naturality arrival point.2)⟩ rfl
  · intro available future arrival receipt same
    exact available future arrival receipt.val.1
      (receipt.property.trans ((congrArg (change.app future) same).trans
        (change.naturality arrival point.2).symm))

end Mettapedia.TypeTheory.ContextualPresheafExactness
