module

public import Mettapedia.CategoryTheory.Bekic
public import Mettapedia.TypeTheory.IndexedPolynomialAdjunction

/-!
# Separating public and helper indices in an indexed polynomial

Partition the indices of an ordinary mutual family into I and J. Each
child keeps its original index, including changes under binders. Freezing
the children in I as data gives a polynomial in J alone. Its least fixed
point is the parameterized helper family used by Bekić's lemma.

All actions here use the original extension, constructor and fold. The
result applies to the semantic polynomial of a declaration. Elaboration
of a particular language's declarations is a separate question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.Prod
open Mettapedia.CategoryTheory

universe u

variable {Base : Type u} {I J : Base → Type u}

section Single

variable (P : IndexedPolynomial.{u,u,u,u} Base I)

/-- Existing well-founded trees as the algebra of the family endofunctor. -/
def fixedAlgebra : Endofunctor.Algebra P.endofunctor where
  a := P.Fix
  str := fun _ _ => ↾(Fix.rollExtension P)

noncomputable def initialFixed : IsInitial P.fixedAlgebra :=
  IsInitial.ofUniqueHom (fun B => {
    f := fun b i => ↾(Fix.fold P (FreeAdjunction.pointwiseAlgebra P B).act b i)
    h := by
      funext b i
      apply ConcreteCategory.hom_ext
      intro z
      cases z
      rfl }) (by
        intro B f
        let hom : Algebra.Hom (Algebra.initial P) (FreeAdjunction.pointwiseAlgebra P B) := {
          toFun := fun b i => f.f b i
          commutes := fun b i z => (congrArg (fun g => g b i z) f.h).symm }
        apply Endofunctor.Algebra.ext
        funext b i
        apply ConcreteCategory.hom_ext
        exact Algebra.hom_eq_fold (FreeAdjunction.pointwiseAlgebra P B) hom b i)

end Single

namespace Mutual

abbrev Indices (I J : Base → Type u) (b : Base) := I b ⊕ J b
abbrev Pair (I J : Base → Type u) := Family Base I × Family Base J

def merge (X : Pair I J) : Family Base (Indices I J) :=
  fun b => Sum.elim (X.1 b) (X.2 b)

def mergeMap {X Y : Pair I J} (f : X ⟶ Y) : merge X ⟶ merge Y
  | b, .inl i => f.1 b i
  | b, .inr j => f.2 b j

def assemble (I J : Base → Type u) : Pair I J ⥤ Family Base (Indices I J) where
  obj := merge
  map := mergeMap
  map_id X := by funext b k; cases k <;> rfl
  map_comp f g := by funext b k; cases k <;> rfl

def split (X : Family Base (Indices I J)) : Pair I J :=
  (fun b i => X b (.inl i), fun b j => X b (.inr j))

def splitMap {X Y : Family Base (Indices I J)} (f : X ⟶ Y) : split X ⟶ split Y :=
  (fun b i => f b (.inl i)) ×ₘ (fun b j => f b (.inr j))

def separate (I J : Base → Type u) : Family Base (Indices I J) ⥤ Pair I J where
  obj := split
  map := splitMap
  map_id _ := rfl
  map_comp _ _ := rfl

def joinIso (X : Family Base (Indices I J)) : merge (split X) ≅ X where
  hom := fun b k => by cases k <;> exact 𝟙 _
  inv := fun b k => by cases k <;> exact 𝟙 _
  hom_inv_id := by funext b k; cases k <;> rfl
  inv_hom_id := by funext b k; cases k <;> rfl

variable (P : IndexedPolynomial.{u,u,u,u} Base (Indices I J))

/-- The projections act on one and the same polynomial. -/
abbrev system := assemble I J ⋙ P.endofunctor ⋙ separate I J
abbrev visible := system P ⋙ _root_.CategoryTheory.Prod.fst _ _
abbrev internal := system P ⋙ _root_.CategoryTheory.Prod.snd _ _

abbrev Simultaneous := Endofunctor.Algebra (Bekic.joint (visible P) (internal P))

/-- Partition the indices of an algebra, retaining both components of
every constructor-preserving map. -/
def partition : Endofunctor.Algebra P.endofunctor ⥤ Simultaneous P where
  obj A :=
    { a := split A.a
      str := splitMap (P.endofunctor.map (joinIso A.a).hom ≫ A.str) }
  map {A B} f := {
    f := splitMap f.f
    h := by
      have square : mergeMap (splitMap f.f) ≫ (joinIso B.a).hom = (joinIso A.a).hom ≫ f.f := by
        funext b k
        cases k <;> rfl
      have first :
          P.endofunctor.map (mergeMap (splitMap f.f)) ≫ P.endofunctor.map (joinIso B.a).hom ≫ B.str =
          (P.endofunctor.map (joinIso A.a).hom ≫ A.str) ≫ f.f := by
        erw [← P.endofunctor.map_comp_assoc, square, Functor.map_comp, Category.assoc, f.h,
          Category.assoc]
      exact congrArg (fun z => splitMap z) first }
  map_id _ := Endofunctor.Algebra.ext rfl
  map_comp _ _ := Endofunctor.Algebra.ext rfl

/-- Constructor action on the two subfamilies. -/
def mutualAlgebra : Simultaneous P := (partition P).obj P.fixedAlgebra

/-- Reassemble any algebra of the two projections over the sum of indices. -/
def combined (B : Simultaneous P) : Endofunctor.Algebra P.endofunctor where
  a := merge B.a
  str := (joinIso (P.Extension (merge B.a))).inv ≫ mergeMap B.str

/-- Reassembly is transparent on the two components. -/
theorem merge_split {X : Family Base (Indices I J)} {Y : Pair I J}
    (f : X ⟶ merge Y) :
    mergeMap (splitMap f) = (joinIso X).hom ≫ f := by
  funext b k
  cases k <;> rfl

theorem split_merge {X : Family Base (Indices I J)} {Y : Pair I J}
    (f : split X ⟶ Y) :
    splitMap ((joinIso X).inv ≫ mergeMap f) = f := rfl

/-- The same universal fold, with its source and target indices partitioned. -/
def splitHom (B : Simultaneous P) (m : P.fixedAlgebra ⟶ combined P B) :
    mutualAlgebra P ⟶ B where
  f := splitMap m.f
  h := by
    have first : P.endofunctor.map (mergeMap (splitMap m.f)) ≫ (combined P B).str =
        (P.endofunctor.map (joinIso P.Fix).hom ≫ P.fixedAlgebra.str) ≫ m.f := by
      erw [merge_split (X := P.Fix) (Y := B.a), Functor.map_comp, Category.assoc, m.h,
        Category.assoc]
      rfl
    exact congrArg (fun z => splitMap z) first

theorem split_injective {X Y : Family Base (Indices I J)} {f g : X ⟶ Y}
    (same : splitMap f = splitMap g) : f = g := by
  funext b k
  cases k with
  | inl i => exact congrArg (fun t => t.1 b i) same
  | inr j => exact congrArg (fun t => t.2 b j) same

def joinHom (B : Simultaneous P) (m : mutualAlgebra P ⟶ B) :
    P.fixedAlgebra ⟶ combined P B where
  f := (joinIso P.Fix).inv ≫ mergeMap m.f
  h := by
    have comm : P.endofunctor.map (mergeMap m.f) ≫ (combined P B).str =
        (P.endofunctor.map (joinIso P.Fix).hom ≫ P.fixedAlgebra.str) ≫ (joinIso P.Fix).inv ≫ mergeMap m.f :=
      split_injective m.h
    erw [Functor.map_comp, Category.assoc, comm, Category.assoc, ← P.endofunctor.map_comp_assoc,
      Iso.inv_hom_id, Functor.map_id, Category.id_comp]

noncomputable def initialMutual : IsInitial (mutualAlgebra P) :=
  IsInitial.ofUniqueHom (fun B => splitHom P B (P.initialFixed.to _)) (by
    intro B f
    rw [← P.initialFixed.hom_ext (joinHom P B f) (P.initialFixed.to (combined P B))]
    exact Endofunctor.Algebra.ext (split_merge f.f).symm)

section Partition

variable {α β : Type u} {U : α → Type u} {V : β → Type u}

/-- One recursive argument is either public data or a recursive helper.
The index determines the side. -/
def choose : (k : α ⊕ β) →
    (∀ i, k = .inl i → U i) → (∀ j, k = .inr j → V j) → Sum.elim U V k
  | .inl i, a, _ => a i rfl
  | .inr j, _, b => b j rfl

def atLeft {k : α ⊕ β} (x : Sum.elim U V k) {i : α} (e : k = .inl i) : U i := by
  subst k
  exact x

def atRight {k : α ⊕ β} (x : Sum.elim U V k) {j : β} (e : k = .inr j) : V j := by
  subst k
  exact x

theorem choose_project {k : α ⊕ β} (x : Sum.elim U V k) :
    choose k (fun _ e => atLeft x e) (fun _ e => atRight x e) = x := by
  cases k <;> rfl

theorem left_choose {k : α ⊕ β} (a : ∀ i, k = .inl i → U i) (b : ∀ j, k = .inr j → V j)
    {i : α} (e : k = .inl i) : atLeft (choose k a b) e = a i e := by
  subst k
  rfl

theorem right_choose {k : α ⊕ β} (a : ∀ i, k = .inl i → U i) (b : ∀ j, k = .inr j → V j)
    {j : β} (e : k = .inr j) : atRight (choose k a b) e = b j e := by
  subst k
  rfl

end Partition

/-- Only the helper children are recursive in this polynomial. Every
public child is retained as a field of the shape, at its own index. -/
def freeze (X : Family Base I) : IndexedPolynomial.{u,u,u,u} Base J where
  Shape b j := Σ s : P.Shape b (.inr j),
    ∀ p : P.Position s, ∀ i, P.next s p = .inl i → X b i
  Position z := Σ j, {p : P.Position z.1 // P.next z.1 p = .inr j}
  next _ q := q.1

variable (X : Family Base I)

/-- Separate the two kinds of children without comparing or numbering positions. -/
def separateLayer {Y : Family Base J} {b : Base} {j : J b}
    (z : P.Extension (merge (X,Y)) b (.inr j)) : (freeze P X).Extension Y b j :=
  ⟨⟨z.1,fun p _ e => atLeft (U := X b) (V := Y b) (z.2 p) e⟩,
    fun q => atRight (U := X b) (V := Y b) (z.2 q.2.val) q.2.property⟩

def joinLayer {Y : Family Base J} {b : Base} {j : J b}
    (z : (freeze P X).Extension Y b j) : P.Extension (merge (X,Y)) b (.inr j) :=
  ⟨z.1.1,fun p => choose (U := X b) (V := Y b) (P.next z.1.1 p)
    (z.1.2 p) (fun l e => z.2 ⟨l,p,e⟩)⟩

theorem join_separate {Y : Family Base J} {b : Base} {j : J b}
    (z : P.Extension (merge (X,Y)) b (.inr j)) : joinLayer P X (separateLayer P X z) = z := by
  rcases z with ⟨s,t⟩
  exact congrArg (Sigma.mk s) (funext fun p =>
    choose_project (U := X b) (V := Y b) (k := P.next s p) (t p))

theorem separate_join {Y : Family Base J} {b : Base} {j : J b}
    (z : (freeze P X).Extension Y b j) : separateLayer P X (joinLayer P X z) = z := by
  rcases z with ⟨⟨s,f⟩,g⟩
  refine congrArg₂ (fun l (r : (q : Σ j, {p : P.Position s // P.next s p = .inr j}) → Y b q.1) =>
    (⟨⟨s,l⟩,r⟩ : (freeze P X).Extension Y b j)) ?_ ?_
  · funext p i e
    exact left_choose (f p) (fun l eq => g ⟨l,p,eq⟩) e
  · funext q
    exact right_choose (f q.2.val) (fun l eq => g ⟨l,q.2.val,eq⟩) q.2.property

/-- At each parameter the original helper functor is polynomial. -/
def layerIso (Y : Family Base J) :
    (Bekic.fibre (internal P) X).obj Y ≅ (freeze P X).endofunctor.obj Y where
  hom := fun _ _ => ↾(separateLayer P X)
  inv := fun _ _ => ↾(joinLayer P X)
  hom_inv_id := by
    funext b j
    apply ConcreteCategory.hom_ext
    intro z
    exact join_separate P X z
  inv_hom_id := by
    funext b j
    apply ConcreteCategory.hom_ext
    intro z
    exact separate_join P X z

private theorem map_left {Y Z : Family Base J} (f : Y ⟶ Z)
    {b : Base} {k : Indices I J b} (v : merge (X,Y) b k) {i : I b} (e : k = .inl i) :
    atLeft (U := X b) (V := Z b) (mergeMap (𝟙 X ×ₘ f) b k v) e =
      atLeft (U := X b) (V := Y b) v e := by
  subst k
  rfl

private theorem map_right {Y Z : Family Base J} (f : Y ⟶ Z)
    {b : Base} {k : Indices I J b} (v : merge (X,Y) b k) {j : J b} (e : k = .inr j) :
    atRight (U := X b) (V := Z b) (mergeMap (𝟙 X ×ₘ f) b k v) e =
      f b j (atRight (U := X b) (V := Y b) v e) := by
  subst k
  rfl

def helperPolynomialIso : Bekic.fibre (internal P) X ≅ (freeze P X).endofunctor :=
  NatIso.ofComponents (layerIso P X) (by
    intro Y Z f
    funext b j
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨s,t⟩ := (z : P.Extension (merge (X,Y)) b (.inr j))
    refine congrArg₂ (fun l (r : (q : Σ j, {p : P.Position s // P.next s p = .inr j}) → Z b q.1) =>
      (⟨⟨s,l⟩,r⟩ : (freeze P X).Extension Z b j)) ?_ ?_
    · funext p i e
      exact map_left X f (t p) e
    · funext q
      exact map_right X f (t q.2.val) q.2.property)

noncomputable section

/-- All the hidden families can themselves be mutually recursive. -/
def helperAlgebra : Endofunctor.Algebra (Bekic.fibre (internal P) X) :=
  (Endofunctor.Algebra.equivOfNatIso (helperPolynomialIso P X).symm).functor.obj
    (freeze P X).fixedAlgebra

def initialHelper : IsInitial (helperAlgebra P X) := by
  let e := Endofunctor.Algebra.equivOfNatIso (helperPolynomialIso P X).symm
  let h := (freeze P X).initialFixed
  exact IsInitial.ofUniqueHom (fun B => (e.toAdjunction.homEquiv _ B).symm (h.to _))
    (by intro B f; apply (e.toAdjunction.homEquiv _ B).injective; exact h.hom_ext _ _)

/-- The nested public endofunctor of an arbitrary indexed mutual block. -/
abbrev nested := Bekic.nested (visible P) (internal P) (helperAlgebra P) (initialHelper P)

/-- Its carrier consists of exactly the public trees in the ordinary block. -/
def nestedAlgebra : Endofunctor.Algebra (nested P) :=
  (Bekic.collapse (visible P) (internal P) (helperAlgebra P) (initialHelper P)).obj
    (mutualAlgebra P)

/-- Nested recursion has the ordinary public family as its initial algebra. -/
def initialNested : IsInitial (nestedAlgebra P) :=
  Bekic.collapseInitial _ _ _ (initialHelper P) (initialMutual P)

/-- Eliminate an arbitrary family of helper methods inside each public
constructor method. -/
def restrictAlgebra : Endofunctor.Algebra P.endofunctor ⥤ Endofunctor.Algebra (nested P) :=
  partition P ⋙ Bekic.collapse (visible P) (internal P) (helperAlgebra P) (initialHelper P)

/-- Every ordinary mutual fold on a public tree is the nested fold whose
method interprets helper children using the original helper methods. -/
theorem restrict_fold (B : Endofunctor.Algebra P.endofunctor) (b : Base) (i : I b)
    (x : P.Fix b (.inl i)) :
    ((initialNested P).to ((restrictAlgebra P).obj B)).f b i x =
      Fix.fold P (FreeAdjunction.pointwiseAlgebra P B).act b (.inl i) x := by
  let m := (restrictAlgebra P).map (P.initialFixed.to B)
  exact congrArg (fun h : nestedAlgebra P ⟶ (restrictAlgebra P).obj B => h.f b i x)
    ((initialNested P).hom_ext _ m)

/-- The helper type at each public family is the initial solution obtained
by freezing public children, with a proof that constructors commute. -/
def restoration :
    helperAlgebra P (mutualAlgebra P).a.1 ≅ Bekic.auxiliary (visible P) (internal P) (mutualAlgebra P) :=
  Bekic.helperIso (visible P) (internal P) (helperAlgebra P) (initialHelper P)
    (B := mutualAlgebra P) (initialMutual P)

/-- The independent helper construction with children labelled by public
trees is isomorphic to the entire helper part of the mutual fixed point. -/
def helperEquiv (b : Base) (j : J b) :
    (freeze P (split P.Fix).1).Fix b j ≃ P.Fix b (.inr j) where
  toFun := (restoration P).hom.f b j
  invFun := (restoration P).inv.f b j
  left_inv x := congrArg (fun m : helperAlgebra P (mutualAlgebra P).a.1 ⟶
    helperAlgebra P (mutualAlgebra P).a.1 => m.f b j x) (restoration P).hom_inv_id
  right_inv y := congrArg (fun m : Bekic.auxiliary (visible P) (internal P) (mutualAlgebra P) ⟶
    Bekic.auxiliary (visible P) (internal P) (mutualAlgebra P) => m.f b j y) (restoration P).inv_hom_id

end

end Mutual

end Mettapedia.TypeTheory.IndexedPolynomial
