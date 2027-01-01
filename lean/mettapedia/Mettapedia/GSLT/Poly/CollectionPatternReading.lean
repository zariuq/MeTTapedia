module

public import Mettapedia.GSLT.Poly.CollectionPatternClasses
public import Mettapedia.TypeTheory.IndexedPolynomialInitialEmbedding

/-!
# The indexed collection congruence is equality under all folds

Consider an indexed polynomial with a finite ordered list of fields at
each constructor. A field supplies one child or a collection of children
at its specified index. The presentation records the enclosing telescope
and a distinct variable index or constructor label at each result index.
All collection fields use one chosen quotient of lists, for example bags
or finite sets.

The ordered and quotient algebras print into the existing pattern syntax
and its congruence classes. The quotient algebra has injective constructors.
Consequently the fold quotient and the syntactic quotient agree throughout
the family, including at changed indices under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial.Patterns

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.Prod
open Mettapedia.TypeTheory
open IndexedPolynomial (Family)
open IndexedPolynomial.InitialEmbedding (Embeds Preserves)
open IndexedPolynomial.ListExpansion
open IndexedPolynomial.Mutual (merge mergeMap)
open Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionIndexed CollectionIndexedEquiv CollectionLanguage

noncomputable section

variable {Base : Type} {I : Base → Type}
  {P : IndexedPolynomial.{0,0,0,0} Base I}

structure Layout (P : IndexedPolynomial.{0,0,0,0} Base I) where
  head : ∀ {b i}, P.Shape b i → Nat ⊕ String
  unique : ∀ b i, Function.Injective (head (b := b) (i := i))
  order : ∀ {b i} (s : P.Shape b i), List (P.Position s)
  once : ∀ {b i} (s : P.Shape b i), (order s).Nodup
  complete : ∀ {b i} (s : P.Shape b i) (j : P.Position s), j ∈ order s
  binders : ∀ {b i} (s : P.Shape b i), P.Position s → List String
  variable_empty : ∀ {b i} (s : P.Shape b i) n, head s = .inl n → IsEmpty (P.Position s)

def assemble : Nat ⊕ String → List Pattern → Pattern
  | .inl n, _ => .bvar n
  | .inr label, slots => .apply label slots

private theorem recoverHead {h k : Nat ⊕ String} {xs ys : List Pattern}
    (rel : PatternCong (assemble h xs) (assemble k ys)) : h = k := by
  cases h <;> cases k
  · exact congrArg Sum.inl (var_iff.mp rel)
  · cases patternCong_bvarIndex rel
  · cases patternCong_bvarIndex rel
  · exact congrArg Sum.inr (apply_iff.mp rel).1

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial) (kind : CollType)

include e in
/-- A list presentation has at most one element over an empty alphabet.
The nonempty case follows by applying a left inverse. -/
theorem map_injective {X Y : Type} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (fun xs : M X => f <$> xs) := by
  intro xs ys h
  by_cases some : Nonempty X
  · let _ := some
    change (f <$> xs) = (f <$> ys) at h
    have left (t : M X) : Function.invFun f <$> (f <$> t) = t := by
      rw [← QPF.comp_map, show Function.invFun f ∘ f = id from funext (Function.leftInverse_invFun hf),
        QPF.id_map]
    rw [← left xs,← left ys,h]
  · have empty (zs : List X) : zs = [] := by
      cases zs with
      | nil => rfl
      | cons z _ => exact (some ⟨z⟩).elim
    obtain ⟨a,rfl⟩ := collect_onto M e xs
    obtain ⟨b,rfl⟩ := collect_onto M e ys
    rw [empty a,empty b]

include e in
theorem preserves (P : IndexedPolynomial.{0,0,0,0} Base I) (field : Fields P) :
    Preserves (fields M P field) := by
  intro X Y f hf b i
  have merged : Embeds (mergeMap (f ×ₘ (CollectionInitial.pointwise M I).map f)) := by
    intro b k
    cases k with
    | inl j => exact hf b j
    | inr j => exact map_injective M e (hf b j)
  exact IndexedPolynomial.InitialEmbedding.polynomial (block P field) _ merged b (.inl i)

abbrev Constant (I : Base → Type) (X : Type) : Family Base I := fun _ _ => X
abbrev Plain (I : Base → Type) := Constant I Pattern
abbrev Classes (I : Base → Type) := Constant I Class

def project (I : Base → Type) : Plain I ⟶ Classes I := fun _ _ => ↾ofPattern

abbrev Parsed (I : Base → Type) (b : Base) (i : I b) (flag : Bool) :=
  merge (Classes I,(CollectionInitial.pointwise M I).obj (Classes I)) b (if flag then .inr i else .inl i)

def plainField (b : Base) (i : I b) (flag : Bool) : Payload (Plain I) b i flag → Pattern := by
  cases flag
  · exact id
  · exact fun xs => .collection kind xs none

def classField (b : Base) (i : I b) (flag : Bool) : Parsed M I b i flag → Pattern := by
  cases flag
  · exact showClass
  · exact print M e kind

theorem field_injective (rep : Represents M e kind) (b : Base) (i : I b) (flag : Bool) :
    Function.Injective (ofPattern ∘ classField M e kind b i flag) := by
  cases flag
  · intro x y h
    exact (showClass_eq x).symm.trans (h.trans (showClass_eq y))
  · exact print_injective M e kind rep

theorem field_commutes (rep : Represents M e kind) (b : Base) (i : I b) (flag : Bool)
    (x : Payload (Plain I) b i flag) :
    ofPattern (classField M e kind b i flag
      (mergeMap (project I ×ₘ (CollectionInitial.pointwise M I).map (project I)) b (if flag then .inr i else .inl i)
        (mergeMap (𝟙 (Plain I) ×ₘ readLists M e (Plain I)) b (if flag then .inr i else .inl i) x))) =
      ofPattern (plainField kind b i flag x) := by
  cases flag
  · exact showClass_eq _
  · change ofPattern (print M e kind (ofPattern <$> collect M e (x : List Pattern))) =
      ofPattern (.collection kind x none)
    exact (congrArg (fun z => ofPattern (print M e kind z)) (collect_map M e ofPattern x).symm).trans
      (print_eq M e kind rep x)

namespace Layout

variable (D : Layout P) (field : Fields P)

def display {b i} (s : P.Shape b i) (x : P.Position s → Pattern) : Pattern :=
  assemble (D.head s) ((D.order s).map fun p => BindingLanguage.wrapBinders (D.binders s p) (x p))

theorem display_iff {b i} (s : P.Shape b i) (x y : P.Position s → Pattern) :
    PatternCong (D.display s x) (D.display s y) ↔ ∀ p, ofPattern (x p) = ofPattern (y p) := by
  unfold display
  cases head : D.head s with
  | inl n =>
    have empty := D.variable_empty s n head
    exact ⟨fun _ p => (empty.false p).elim,fun _ => .refl _⟩
  | inr label =>
    rw [assemble,assemble,apply_iff, and_iff_right rfl,List.map_map,List.map_map,List.map_inj_left]
    exact ⟨fun h p => same.mpr ((wrapped_iff _).mp (same.mp (h p (D.complete _ p)))),
      fun h p _ => same.mpr ((wrapped_iff _).mpr (same.mp (h p)))⟩

def raw : Endofunctor.Algebra (nested P field) where
  a := Plain I
  str := fun b i => ↾(fun z => D.display z.1 fun p =>
    plainField kind b (P.next z.1 p) (field b i z.1 p) (z.2 p))

def classes : Endofunctor.Algebra (fields M P field) where
  a := Classes I
  str := fun b i => ↾(fun z => ofPattern (D.display z.1 fun p =>
    classField M e kind b (P.next z.1 p) (field b i z.1 p) (z.2 p)))

theorem constructors (rep : Represents M e kind) :
    Embeds (D.classes M e kind field).str := by
  intro b i x y h
  obtain ⟨s,u⟩ := x
  obtain ⟨t,v⟩ := y
  have rel := same.mp h
  have tag : D.head s = D.head t := recoverHead rel
  have equal := D.unique b i tag
  subst t
  apply congrArg (Sigma.mk s)
  funext p
  exact field_injective M e kind rep b (P.next s p) (field b i s p)
    ((D.display_iff s _ _).mp rel p)

def quotientHom (rep : Represents M e kind) :
    D.raw kind field ⟶
      (Endofunctor.Algebra.functorOfNatTrans (comparison M e P field)).obj
        (D.classes M e kind field) where
  f := project I
  h := by
    change (nested P field).map (project I) ≫ (comparison M e P field).app _ ≫
      (D.classes M e kind field).str = _
    erw [← Category.assoc, (comparison M e P field).naturality, Category.assoc]
    funext b i
    apply ConcreteCategory.hom_ext
    intro z
    apply same.mpr
    apply (D.display_iff z.1 _ _).mpr
    intro p
    exact field_commutes M e kind rep b (P.next z.1 p) (field b i z.1 p) (z.2 p)

/-- The ordered syntax prior to quotienting, read by an ordinary fold. -/
def render : Public P field ⟶ Plain I :=
  ((initialNested P field).to (D.raw kind field)).f

theorem render_commutes (rep : Represents M e kind) :
    D.render kind field ≫ project I =
      read M e P field ≫ ((initial M e P field).to (D.classes M e kind field)).f := by
  let R := Endofunctor.Algebra.functorOfNatTrans (comparison M e P field)
  let A := D.classes M e kind field
  let π := IndexedPolynomial.FamilyQuotient.projection (initialNested P field)
    (comparison M e P field) (covers M e P field)
  exact congrArg (fun h : nestedAlgebra P field ⟶ R.obj A => h.f)
    ((initialNested P field).hom_ext
      ((initialNested P field).to (D.raw kind field) ≫ D.quotientHom M e kind field rep)
      (π ≫ R.map ((initial M e P field).to A)))

/-- The existing syntactic congruence identifies exactly the pairs
identified by all folds of the indexed quotient signature. -/
theorem agrees (rep : Represents M e kind) (b : Base) (i : I b)
    (x y : Public P field b i) :
    PatternCong (D.render kind field b i x) (D.render kind field b i y) ↔
      read M e P field b i x = read M e P field b i y := by
  let B := D.classes M e kind field
  let f := (initial M e P field).to B
  have eq (z : Public P field b i) :
      ofPattern (D.render kind field b i z) = f.f b i (read M e P field b i z) :=
    congrArg (fun m => m b i z) (D.render_commutes M e kind field rep)
  rw [← same,eq,eq]
  exact (IndexedPolynomial.InitialEmbedding.injective (initial M e P field)
    (preserves M e _ _) f (D.constructors M e kind field rep) b i).eq_iff

/-- Syntactic equality on the same ordered public trees, at any index. -/
def syntaxSetoid (b : Base) (i : I b) : Setoid (Public P field b i) :=
  Setoid.comap (D.render kind field b i) congruence

def syntaxEquiv (rep : Represents M e kind) (b : Base) (i : I b) :
    Quotient (D.syntaxSetoid kind field b i) ≃ (model M e P field).a b i :=
  Equiv.ofBijective (Quotient.lift (fun x => read M e P field b i x)
    (fun x y => (D.agrees M e kind field rep b i x y).mp)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        exact fun h => Quotient.sound ((D.agrees M e kind field rep b i _ _).mpr h)
      · intro y
        obtain ⟨x,h⟩ := read_onto M e P field b i y
        exact ⟨Quotient.mk _ x,h⟩)

theorem fold_iff (rep : Represents M e kind) (b : Base) (i : I b)
    (x y : Public P field b i) :
    PatternCong (D.render kind field b i x) (D.render kind field b i y) ↔
      ∀ B : Endofunctor.Algebra (fields M P field),
        IndexedPolynomial.FamilyQuotient.fold (initialNested P field) (comparison M e P field) B b i x =
        IndexedPolynomial.FamilyQuotient.fold (initialNested P field) (comparison M e P field) B b i y :=
  (D.agrees M e kind field rep b i x y).trans (read_iff M e P field b i x y)

/-- To compare an authored grammar, it suffices to check its ordinary
unquotiented reading. All permutation and duplicate laws then follow. -/
def closedEquiv (rep : Represents M e kind) (b : Base) (i : I b)
    {language : LanguageDef.Source} {sort : String}
    (fragment : ∀ rule ∈ language.terms, FragmentRule rule)
    (labels : (language.terms.map (·.label)).Nodup) (bare : UniqueBare language)
    (objects : Public P field b i → ClosedObject language sort)
    (prints : ∀ x, (objects x).1 = D.render kind field b i x)
    (onto : Function.Surjective objects) :
    (model M e P field).a b i ≃ Quotient (treeSetoid (language := language) sort) := by
  let R := D.syntaxSetoid kind field b i
  have congr (x y : Public P field b i) :
      R.r x y ↔ (patternSetoid (language := language) sort).r (objects x) (objects y) := by
    change _ ↔ PatternCong (objects x).1 (objects y).1
    rw [prints,prints]
    rfl
  let f : Quotient R → Quotient (patternSetoid (language := language) sort) :=
    Quotient.map objects (fun {x y} => (congr x y).mp)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact fun h => Quotient.sound ((congr _ _).mpr (Quotient.exact h))
    · intro y
      obtain ⟨p,rfl⟩ := Quotient.exists_rep y
      obtain ⟨x,rfl⟩ := onto p
      exact ⟨Quotient.mk R x,rfl⟩
  exact ((D.syntaxEquiv M e kind field rep b i).symm.trans (Equiv.ofBijective f bij)).trans
    (collectionQuotientEquiv fragment labels bare sort).symm

end Layout
end
end Mettapedia.GSLT.Poly.CollectionInitial.Patterns
