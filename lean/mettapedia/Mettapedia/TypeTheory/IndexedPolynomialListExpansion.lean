module

public import Mettapedia.TypeTheory.IndexedPolynomialBekic
public import Mettapedia.TypeTheory.IndexedContainer

/-!
# List fields as an ordinary mutual block

Given an indexed polynomial and a choice of list-valued fields, generate
the ordinary mutual polynomial with a helper list family. A cons cell has
two recursive positions in this block, one public and one auxiliary.
After solving the helper equation its elements have the public index
chosen by the original field. That index need not be the parent's index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial.ListExpansion

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.Prod
open Mettapedia.CategoryTheory
open Mutual

universe u

variable {Base : Type u} {I : Base → Type u}
  (P : IndexedPolynomial.{u,u,u,u} Base I)

/-- Mark the list fields among the recursive fields of each constructor. -/
abbrev Fields := ∀ b i, (s : P.Shape b i) → P.Position s → Bool

variable (field : Fields P)

inductive Tag : Type u where
  | nil
  | cons

inductive Slot : Tag.{u} → Type u where
  | head : Slot .cons
  | tail : Slot .cons

def block : IndexedPolynomial.{u,u,u,u} Base (Indices I I) where
  Shape b := Sum.elim (P.Shape b) (fun _ => Tag)
  Position {_ k} := match k with
    | .inl _ => fun s => P.Position s
    | .inr _ => fun s => Slot s
  next {b k} := match k with
    | .inl i => fun s p => if field b i s p then .inr (P.next s p) else .inl (P.next s p)
    | .inr i => fun _ p => match p with
      | .head => .inl i
      | .tail => .inr i

abbrev G := internal (block P field)
abbrev F := visible (block P field)

variable (X : Family Base I)

abbrev Lists (X : Family Base I) : Family Base I := fun b i => List (X b i)

abbrev Layer (Y : Family Base I) (b : Base) (i : I b) :=
  ((G P field).obj (X,Y)) b i

def nil {Y : Family Base I} {b : Base} {i : I b} : Layer P field X Y b i :=
  ⟨Tag.nil,fun p => nomatch (p : Slot .nil)⟩

def cons {Y : Family Base I} {b : Base} {i : I b}
    (x : X b i) (xs : Y b i) : Layer P field X Y b i :=
  ⟨Tag.cons,fun p => match (p : Slot .cons) with
    | .head => x
    | .tail => xs⟩

/-- Eliminate a layer using the two concrete constructors, retaining both
positions of a cons cell. -/
theorem casesLayer {Y : Family Base I} {b : Base} {i : I b}
    {Q : Layer P field X Y b i → Prop} (z : Layer P field X Y b i)
    (base : Q (nil P field X)) (step : ∀ x xs, Q (cons P field X x xs)) : Q z := by
  change (Σ s : Tag, (p : Slot s) → _) at z
  rcases z with ⟨s,t⟩
  cases s with
  | nil =>
    suffices (⟨Tag.nil,t⟩ : Layer P field X Y b i) = nil P field X by exact (congrArg Q this).mpr base
    exact congrArg (Sigma.mk Tag.nil) (funext fun p => nomatch (p : Slot .nil))
  | cons =>
    suffices (⟨Tag.cons,t⟩ : Layer P field X Y b i) = cons P field X (t .head) (t .tail) by
      exact (congrArg Q this).mpr (step _ _)
    apply congrArg (Sigma.mk Tag.cons)
    funext p
    cases p <;> rfl

def build {b : Base} {i : I b} (z : Layer P field X (Lists X) b i) : List (X b i) :=
  match z with
  | ⟨.nil,_⟩ => []
  | ⟨.cons,t⟩ => t .head :: t .tail

/-- Action on the only two kinds of helper layer. -/
theorem map_nil {X X' Y Y' : Family Base I} (f : X ⟶ X') (g : Y ⟶ Y') (b : Base) (i : I b) :
    (G P field).map (f ×ₘ g) b i (nil P field X) = nil P field X' :=
  congrArg (Sigma.mk Tag.nil) (funext fun p => nomatch (p : Slot .nil))

theorem map_cons {X X' Y Y' : Family Base I} (f : X ⟶ X') (g : Y ⟶ Y') (b : Base) (i : I b)
    (x : X b i) (xs : Y b i) :
    (G P field).map (f ×ₘ g) b i (cons P field X x xs) =
      cons P field X' (f b i x) (g b i xs) := by
  apply congrArg (Sigma.mk Tag.cons)
  funext p
  cases p <;> rfl

def listAlgebra : Endofunctor.Algebra (Bekic.fibre (G P field) X) where
  a := Lists X
  str := fun _ _ => ↾(build P field X)

variable (B : Endofunctor.Algebra (Bekic.fibre (G P field) X))

def foldList (b : Base) (i : I b) : List (X b i) → B.a b i
  | [] => B.str b i (nil P field X)
  | x :: xs => B.str b i (cons P field X x (foldList b i xs))

def foldHom : listAlgebra P field X ⟶ B where
  f := fun b i => ↾(foldList P field X B b i)
  h := by
    funext b i
    apply ConcreteCategory.hom_ext
    intro z
    let recursor : Lists X ⟶ B.a := fun b i => ↾(foldList P field X B b i)
    change B.str b i ((G P field).map (𝟙 X ×ₘ recursor) b i z) =
      foldList P field X B b i (build P field X z)
    refine casesLayer P field X (Y := Lists X) (b := b) (i := i) (Q := fun w =>
      B.str b i ((G P field).map (𝟙 X ×ₘ recursor) b i w) =
        foldList P field X B b i (build P field X w)) z ?_ ?_
    · erw [map_nil]
      rfl
    · intro x xs
      erw [map_cons]
      rfl

def listInitial : IsInitial (listAlgebra P field X) :=
  IsInitial.ofUniqueHom (foldHom P field X) (by
    intro B f
    apply Endofunctor.Algebra.ext
    funext b i
    apply ConcreteCategory.hom_ext
    intro xs
    change List (X b i) at xs
    change f.f b i xs = foldList P field X B b i xs
    have act (z : Layer P field X (Lists X) b i) :
        B.str b i ((G P field).map (𝟙 X ×ₘ f.f) b i z) = f.f b i (build P field X z) :=
      congrArg (fun m => m b i z) f.h
    induction xs with
    | nil =>
      have h := act (nil P field X)
      erw [map_nil] at h
      exact h.symm
    | cons x xs ih =>
      have h := act (cons P field X x xs)
      erw [map_cons, ih] at h
      exact h.symm)


/-- A helper fold induced by a change of public family is the original
list map at every index. -/
def listsMap {X Y : Family Base I} (f : X ⟶ Y) : Lists X ⟶ Lists Y :=
  fun b i => ↾(List.map (f b i))

theorem helper_map {X Y : Family Base I} (f : X ⟶ Y) :
    (Bekic.helper (G P field) (listAlgebra P field) (listInitial P field)).map f = listsMap f := by
  symm
  apply Bekic.fold_unique (G P field) (listAlgebra P field) (listInitial P field)
  funext b i
  apply ConcreteCategory.hom_ext
  intro z
  refine casesLayer P field X (Y := Lists X) (b := b) (i := i) (Q := fun w =>
    build P field Y ((G P field).map (f ×ₘ listsMap f) b i w) =
      (build P field X w).map (f b i)) z ?_ ?_
  · erw [map_nil]
    rfl
  · intro x xs
    erw [map_cons]
    rfl

abbrev Public := (split (block P field).Fix).1
abbrev Auxiliary := (split (block P field).Fix).2

noncomputable section

/-- Public constructor arguments either remain single or become a list,
according to the selected field, at their prescribed child index. -/
abbrev nested := Bekic.nested (F P field) (G P field) (listAlgebra P field) (listInitial P field)

def nestedAlgebra : Endofunctor.Algebra (nested P field) :=
  (Bekic.collapse (F P field) (G P field) (listAlgebra P field) (listInitial P field)).obj
    (mutualAlgebra (block P field))

def initialNested : IsInitial (nestedAlgebra P field) :=
  Bekic.collapseInitial (F P field) (G P field) (listAlgebra P field) (listInitial P field)
    (initialMutual (block P field))

def auxiliaryAlgebra := Bekic.auxiliary (F P field) (G P field) (mutualAlgebra (block P field))

def listIso :
    listAlgebra P field (Public P field) ≅ auxiliaryAlgebra P field :=
  Bekic.helperIso (F P field) (G P field) (listAlgebra P field) (listInitial P field)
    (B := mutualAlgebra (block P field)) (initialMutual (block P field))

def pack (b : Base) (i : I b) : List (Public P field b i) ≃ Auxiliary P field b i where
  toFun := (listIso P field).hom.f b i
  invFun := (listIso P field).inv.f b i
  left_inv x := congrArg (fun m : listAlgebra P field (Public P field) ⟶
    listAlgebra P field (Public P field) => m.f b i x) (listIso P field).hom_inv_id
  right_inv y := congrArg (fun m : auxiliaryAlgebra P field ⟶
    auxiliaryAlgebra P field => m.f b i y) (listIso P field).inv_hom_id

/-- A helper contains exactly a length and one public child per position.
The representation keeps order, repeated children and the child index. -/
def listView (b : Base) (i : I b) :
    Auxiliary P field b i ≃ IndexedContainer.Examples.list.Extension (Public P field b i) () :=
  (pack P field b i).symm.trans (IndexedContainer.Examples.listExtensionEquiv _)

theorem pack_nil (b : Base) (i : I b) :
    pack P field b i [] =
      (auxiliaryAlgebra P field).str b i (nil P field (Public P field)) := by
  let g := (listIso P field).hom
  have act := congrArg (fun m => m b i (nil P field (Public P field) (Y := Lists (Public P field))))
    g.h
  change (auxiliaryAlgebra P field).str b i
      ((G P field).map (𝟙 (Public P field) ×ₘ g.f) b i (nil P field (Public P field))) =
        pack P field b i [] at act
  erw [map_nil] at act
  exact act.symm

theorem pack_cons (b : Base) (i : I b) (x : Public P field b i) (xs : List (Public P field b i)) :
    pack P field b i (x :: xs) =
      (auxiliaryAlgebra P field).str b i (cons P field (Public P field) x (pack P field b i xs)) := by
  let g := (listIso P field).hom
  have act := congrArg (fun m => m b i (cons P field (Public P field)
      (Y := Lists (Public P field)) x xs)) g.h
  change (auxiliaryAlgebra P field).str b i
      ((G P field).map (𝟙 (Public P field) ×ₘ g.f) b i (cons P field (Public P field) x xs)) =
        pack P field b i (x :: xs) at act
  erw [map_cons] at act
  exact act.symm

/-- A direct field has one position. A list field has the positions of
the existing list container, in their original order. -/
def container : Bool → IndexedContainer.{0,0,0} Unit
  | false => ⟨fun _ => Unit, fun _ => Unit⟩
  | true => IndexedContainer.Examples.list

/-- Compose each selected field with the list container. There is one
shape per collection of field lengths. A recursive position consists of
an original field and a position within it. -/
def composite : IndexedPolynomial.{u,u,u,u} Base I where
  Shape b i := Σ s : P.Shape b i, (p : P.Position s) → (container (field b i s p)).Shape ()
  Position {b i} z := Σ p : P.Position z.1, (container (field b i z.1 p)).Position (z.2 p)
  next z q := P.next z.1 q.1

abbrev Payload (b : Base) (i : I b) (flag : Bool) :=
  merge (X, Lists X) b (if flag then .inr i else .inl i)

def toPayload (b : Base) (i : I b) (flag : Bool) :
    (container flag).Extension (X b i) () ≃ Payload X b i flag := by
  cases flag with
  | false =>
    exact { toFun := fun p => p.2 ()
            invFun := fun a => ⟨(),fun _ => a⟩
            left_inv := fun ⟨(),_⟩ => rfl
            right_inv := fun _ => rfl }
  | true => exact (IndexedContainer.Examples.listExtensionEquiv _).symm

theorem payload_map {X Y : Family Base I} (f : X ⟶ Y)
    (b : Base) (i : I b) (flag : Bool) (x : (container flag).Extension (X b i) ()) :
    toPayload Y b i flag ((container flag).map (f b i) x) =
    mergeMap (f ×ₘ listsMap f) b (if flag then .inr i else .inl i) (toPayload X b i flag x) := by
  cases flag with
  | false => rfl
  | true =>
    obtain ⟨n,t⟩ := x
    change List.ofFn ((f b i) ∘ t) = List.map (f b i) (List.ofFn t)
    exact List.map_ofFn.symm

/-- Distribute the positions of the composite into their original fields. -/
def unpack {b : Base} {i : I b} (z : (composite P field).Extension X b i) :
    (nested P field).obj X b i :=
  ⟨z.1.1,fun p => toPayload X b (P.next z.1.1 p) (field b i z.1.1 p)
    ⟨z.1.2 p,fun k => z.2 ⟨p,k⟩⟩⟩

def regroup {b : Base} {i : I b} (z : (nested P field).obj X b i) :
    (composite P field).Extension X b i :=
  let slots := fun p =>
    (toPayload X b (P.next z.1 p) (field b i z.1 p)).symm (z.2 p)
  ⟨⟨z.1,fun p => (slots p).1⟩,fun q => (slots q.1).2 q.2⟩

def fieldEquiv (b : Base) (i : I b) :
    (composite P field).Extension X b i ≃ (nested P field).obj X b i where
  toFun := unpack P field X
  invFun := regroup P field X
  left_inv := by
    rintro ⟨⟨s,w⟩,k⟩
    let bundle (v : ∀ p : P.Position s,
        (container (field b i s p)).Extension (X b (P.next s p)) ()) :
        (composite P field).Extension X b i :=
      ⟨⟨s,fun p => (v p).1⟩, fun q => (v q.1).2 q.2⟩
    exact congrArg bundle (funext fun p =>
      (toPayload X b (P.next s p) (field b i s p)).left_inv ⟨w p,fun q => k ⟨p,q⟩⟩)
  right_inv := by
    rintro ⟨s,k⟩
    exact congrArg (Sigma.mk s) (funext fun p =>
      (toPayload X b (P.next s p) (field b i s p)).right_inv (k p))

def compositeIso : (composite P field).endofunctor ≅ nested P field :=
  NatIso.ofComponents (fun Y => {
      hom := fun b i => ↾(fieldEquiv P field Y b i)
      inv := fun b i => ↾(fieldEquiv P field Y b i).symm
      hom_inv_id := by
        funext b i
        apply ConcreteCategory.hom_ext
        exact (fieldEquiv P field Y b i).left_inv
      inv_hom_id := by
        funext b i
        apply ConcreteCategory.hom_ext
        exact (fieldEquiv P field Y b i).right_inv })
    (by
      intro Y Z f
      funext b i
      apply ConcreteCategory.hom_ext
      intro z
      change unpack P field Z ((composite P field).endofunctor.map f b i z) =
        (F P field).map (f ×ₘ (Bekic.helper (G P field) (listAlgebra P field)
          (listInitial P field)).map f) b i (unpack P field Y z)
      rw [helper_map]
      obtain ⟨⟨s,w⟩,k⟩ := z
      apply congrArg (Sigma.mk s)
      funext p
      exact payload_map f b (P.next s p) (field b i s p) ⟨w p,fun q => k ⟨p,q⟩⟩)

/-- The expanded block, regarded as an algebra for the composite
container of public constructors. -/
def publicAlgebra : Endofunctor.Algebra (composite P field).endofunctor :=
  (Endofunctor.Algebra.functorOfNatTrans (compositeIso P field).hom).obj (nestedAlgebra P field)

def initialPublic : IsInitial (publicAlgebra P field) := by
  let e := Endofunctor.Algebra.equivOfNatIso (compositeIso P field).symm
  let h := initialNested P field
  exact IsInitial.ofUniqueHom (fun B => (e.toAdjunction.homEquiv _ B).symm (h.to _))
    (by intro B f; apply (e.toAdjunction.homEquiv _ B).injective; exact h.hom_ext _ _)

/-- The simultaneous block and the composite container solve the same
public recursion problem. This isomorphism preserves all constructors. -/
def publicIso : (composite P field).fixedAlgebra ≅ publicAlgebra P field :=
  (composite P field).initialFixed.uniqueUpToIso (initialPublic P field)

def publicEquiv (b : Base) (i : I b) :
    (composite P field).Fix b i ≃ Public P field b i where
  toFun := (publicIso P field).hom.f b i
  invFun := (publicIso P field).inv.f b i
  left_inv x := congrArg (fun m : (composite P field).fixedAlgebra ⟶
    (composite P field).fixedAlgebra => m.f b i x) (publicIso P field).hom_inv_id
  right_inv y := congrArg (fun m : publicAlgebra P field ⟶
    publicAlgebra P field => m.f b i y) (publicIso P field).inv_hom_id

theorem public_roll {b : Base} {i : I b}
    (z : (composite P field).Extension (composite P field).Fix b i) :
    publicEquiv P field b i (Fix.rollExtension _ z) =
      (publicAlgebra P field).str b i (Extension.map (composite P field) (fun b i =>
        publicEquiv P field b i) z) :=
  congrArg (fun m => m b i z) (publicIso P field).hom.h.symm

/-- Every fold agrees before and after the translation, at every index. -/
theorem fold_agrees (B : Endofunctor.Algebra (composite P field).endofunctor)
    (b : Base) (i : I b) (t : (composite P field).Fix b i) :
    ((initialPublic P field).to B).f b i (publicEquiv P field b i t) =
      Fix.fold (composite P field) (FreeAdjunction.pointwiseAlgebra _ B).act b i t := by
  let f := (publicIso P field).hom ≫ (initialPublic P field).to B
  exact Algebra.hom_eq_fold (FreeAdjunction.pointwiseAlgebra _ B)
    ⟨fun b i => f.f b i,fun b i z => (congrArg (fun m => m b i z) f.h).symm⟩ b i t

/-- Eliminate nil and cons inside the corresponding list fields. -/
def restrictAlgebra : Endofunctor.Algebra (block P field).endofunctor ⥤
    Endofunctor.Algebra (composite P field).endofunctor :=
  Mutual.partition (block P field) ⋙
    Bekic.collapse (F P field) (G P field) (listAlgebra P field) (listInitial P field) ⋙
    Endofunctor.Algebra.functorOfNatTrans (compositeIso P field).hom

/-- Agreement all the way from a fold on the ordinary mutual block to a
fold over the composite. Each method on a list receives the result of
folding that list with the given nil and cons methods. -/
theorem restrict_fold (B : Endofunctor.Algebra (block P field).endofunctor)
    (b : Base) (i : I b) (t : (composite P field).Fix b i) :
    Fix.fold (block P field) (FreeAdjunction.pointwiseAlgebra _ B).act b (.inl i)
        (publicEquiv P field b i t) =
      Fix.fold (composite P field)
        (FreeAdjunction.pointwiseAlgebra _ ((restrictAlgebra P field).obj B)).act b i t := by
  let R := restrictAlgebra P field
  let f := R.map ((block P field).initialFixed.to B)
  have h := (initialPublic P field).hom_ext f ((initialPublic P field).to (R.obj B))
  exact (congrArg (fun m : publicAlgebra P field ⟶ R.obj B =>
    m.f b i (publicEquiv P field b i t)) h).trans (fold_agrees P field (R.obj B) b i t)

end

/-- Construct the ordinary list helpers without an abstract fold. -/
def encodeList {b : Base} {i : I b} : List (Public P field b i) → Auxiliary P field b i
  | [] => .roll Tag.nil (fun p => nomatch (p : Slot .nil))
  | x :: xs =>
    let tail := encodeList xs
    .roll Tag.cons (fun p => match (p : Slot .cons) with | .head => x | .tail => tail)

/-- A public child is already a value. Traversal stops there. -/
def decode {b : Base} : (k : Indices I I b) → (block P field).Fix b k →
    merge (Public P field, Lists (Public P field)) b k
  | .inl _, t => t
  | .inr _, .roll .nil _ => []
  | .inr i, .roll .cons t => t .head :: decode (.inr i) (t .tail)
termination_by structural _ t => t

/-- Read each auxiliary list by following only its tail. -/
def decodeList {b : Base} {i : I b} : Auxiliary P field b i → List (Public P field b i) :=
  decode P field (.inr i)

theorem encode_eq_pack {b : Base} {i : I b} (xs : List (Public P field b i)) :
    encodeList P field xs = pack P field b i xs := by
  induction xs with
  | nil =>
    rw [pack_nil,encodeList]
    apply congrArg (Fix.roll (polynomial := block P field) (base := b) (index := .inr i) Tag.nil)
    funext p
    exact nomatch (p : Slot .nil)
  | cons x xs ih =>
    rw [pack_cons,encodeList,← ih]
    apply congrArg (Fix.roll (polynomial := block P field) (base := b) (index := .inr i) Tag.cons)
    funext p
    cases p <;> rfl

@[simp] theorem decode_encode {b : Base} {i : I b} (xs : List (Public P field b i)) :
    decodeList P field (encodeList P field xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: decodeList P field (encodeList P field xs) = _
    rw [ih]

@[simp] theorem encode_decode {b : Base} {i : I b} (t : Auxiliary P field b i) :
    encodeList P field (decodeList P field t) = t := by
  obtain ⟨xs,rfl⟩ := (pack P field b i).surjective t
  rw [← encode_eq_pack, decode_encode]


end Mettapedia.TypeTheory.IndexedPolynomial.ListExpansion
