module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMeaning

/-!
# Comparing direct constructor arguments with factored fields

An ordinary reading of a field supplies a value and exposes the part
usable in the rest of the telescope. A polynomial reading separates
the nonrecursive data from the family of children. The comparison
respects the exposed part, even for dependent sums.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths
open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u

structure View (R : Type u) where
  carrier : Type u
  expose : carrier → R

namespace View

variable {R S T A : Type u}

structure Match (a b : View R) where
  equiv : a.carrier ≃ b.carrier
  exposes : ∀ x, b.expose (equiv x) = a.expose x

def combine (a : View R) (f : R → View S) (put : R → S → T) : View T where
  carrier := Σ x, (f (a.expose x)).carrier
  expose x := put (a.expose x.1) ((f (a.expose x.1)).expose x.2)

variable {a b c : View R} {f g : R → View S}

def Match.trans (e : Match a b) (d : Match b c) : Match a c where
  equiv := e.equiv.trans d.equiv
  exposes x := (d.exposes _).trans (e.exposes x)

def Match.move (e : ∀ i, Match (f i) (g i)) {i j : R} (h : j = i) :
    Match (f i) (g j) := by
  subst j
  exact e i

def Match.combine (left : Match a b) (right : ∀ i, Match (f i) (g i))
    (put : R → S → T) : Match (a.combine f put) (b.combine g put) where
  equiv := Equiv.sigmaCongr left.equiv fun x =>
    (Match.move right (left.exposes x)).equiv
  exposes := by
    rintro ⟨x,y⟩
    change put (b.expose (left.equiv x)) ((g _).expose _) = put (a.expose x) ((f _).expose y)
    exact congrArg₂ put (left.exposes x) ((Match.move right (left.exposes x)).exposes y)

def functions (f : A → View R) : View PUnit.{u+1} :=
  ⟨(x : A) → (f x).carrier,fun _ => .unit⟩

def Match.functions {f g : A → View R} (e : ∀ x, Match (f x) (g x)) :
    Match (View.functions f) (View.functions g) :=
  ⟨Equiv.piCongrRight fun x => (e x).equiv,fun _ => rfl⟩

def Match.fibre (e : Match a b) (i : R) :
    {x // a.expose x = i} ≃ {y // b.expose y = i} :=
  e.equiv.subtypeEquiv fun x => by rw [e.exposes]

end View

variable {p n : ℕ} {axes : List (Axis p)} {Γ : Context p n}

noncomputable def Argument.direct (b : Base.{u} p) (X : Indices b axes → Type u) :
    {n : ℕ} → {Γ : Context p n} → {j : Slot p} → Values b Γ →
      Argument axes Γ j → View (j.Value b)
  | _,_,_,e,.plain a => ⟨(a.atEnv e).carrier,a.expose e⟩
  | _,_,_,e,.recursive t => ⟨X (t.run e),fun _ => PUnit.unit⟩
  | _,_,_,e,.each a f => .functions fun x => f.direct b X (extendValues e (a.expose e x))
  | _,_,_,e,.pair a f =>
    .combine (a.direct b X e) (fun d => f.direct b X (extendValues e d)) Prod.mk

noncomputable def Row.direct (b : Base.{u} p) (X : Indices b axes → Type u) :
    {n : ℕ} → {Γ : Context p n} → Values b Γ → Row axes Γ → View (Indices b axes)
  | _,_,e,.endAt t => ⟨PUnit,fun _ => t.run e⟩
  | _,_,e,.bind a f =>
    .combine (a.direct b X e) (fun d => f.direct b X (extendValues e d)) (fun _ x => x)

namespace Piece

variable {I R S A : Type u} {q r : Shape} (X : I → Type u)

def read (l : Piece I q R) : View R :=
  ⟨Field.Args X l.description,fun a => l.project a.1⟩

theorem data_only (d : Field.Description I .data A) :
    d = .data A := by cases d; rfl

def no_children (d : Field.Description I .data A) (a : A) :
    Field.Children X d a ≃ PUnit.{u+1} := by
  rw [data_only d]
  exact Equiv.refl _

def function_children (f : A → Piece I q S) (d : ∀ a, (f a).data) :
    Field.Children X (productDescription (fun a => (f a).description)) d ≃
      ((a : A) → Field.Children X (f a).description (d a)) := by
  cases q with
  | data =>
    let pointwise : ((a : A) → Field.Children X (f a).description (d a)) ≃
        (A → PUnit.{u+1}) :=
      Equiv.piCongrRight fun a => no_children X (f a).description (d a)
    exact (Equiv.ofUnique PUnit _).trans pointwise.symm
  | _ => exact Equiv.refl _

def function_match (domain : PresentedType A) (f : A → Piece I q S) :
    View.Match (read X (function domain f)) (.functions fun a => read X (f a)) := by
  let e : Field.Args X (productDescription (fun a => (f a).description)) ≃
      Field.Args X (.each (fun a => (f a).description)) :=
    Equiv.sigmaCongrRight (function_children X f)
  exact ⟨e.trans (Field.underBinder (fun a => (f a).description) X),fun _ => rfl⟩

def paired_children (l : Piece I q R) (f : l.data → Piece I r S)
    (d : Σ a, (f a).data) :
    Field.Children X (sumDescription l.description (fun a => (f a).description)) d ≃
      Field.Children X l.description d.1 × Field.Children X (f d.1).description d.2 := by
  cases q <;> cases r <;> try exact Equiv.refl _
  exact (Equiv.prodUnique PUnit.{u+1} PUnit.{u+1}).symm.trans
    (Equiv.prodCongr (no_children X l.description d.1)
      (no_children X (f d.1).description d.2)).symm

def together (l : Piece I q R) (f : R → Piece I r S) :
    Field.Args X (sumDescription l.description (fun a => (f (l.project a)).description)) ≃
      ((a : Field.Args X l.description) × Field.Args X (f (l.project a.1)).description) :=
  (Equiv.sigmaCongrRight (paired_children X l (fun a => f (l.project a)))).trans
    (Field.dependentPair l.description (fun a => (f (l.project a)).description) X)

def paired_match (l : Piece I q R) (f : R → Piece I r S) :
    View.Match (read X (paired l (fun a => f (l.project a))))
      (.combine (read X l) (fun d => read X (f d)) Prod.mk) :=
  ⟨together X l f,fun _ => rfl⟩

def sequence_match (l : Piece I q R) (f : R → Piece I r S) :
    View.Match (read X (sequence l (fun a => f (l.project a))))
      (.combine (read X l) (fun d => read X (f d)) (fun _ x => x)) :=
  ⟨together X l f,fun _ => rfl⟩

end Piece

variable (b : Base.{u} p) (X : Indices b axes → Type u)

noncomputable def Argument.assembly {j : Slot p} (a : Argument axes Γ j) (e : Values b Γ) :
    View.Match ((a.describe b e).read X) (a.direct b X e) := by
  induction a with
  | plain d =>
    exact ⟨⟨fun x => x.1,fun x => ⟨x,.unit⟩,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  | recursive t =>
    exact ⟨⟨fun x => x.2.down,fun x => ⟨.unit,⟨x⟩⟩,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  | each a f ih =>
    exact (Piece.function_match X (a.atEnv e).material
      (fun x => f.describe b (extendValues e (a.expose e x)))).trans
        (.functions fun x => ih (extendValues e (a.expose e x)))
  | pair a f left right =>
    exact (Piece.paired_match X (a.describe b e)
      (fun x => f.describe b (extendValues e x))).trans
        ((left e).combine (fun x => right (extendValues e x)) Prod.mk)

noncomputable def Row.assembly (t : Row axes Γ) (e : Values b Γ) :
    View.Match ((t.describe b e).read X) (t.direct b X e) := by
  induction t with
  | endAt t =>
    exact ⟨⟨fun _ => .unit,fun _ => ⟨.unit,.unit⟩,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  | bind a f ih =>
    exact (Piece.sequence_match X (a.describe b e)
      (fun x => f.describe b (extendValues e x))).trans
        ((a.assembly b X e).combine (fun x => ih (extendValues e x)) (fun _ x => x))

namespace Rows

variable {roles : Roles p} {count : ℕ} (d : Rows roles axes count)

noncomputable def inputs (t : Fin count) :=
  (d t).direct b X (available roles b)

abbrev Ordinary (i : Indices b axes) :=
  Σ t : Fin count, {x // (inputs b X d t).expose x = i}

abbrev Separated (i : Indices b axes) :=
  Σ t : Fin count, {x // ((piece d b t).read X).expose x = i}

noncomputable def assemble (i : Indices b axes) :
    Separated b X d i ≃ Ordinary b X d i :=
  Equiv.sigmaCongrRight fun t => ((d t).assembly b X (available roles b)).fibre i

variable (Y : (q : Base.{u} p) → Indices q axes → Type u)

noncomputable def collect (i : Indices b axes) :
    (family d).layer Y b i ≃ Separated b (Y b) d i where
  toFun x := ⟨x.1.tag,⟨⟨x.1.data,x.2⟩,x.1.target⟩⟩
  invFun x := ⟨⟨x.1,x.2.val.1,x.2.property⟩,x.2.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def constructors (i : Indices b axes) :
    (family d).polynomial.Extension Y b i ≃ Ordinary b (Y b) d i :=
  ((family d).present Y b i).symm.trans
    ((collect b d Y i).trans (assemble b (Y b) d i))

open Mettapedia.TypeTheory.IndexedPolynomial

abbrev Supplied (i : Indices b axes) :=
  Ordinary b ((family d).polynomial.Fix b) d i

noncomputable def tree (i : Indices b axes) :
    Supplied b d i ≃ (family d).polynomial.Fix b i :=
  (constructors b d (family d).polynomial.Fix i).symm.trans {
    toFun := Fix.rollExtension _
    invFun := Fix.out _
    left_inv := Fix.out_rollExtension _
    right_inv := Fix.rollExtension_out _ }

noncomputable def members (i : Indices b axes) :
    Supplied b d i ≃ {x // x ∈ (carrier d b i).carrier} :=
  (tree b d i).trans (carrier d b i).decode.symm

theorem unique_arguments {i : Indices b axes} (x : HSet.{u}) :
    x ∈ (carrier d b i).carrier ↔ ∃! a, (members b d i a).val = x := by
  constructor
  · intro hx
    let m : {z // z ∈ (carrier d b i).carrier} := ⟨x,hx⟩
    refine ⟨(members b d i).symm m,congrArg Subtype.val
      ((members b d i).apply_symm_apply m),?_⟩
    intro a h
    exact (members b d i).injective ((Subtype.ext h).trans
      ((members b d i).apply_symm_apply m).symm)
  · rintro ⟨a,rfl,_⟩
    exact (members b d i a).property

theorem member_index {i : Indices b axes} (a : Supplied b d i) (j : Indices b axes) :
    (members b d i a).val ∈ (carrier d b j).carrier ↔ i = j :=
  index_iff d (tree b d i a) j

end Rows

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
