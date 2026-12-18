module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths
public import Mettapedia.TypeTheory.IndexedPolynomialInduction

/-!
# Induction hypotheses along the paths of a positive field

A layout interprets the domains on function paths. Each position can
have a different child index and a different type of answer. The sparse
bundle used by a method has exactly one such answer per position:
ordinary data needs no argument; a product keeps both recursive sides
but skips a nonrecursive side. No finiteness of functions is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

open Mettapedia.TypeTheory

universe u v w z

inductive Layout : Shape → Type (u+1) where
  | data : Layout .data
  | child : Layout .child
  | each {q : Shape} (A : Type u) (children : A → Layout q) : Layout (.each q)
  | split {q r : Shape} (left : Layout q) (right : Layout r) : Layout (.split q r)

namespace Layout

def Pos : {q : Shape} → Layout.{u} q → Type u
  | _, .data => PEmpty
  | _, .child => PUnit
  | _, .each A parts => (a : A) × (parts a).Pos
  | _, .split l r => l.Pos ⊕ r.Pos

def combine (q r : Shape) (X Y : Type v) : Type v :=
  if q = .data then Y else if r = .data then X else X × Y

def Bundle : {q : Shape} → (l : Layout.{u} q) → (l.Pos → Type v) → Type (max u v)
  | _, .data, _ => PUnit
  | _, .child, F => ULift.{u} (F PUnit.unit)
  | _, .each A parts, F => ∀ a : A, (parts a).Bundle (fun j => F ⟨a,j⟩)
  | .split q r, .split left right, F =>
    combine q r (left.Bundle (fun i => F (.inl i))) (right.Bundle (fun j => F (.inr j)))

def compact {q r : Shape} (x : Layout.{u} q) (y : Layout.{u} r)
    (F : x.Pos → Type v) (G : y.Pos → Type v) :
    x.Bundle F × y.Bundle G ≃ combine q r (x.Bundle F) (y.Bundle G) := by
  unfold combine
  split
  · subst q
    cases x
    exact Equiv.uniqueProd _ PUnit
  split
  · subst r
    cases y
    exact Equiv.prodUnique _ PUnit
  exact Equiv.refl _

/-- The packing and reading operations are inverse, retaining the
particular child at which each dependent result is requested. -/
def packing : {q : Shape} → (l : Layout.{u} q) → (F : l.Pos → Type v) →
    ((i : l.Pos) → F i) ≃ l.Bundle F
  | _, .data, _ =>
    ⟨fun _ => PUnit.unit, fun _ i => PEmpty.elim i,
      fun _ => funext fun i => PEmpty.elim i, fun x => by cases x; rfl⟩
  | _, .child, F => (Equiv.piUnique (α := PUnit.{u+1}) F).trans Equiv.ulift.symm
  | _, .each A parts, F =>
    (Equiv.piCurry (fun a (j : (parts a).Pos) => F ⟨a,j⟩)).trans
      (Equiv.piCongrRight fun a => packing (parts a) (fun j => F ⟨a,j⟩))
  | _, .split l r, F =>
    (Equiv.sumPiEquivProdPi F).trans
      ((Equiv.prodCongr (packing l (fun i => F (.inl i))) (packing r (fun j => F (.inr j)))).trans
        (compact l r _ _))

theorem lookup_pack {q : Shape} (l : Layout.{u} q) (F : l.Pos → Type v)
    (values : ∀ i, F i) (i : l.Pos) :
    (l.packing F).symm (l.packing F values) i = values i :=
  congrFun ((l.packing F).symm_apply_apply values) i

theorem same_bundle {q : Shape} (l : Layout.{u} q) (F : l.Pos → Type v)
    (a b : l.Bundle F) :
    a = b ↔ ∀ i, (l.packing F).symm a i = (l.packing F).symm b i :=
  ⟨fun e => e ▸ fun _ => rfl, fun h => (l.packing F).symm.injective (funext h)⟩

end Layout

/-- Right association of the method arguments, suppressing the ordinary
fields. A method taking several arguments can be curried afterwards. -/
def Shape.group : List Shape → Shape
  | [] => .data
  | a::rest => a.join (Shape.group rest)

universe uIndex uPosition uShape

variable {Base : Type w} {Index : Base → Type uIndex}
    {P : IndexedPolynomial.{w,uIndex,uShape,uPosition} Base Index}

/-- A representation of the recursive arguments of an existing
polynomial. The equivalence is a proof obligation of the representation:
every address must identify exactly one semantic child. -/
structure Addressing (P : IndexedPolynomial.{w,uIndex,uShape,uPosition} Base Index) where
  plan : {b : Base} → {i : Index b} → P.Shape b i → Shape
  layout : {b : Base} → {i : Index b} → (s : P.Shape b i) → Layout.{u} (plan s)
  address : {b : Base} → {i : Index b} → (s : P.Shape b i) → (layout s).Pos ≃ P.Position s

namespace Addressing

variable (R : Addressing P) {b : Base} {i : Index b}

def bundle (s : P.Shape b i) (F : P.Position s → Type v) :=
  (R.layout s).Bundle (fun j => F (R.address s j))

def args (s : P.Shape b i) (F : P.Position s → Type v) :
    (∀ pos, F pos) ≃ R.bundle s F :=
  (Equiv.piCongrLeft F (R.address s)).symm.trans ((R.layout s).packing _)

def Method (motive : ∀ b i, P.Fix b i → Type v) :=
  ∀ b i (s : P.Shape b i) (children : ∀ pos, P.Fix b (P.next s pos)),
    R.bundle s (fun pos => motive b (P.next s pos) (children pos)) →
      motive b i (.roll s children)

variable (motive : ∀ b i, P.Fix b i → Type v)

def displayed (method : R.Method motive) :
    IndexedPolynomial.Algebra.Displayed (IndexedPolynomial.Algebra.initial P) motive where
  act b i s children outputs := method b i s children (R.args s _ outputs)

/-- The sparse method and the ordinary position-indexed method are
interconvertible even when the answer type depends on the subtree. -/
def methods :
    R.Method motive ≃
      IndexedPolynomial.Algebra.Displayed (IndexedPolynomial.Algebra.initial P) motive where
  toFun := R.displayed motive
  invFun d b i s children outputs := d.act b i s children ((R.args s _).symm outputs)
  left_inv f := by
    funext b i s children outputs
    change f b i s children ((R.args s _ ) ((R.args s _).symm outputs)) = _
    rw [Equiv.apply_symm_apply]
  right_inv d := by
    cases d with
    | mk act =>
      unfold displayed
      refine congrArg (IndexedPolynomial.Algebra.Displayed.mk) ?_
      funext b i s children outputs
      dsimp only
      rw [Equiv.symm_apply_apply]

theorem unique (method : R.Method motive) :
    ∃! evaluate : ∀ b i t, motive b i t,
      ∀ b i s children, evaluate b i (.roll s children) =
        method b i s children (R.args s _ (fun j => evaluate b (P.next s j) (children j))) := by
  let d := R.displayed motive method
  refine ⟨d.initialSection.toFun, d.initialSection.commutes,?_⟩
  intro candidate laws
  funext b i t
  exact d.initialSection_unique ⟨candidate,laws⟩ b i t

end Addressing

section Failure

variable {A : Type u} {C : Type v} (read : A → C)

/-- Ignoring one actual child loses a Boolean observation. -/
theorem missing {c : C} (lost : ∀ a, read a ≠ c) :
    ¬ Function.Injective (fun answers : C → Bool => answers ∘ read) := by
  classical
  intro injective
  let indicator := fun x => decide (x = c)
  have e : indicator = (fun _ => false) := injective (by funext a; simp [indicator,lost])
  have at_c := congrFun e c
  simp [indicator] at at_c

/-- Aliasing two paths prevents assigning different replies there. -/
theorem repeated {i j : A} (different : i ≠ j) (shared : read i = read j) :
    ¬ Function.Surjective (fun answers : C → Bool => answers ∘ read) := by
  classical
  intro onto
  obtain ⟨answers,h⟩ := onto (fun x => decide (i = x))
  have eq := congrArg answers shared
  change (answers ∘ read) i = (answers ∘ read) j at eq
  dsimp only at h
  rw [h] at eq
  simp [different] at eq

theorem preserves_iff :
    Function.Bijective (fun answers : C → Bool => answers ∘ read) ↔ Function.Bijective read := by
  constructor
  · intro h
    exact ⟨fun _ _ e => by_contra fun neq => repeated read neq e h.2, fun c => by
      by_contra bad
      exact missing read (c := c) (fun a equal => bad ⟨a,equal⟩) h.1⟩
  intro h
  let e := Equiv.ofBijective read h
  exact (Equiv.arrowCongr e.symm (Equiv.refl Bool)).bijective

end Failure

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
