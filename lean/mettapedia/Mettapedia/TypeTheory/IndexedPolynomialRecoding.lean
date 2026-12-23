module

public import Mettapedia.TypeTheory.IndexedPolynomialGeneratedRepresentation

/-!
# Comparing constructors across a change of context and indices

Unlike a signature equivalence on one base, the new context and the
index types may differ. The maps of contexts and indices need not be
onto. Over every source index, equivalences of shapes and positions
commuting with the child indices suffice. In particular every target
tree at such an index already comes from a source tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial

universe u v w z s t a b

variable {B : Type u} {C : Type v} {I : B → Type w} {J : C → Type z}

structure Recoding (P : IndexedPolynomial.{u,w,s,a} B I)
    (Q : IndexedPolynomial.{v,z,t,b} C J) where
  context : B → C
  index : ∀ x, I x → J (context x)
  shapes : ∀ x i, P.Shape x i ≃ Q.Shape (context x) (index x i)
  positions : ∀ {x i} (l : P.Shape x i),
    P.Position l ≃ Q.Position (shapes x i l)
  next : ∀ {x i} (l : P.Shape x i) (j : P.Position l),
    index x (P.next l j) = Q.next (shapes x i l) (positions l j)

namespace Recoding

variable {P : IndexedPolynomial.{u,w,s,a} B I} {Q : IndexedPolynomial.{v,z,t,b} C J}
  (r : Recoding P Q) {x : B} {i : I x}

abbrev target (x : B) (i : I x) := Q.Fix (r.context x) (r.index x i)

def fields (l : P.Shape x i) :
    ((j : P.Position l) → r.target x (P.next l j)) ≃
      ((h : Q.Position (r.shapes x i l)) →
        Q.Fix (r.context x) (Q.next (r.shapes x i l) h)) :=
  Equiv.piCongr (r.positions l) fun j =>
    Equiv.cast (congrArg (Q.Fix (r.context x)) (r.next l j))

def layer (x : B) (i : I x) :
    P.Extension r.target x i ≃ Q.Extension Q.Fix (r.context x) (r.index x i) :=
  Equiv.sigmaCongr (r.shapes x i) fun l => r.fields l

def algebra : Algebra P r.target where
  act x i e := Fix.rollExtension Q (r.layer x i e)

theorem algebra_injective (x : B) (i : I x) : Function.Injective (r.algebra.act x i) := by
  intro l m same
  apply (r.layer x i).injective
  change Fix.rollExtension Q (r.layer x i l) = Fix.rollExtension Q (r.layer x i m) at same
  simpa only [Fix.out_rollExtension] using congrArg (Fix.out Q) same

noncomputable def encode (x : B) (i : I x) : P.Fix x i → r.target x i :=
  Fix.fold P r.algebra.act x i

theorem encode_injective (x : B) (i : I x) : Function.Injective (r.encode x i) :=
  Algebra.fold_injective r.algebra r.algebra_injective x i

theorem encode_roll (l : P.Shape x i) (children : ∀ j, P.Fix x (P.next l j)) :
    r.encode x i (.roll l children) =
      .roll (r.shapes x i l) (r.fields l fun j => r.encode x _ (children j)) := by
  rfl

theorem fields_apply (l : P.Shape x i) (children : ∀ j, r.target x (P.next l j))
    (j : P.Position l) :
    r.fields l children (r.positions l j) =
      cast (congrArg (Q.Fix (r.context x)) (r.next l j)) (children j) := by
  simp [fields]

noncomputable def recover (x : B) {j : J (r.context x)} (y : Q.Fix (r.context x) j) :
    ∀ i, (e : r.index x i = j) → {z : P.Fix x i //
      cast (congrArg (Q.Fix (r.context x)) e) (r.encode x i z) = y} := by
  induction y with
  | roll s children ih =>
    intro i e
    subst e
    let l := (r.shapes x i).symm s
    have e : r.shapes x i l = s := Equiv.apply_symm_apply _ _
    clear_value l
    subst s
    let atPos (a : P.Position l) := ih (r.positions l a) _ (r.next l a)
    refine ⟨.roll l (fun a => (atPos a).val),?_⟩
    rw [cast_eq,encode_roll]
    congr 1
    funext a
    obtain ⟨p,rfl⟩ := (r.positions l).surjective a
    rw [fields_apply]
    exact (atPos p).property

noncomputable def equivalence (x : B) (i : I x) : P.Fix x i ≃ r.target x i where
  toFun := r.encode x i
  invFun y := (r.recover x y i rfl).val
  left_inv y := r.encode_injective x i (r.recover x (r.encode x i y) i rfl).property
  right_inv y := (r.recover x y i rfl).property

theorem preserves_address (l : P.Shape x i)
    (children : ∀ j, P.Fix x (P.next l j)) :
    ∃ ys : ∀ j, Q.Fix (r.context x) (Q.next (r.shapes x i l) j),
      r.equivalence x i (.roll l children) = .roll (r.shapes x i l) ys ∧
      ∀ j, ys (r.positions l j) =
        cast (congrArg (Q.Fix (r.context x)) (r.next l j))
          (r.equivalence x _ (children j)) :=
  ⟨_,r.encode_roll l children,fun j => r.fields_apply _ _ j⟩

end Recoding
end Mettapedia.TypeTheory.IndexedPolynomial
