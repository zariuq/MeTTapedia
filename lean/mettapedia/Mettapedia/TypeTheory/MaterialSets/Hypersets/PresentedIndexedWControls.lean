module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedIndexedW
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags

/-!
# Material vectors and malformed child evidence

Apply indexed W formation to the existing vector polynomial. The length
presentation uses the actual finite ordinal graphs. A malformed tree has
a legitimate length-two root and a legitimate empty child, but their
combination belongs to no vector carrier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW.Vectors

open Mettapedia.TypeTheory.IndexedPolynomial.VectorExample
noncomputable def numbers : PresentedType Nat := ordinals.{0}.relabel Equiv.ulift

variable {A : Type} (data : PresentedType A)

def nilShape : ULift.{0,0} PUnit ≃ Shape A 0 where
  toFun _ := .nil
  invFun _ := ⟨.unit⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv x := by cases x; rfl

def consShape (n : Nat) : A ≃ Shape A (n+1) where
  toFun := .cons n
  invFun x := by cases x with | cons _ a => exact a
  left_inv _ := rfl
  right_inv x := by cases x; rfl

def rows : ∀ n, PresentedType (Shape A n)
  | 0 => unit.relabel nilShape
  | n+1 => data.relabel (consShape n)

def ports (n : Nat) (s : Shape A n) :
    PresentedType ((polynomial A).Position (base := .star) s) := by
  cases s with
  | nil =>
    exact empty.relabel {
      toFun := fun x => x.down.elim
      invFun := fun x => nomatch x
      left_inv := fun x => x.down.elim
      right_inv := fun x => nomatch x }
  | cons n a =>
    exact unit.relabel {
      toFun := fun _ => .star
      invFun := fun _ => ⟨.unit⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by intro x; cases x; rfl }

noncomputable def inputs : Inputs (polynomial A) where
  indices _ := numbers
  shapes _ := rows data
  positions _ := ports

noncomputable def vectors (n : Nat) : PresentedType (VectorP A n) :=
  model (inputs data) .star n

theorem length_exact {n : Nat} (xs : VectorP A n) (m : Nat) :
    (vectors data n).value xs ∈ (vectors data m).carrier ↔ n = m :=
  value_mem_iff (inputs data) xs m

theorem sample :
    (vectors numbers 2).value (cons 7 (cons 8 nil)) ∈ (vectors numbers 2).carrier ∧
      (vectors numbers 2).value (cons 7 (cons 8 nil)) ∉ (vectors numbers 1).carrier ∧
      (vectors numbers 2).value (cons 7 (cons 8 nil)) ≠
        (vectors numbers 2).value (cons 8 (cons 7 nil)) := by
  refine ⟨(vectors numbers 2).value_mem _, fun h => ?_, fun h => ?_⟩
  · exact (by decide : 2 ≠ 1) ((length_exact numbers _ 1).mp h)
  · have eq := (vectors numbers 2).value_injective h
    have same := congrArg (fun t => (IndexedPolynomial.Fix.out (polynomial Nat) t).1) eq
    exact (by decide : 7 ≠ 8) ((consShape 1).injective same)

/-- Two constructor labels that are individually legitimate but
incompatible: the required tail length is one, not zero. -/
noncomputable def shortTail (a : A) : Tree (polynomial A) .star :=
  .sup ⟨2,.cons 1 a⟩ (fun _ => tag (polynomial A) nil)

theorem shortTail_not_vector (a : A) (n : Nat) :
    (ambient (inputs data) .star).value (shortTail a) ∉ (vectors data n).carrier := by
  intro h
  have bad := (@tree_mem_iff _ _ (polynomial A) One.star n (inputs data) (shortTail a)).mp h
  rw [shortTail, Sorted] at bad
  have length : 0 = 1 :=
    unique_index (polynomial A) _ (tag_sorted (polynomial A) nil) (bad.2 One.star)
  exact Nat.noConfusion length

end Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType.IndexedW.Vectors
