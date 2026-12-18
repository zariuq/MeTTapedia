module

public import Mettapedia.Machines.DependentFold
public import Mettapedia.TypeTheory.IndexedPolynomialVectorRepresentation

/-!
# Demand and representation for the Relay induction examples

The vector recursor asks for the result on its tail. The forest recursor
has a whole function of subtrees but asks for just one child. Here these
are programs over the recursive positions of the declared families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Induction

open Mettapedia.TypeTheory
open IndexedPolynomial VectorExample VectorRepresentation
open Mettapedia.Machines.DependentFold
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v
noncomputable section

variable {A : Type u} {B : Type v}

def mapping (f : A → B) : Methods (polynomial A) (fun _ n _ => VectorP B n) ℕ where
  label _ _ s := by
    cases s with
    | nil => exact fun p => nomatch p
    | cons n _ => exact fun _ => n
  body base _ s _ := by
    cases base
    cases s with
    | nil => exact pure nil
    | cons n a => exact perform .star fun tail => pure (cons (f a) tail)

def mapped (f : A → B) {n : ℕ} (v : VectorP A n) :=
  (mapping f).algebra.initialSection.toFun .star n v

theorem payload (f : A → B) {n : ℕ} (v : VectorP A n) :
    (encode n (mapped f v)).val = (encode n v).val.map f := by
  apply eliminate (motive := fun n v => (encode n (mapped f v)).val = (encode n v).val.map f)
  · rfl
  · intro j a xs ih
    change f a :: (encode j (mapped f xs)).val = f a :: (encode j xs).val.map f
    rw [ih]

theorem visits (f : A → B) {n : ℕ} (v : VectorP A n) :
    ((mapping f).traced .star n v).2 = (List.range n).reverse := by
  apply eliminate (motive := fun n v =>
    ((mapping f).traced .star n v).2 = (List.range n).reverse)
  · rfl
  · intro j a xs ih
    change (j :: ((mapping f).traced .star j xs).2) ++ [] = _
    simp [ih, List.range_succ]

/-- Every checked element, not merely the length, agrees with list map.
All the strict suffix indices are needed to obtain this result. -/
theorem vector_iff (f : A → B) (ok : ℕ → Bool) {n : ℕ} (v : VectorP A n) (w : VectorP B n) :
    (mapping f).run ok .star n v = some w ↔
      (encode n w).val = (encode n v).val.map f ∧ ∀ j < n, ok j = true := by
  rw [Methods.correctness, visits, ← payload f v]
  have inject : Function.Injective (encode (A := B) n) :=
    fun a b eq => by rw [← decode_encode n a, eq, decode_encode]
  have equivalent : (encode n w).val = (encode n (mapped f v)).val ↔ w = mapped f v :=
    ⟨fun h => inject (Subtype.ext h), fun h => by rw [h]⟩
  rw [equivalent]
  simp only [mapped, List.mem_reverse, List.mem_range]

theorem same_length_wrong_payload :
    (mapping (fun _ : Bool => 0)).run (fun _ => true) .star 1 (cons true nil) ≠
      some (cons 1 nil) := by
  intro eq
  have wrong := ((vector_iff ..).mp eq).1
  change [1] = [0] at wrong
  contradiction

namespace Forest

inductive Node where
  | tip | branch

def signature : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Node
  Position s := match s with
    | .tip => Empty
    | .branch => ℕ
  next _ _ := ()

abbrev Tree := Fix signature () ()

def tip : Tree := .roll .tip (fun p => nomatch p)
def branch (f : ℕ → Tree) : Tree := .roll .branch f

def first : Methods signature (fun _ _ _ => ℕ) ℕ where
  label _ _ s := by
    cases s with
    | tip => exact fun p => nomatch p
    | branch => exact id
  body _ _ s _ := by
    cases s with
    | tip => exact pure 0
    | branch => exact perform (0 : ℕ) fun d => pure (d + 1)

def tower : ℕ → Tree
  | 0 => tip
  | n + 1 => branch (fun _ => tower n)

theorem tower_depth (n : ℕ) :
    first.algebra.initialSection.toFun () () (tower n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change first.algebra.initialSection.toFun () () (tower n) + 1 = n + 1
    rw [ih]

theorem unbounded_children :
    ¬ ∃ limit : ℕ, ∀ n : ℕ, first.algebra.initialSection.toFun () () (tower n) < limit := by
  rintro ⟨limit,bound⟩
  have h := bound limit
  rw [tower_depth] at h
  exact Nat.lt_irrefl limit h

theorem one_child (choose : ℕ → Bool) :
    first.run choose () () (branch tower) = some 1 ↔ choose 0 = true := by
  rw [Methods.precise]
  change 1 = 1 ∧ (∀ k ∈ ([0] : List ℕ), choose k = true) ↔ _
  simp

end Forest

end
end Mettapedia.Languages.MeTTa.Relay.Induction
