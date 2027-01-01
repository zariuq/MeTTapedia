module

public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Forall2

/-!
# Comparing fields of variable-arity forms

For a fixed relation on terms, order-preserving embedding of child
lists can take the first match. A skip needs no backtracking, even for
equal fields. The cost here counts calls of the term comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Fields

universe u v
variable {X : Type u} {Y : Type v}
variable {r : X → Y → Prop} {x : X} {xs : List X} {y : Y} {ys : List Y}

open List (SublistForall₂)

theorem tail (h : SublistForall₂ r (x :: xs) ys) : SublistForall₂ r xs ys := by
  induction ys with
  | nil => cases h
  | cons _ rest ih =>
    cases h with
    | cons _ step => exact .cons_right step
    | cons_right step => exact .cons_right (ih step)

theorem take (matchable : r x y) :
    SublistForall₂ r (x :: xs) (y :: ys) ↔ SublistForall₂ r xs ys := by
  constructor
  · intro h
    cases h with
    | cons _ step => exact step
    | cons_right step => exact tail step
  · exact .cons matchable

theorem skip (miss : ¬r x y) :
    SublistForall₂ r (x :: xs) (y :: ys) ↔ SublistForall₂ r (x :: xs) ys := by
  constructor
  · intro h
    cases h with
    | cons fits _ => exact (miss fits).elim
    | cons_right step => exact step
  · exact .cons_right

/-- Count a comparison only when both lists have a head. -/
def scan (fits : X → Y → Bool) : List X → List Y → Bool × ℕ
  | [], _ => (true, 0)
  | _ :: _, [] => (false, 0)
  | x :: xs, y :: ys =>
    let result := scan fits (if fits x y then xs else x :: xs) ys
    (result.1, result.2 + 1)

theorem greedy (fits : X → Y → Bool) (reflects : ∀ a b, fits a b = true ↔ r a b)
    (xs : List X) (ys : List Y) :
    ((scan fits xs ys).1 = true ↔ SublistForall₂ r xs ys) ∧ (scan fits xs ys).2 ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨iff_of_true rfl .nil, le_rfl⟩
    | cons => exact ⟨⟨by simp [scan], fun e => by cases e⟩, le_rfl⟩
  | cons y ys ih =>
    cases xs with
    | nil => exact ⟨iff_of_true rfl .nil, Nat.zero_le _⟩
    | cons x xs =>
      rw [scan, List.length_cons]
      by_cases good : fits x y = true
      · rw [ite_eq_left good, take ((reflects x y).mp good)]
        exact ⟨(ih xs).1, Nat.succ_le_succ (ih xs).2⟩
      · rw [ite_eq_right good, skip (mt (reflects x y).mpr good)]
        exact ⟨(ih _).1, Nat.succ_le_succ (ih _).2⟩

/-- Read an ordered choice of positions out of the inductive witness. -/
theorem positions {m n : ℕ} {a : Fin m → X} {b : Fin n → Y}
    (h : SublistForall₂ r (List.ofFn a) (List.ofFn b)) :
    ∃ e : Fin m → Fin n, StrictMono e ∧ ∀ i, r (a i) (b (e i)) := by
  obtain ⟨zs, paired, sub⟩ := List.sublistForall₂_iff.mp h
  obtain ⟨f, eq⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  have left : zs.length = m := paired.length_eq.symm.trans List.length_ofFn
  let e (i : Fin m) : Fin n := Fin.cast List.length_ofFn (f (Fin.cast left.symm i))
  refine ⟨e, fun i j lt => ?_, fun i => ?_⟩
  · exact f.strictMono (show Fin.cast left.symm i < Fin.cast left.symm j from lt)
  have both := paired.get (Fin.cast (List.length_ofFn (f := a)).symm i).isLt (Fin.cast left.symm i).isLt
  have same := eq (Fin.cast left.symm i)
  change r ((List.ofFn a).get (Fin.cast List.length_ofFn.symm i)) (zs.get (Fin.cast left.symm i)) at both
  rw [same] at both
  simpa [e, List.get_eq_getElem] using! both

theorem selected {m n : ℕ} {a : Fin m → X} {b : Fin n → Y}
    {e : Fin m → Fin n} (order : StrictMono e) (parts : ∀ i, r (a i) (b (e i))) :
    SublistForall₂ r (List.ofFn a) (List.ofFn b) := by
  let c (i : Fin m) := b (e i)
  apply List.sublistForall₂_iff.mpr
  refine ⟨List.ofFn c, List.forall₂_iff_get.mpr ⟨by simp, ?_⟩, ?_⟩
  · intro i hx _
    simpa [List.get_eq_getElem, c] using parts ⟨i, by simpa using hx⟩
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let f (i : Fin (List.ofFn c).length) : Fin (List.ofFn b).length :=
    Fin.cast List.length_ofFn.symm (e (Fin.cast List.length_ofFn i))
  have mono : StrictMono f := fun i j h => order (show
    Fin.cast (List.length_ofFn (f := c)) i < Fin.cast List.length_ofFn j from h)
  refine ⟨OrderEmbedding.ofStrictMono f mono, fun i => ?_⟩
  change (List.ofFn c).get i = (List.ofFn b).get (f i)
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rfl

end Mettapedia.GSLT.Compilation.BottomUp.Fields
