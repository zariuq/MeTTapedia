module

public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
public import Mettapedia.OSLF.MeTTaIL.PremiseScope

/-!
# Exact dependencies of an occurrence

A term can ignore part of its declared telescope. Reading it at two
different argument tuples gives the same syntax exactly when the two
assignments agree on every index that the body reads. The first
disagreement gives a finite counterexample. A collection contributes
the reads of all its members in order, including repeated positions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax ContextSubstitution
open Substitution (liftBVars liftBVars_injective lowerBVars?_eq_some_iff)
open CaptureBindingSpec (shiftAssignment substitute_shiftAssignment)
open ReferenceStep (moveBVars)

/-- Dismiss bound indices and adjust the surviving ambient ones. -/
def outside (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filterMap fun i => if i < k then none else some (i - k)

mutual
def reads : Pattern → List ℕ
  | .bvar i => [i]
  | .fvar _ => []
  | .apply _ xs | .collection _ xs _ => readList xs
  | .lambda _ t => outside 1 (reads t)
  | .multiLambda k _ t => outside k (reads t)
  | .subst t u => outside 1 (reads t) ++ reads u

def readList : List Pattern → List ℕ
  | [] => []
  | x :: xs => reads x ++ readList xs
end

def Agree (xs : List ℕ) (a b : Assignment) : Prop :=
  ∀ i ∈ xs, a i = b i

theorem agree_append (xs ys : List ℕ) (a b : Assignment) :
    Agree (xs ++ ys) a b ↔ Agree xs a b ∧ Agree ys a b := by
  simp [Agree, or_imp, forall_and]

theorem agree_lift (k : ℕ) (xs : List ℕ) (a b : Assignment) :
    Agree xs (lift k a) (lift k b) ↔ Agree (outside k xs) a b := by
  constructor
  · intro h j hj
    obtain ⟨i, hi, hit⟩ := List.mem_filterMap.mp hj
    by_cases small : i < k
    · simp [small] at hit
    simp only [small, ↓reduceIte, Option.some.injEq] at hit
    subst j
    have eq := h i hi
    simp only [lift, small, ↓reduceIte] at eq
    exact liftBVars_injective 0 k eq
  · intro h i hi
    by_cases small : i < k
    · simp [lift, small]
    have used : i - k ∈ outside k xs := List.mem_filterMap.mpr ⟨i, hi, by simp [small]⟩
    simp only [lift, small, ↓reduceIte, h _ used]

mutual
theorem substitute_eq_iff (a b : Assignment) : ∀ p : Pattern,
    substitute a p = substitute b p ↔ Agree (reads p) a b
  | .bvar i => by simp [substitute, reads, Agree]
  | .fvar x => by simp [substitute, reads, Agree]
  | .apply c xs => by
      rw [reads, substitute, substitute, Pattern.apply.injEq, substituteList_eq_iff]
      simp
  | .collection k xs r => by
      rw [reads, substitute, substitute, Pattern.collection.injEq, substituteList_eq_iff]
      simp
  | .lambda x t => by
      rw [reads, substitute, substitute, Pattern.lambda.injEq, substitute_eq_iff, agree_lift]
      simp
  | .multiLambda n ns t => by
      rw [reads, substitute, substitute, Pattern.multiLambda.injEq, substitute_eq_iff, agree_lift]
      simp
  | .subst t u => by
      rw [reads, substitute, substitute, Pattern.subst.injEq, substitute_eq_iff, agree_lift,
        substitute_eq_iff, agree_append]
termination_by structural p => p

theorem substituteList_eq_iff (a b : Assignment) : ∀ ps : List Pattern,
    substituteList a ps = substituteList b ps ↔ Agree (readList ps) a b
  | [] => by simp [substituteList, readList, Agree]
  | t :: ts => by
      rw [readList, substituteList, substituteList, List.cons.injEq, substitute_eq_iff,
        substituteList_eq_iff, agree_append]
termination_by structural ps => ps
end

/-- Look only at the input indices. A negative decision points at a
position where the two assignments actually give different values. -/
def conflict (p : Pattern) (a b : Assignment) : Option ℕ :=
  (reads p).find? fun i => decide (a i ≠ b i)

theorem conflict_none (p : Pattern) (a b : Assignment) :
    conflict p a b = none ↔ substitute a p = substitute b p := by
  simp [conflict, List.find?_eq_none, substitute_eq_iff, Agree]

theorem conflict_some {p : Pattern} {a b : Assignment} {i : ℕ}
    (h : conflict p a b = some i) :
    i ∈ reads p ∧ a i ≠ b i ∧ substitute a p ≠ substitute b p := by
  unfold conflict at h
  have different := List.find?_some h
  have neq : a i ≠ b i := of_decide_eq_true different
  have read := List.mem_of_find?_eq_some h
  exact ⟨read, neq, fun eq => neq ((substitute_eq_iff a b p).mp eq i read)⟩

def raised (n : ℕ) (σ : Assignment) : Assignment := fun i => liftBVars 0 n (σ i)

theorem substitute_raised (n : ℕ) (σ : Assignment) (p : Pattern) :
    substitute (raised n σ) p = liftBVars 0 n (substitute σ p) := by
  rw [← substitute_shiftAssignment, substitute_comp]
  exact congrArg (fun x => substitute x p) (funext fun i => (substitute_shiftAssignment (σ i) 0 n).symm)

/-- The raw convention lifts by the nonnegative depth difference.
For an outward move this is zero. -/
theorem raw_agreement (capture use : ℕ) (p : Pattern) (a b : Assignment) :
    liftBVars 0 (use - capture) (substitute a p) = substitute b p ↔
      Agree (reads p) (raised (use - capture) a) b := by
  rw [← substitute_raised, substitute_eq_iff]

/-- An outward movement can fail. The exact test compares both
occurrences in the larger of their two contexts. -/
def moveConflict (capture use : ℕ) (p : Pattern) (a b : Assignment) : Option ℕ :=
  if capture ≤ use then conflict p (raised (use - capture) a) b
  else conflict p (raised (capture - use) b) a

theorem move_iff (capture use : ℕ) (p : Pattern) (a b : Assignment) :
    moveBVars capture use (substitute a p) = some (substitute b p) ↔
      moveConflict capture use p a b = none := by
  by_cases le : capture ≤ use
  · simp only [moveBVars, moveConflict, le, ↓reduceIte, Option.some.injEq, conflict_none, substitute_raised]
  · simp only [moveBVars, moveConflict, le, ↓reduceIte, lowerBVars?_eq_some_iff, conflict_none, substitute_raised]

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
