module

public import Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

/-!
# Partial simultaneous substitution at open occurrences

A partial action is defined on a body precisely when it supplies all
indices read by that body. Comparing the actions on variables suffices
for equality on all patterns, even under binders. Movement to a smaller
context has a genuine domain of definition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax ContextSubstitution
open ReferenceStep (moveBVars)
open Substitution (liftBVars liftBVars_zero lowerBVars? lowerBVars?_eq_some_iff)
open CaptureBindingSpec (shiftAssignment substitute_shiftAssignment)

structure PartialAssignment where
  allowed : ℕ → Bool
  image : Assignment

namespace PartialAssignment

variable (σ τ : PartialAssignment)

def act (p : Pattern) : Option Pattern :=
  if (reads p).all σ.allowed then some (substitute σ.image p) else none

@[simp] theorem act_bvar (i : ℕ) :
    σ.act (.bvar i) = if σ.allowed i then some (σ.image i) else none := by
  simp [act, reads, substitute]

@[simp] theorem act_fvar (x : String) : σ.act (.fvar x) = some (.fvar x) := rfl

theorem act_some_iff (p q : Pattern) : σ.act p = some q ↔
    (∀ i ∈ reads p, σ.allowed i = true) ∧ substitute σ.image p = q := by
  simp [act, ite_eq_iff, List.all_eq_true]

theorem act_same {p : Pattern} (agrees : ∀ i ∈ reads p, σ.act (.bvar i) = τ.act (.bvar i)) :
    σ.act p = τ.act p := by
  have same (i : ℕ) (h : i ∈ reads p) :
      σ.allowed i = τ.allowed i ∧ (σ.allowed i = true → σ.image i = τ.image i) := by
    have eq := agrees i h
    cases a : σ.allowed i <;> cases b : τ.allowed i <;> simp [a, b] at eq ⊢
    exact eq
  have allowed : (reads p).all σ.allowed = (reads p).all τ.allowed := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun i hi => by rw [(same i hi).1]
  unfold act
  rw [← allowed]
  split
  · rename_i ok
    apply congrArg some
    exact (substitute_eq_iff _ _ p).mpr (fun i hi => (same i hi).2 (List.all_eq_true.mp ok i hi))
  · rfl

theorem extensional_iff :
    σ.act = τ.act ↔ ∀ i, σ.act (.bvar i) = τ.act (.bvar i) :=
  ⟨fun h i => congrFun h (.bvar i), fun h => funext fun _ => σ.act_same τ (fun i _ => h i)⟩

theorem mapM_eq (xs : List Pattern) :
    xs.mapM σ.act = if (readList xs).all σ.allowed then
      some (substituteList σ.image xs) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ih, act, readList, List.all_append, substituteList]
    cases (reads x).all σ.allowed <;> cases (readList xs).all σ.allowed <;> rfl

theorem collection (k : CollType) (xs : List Pattern) (r : Option String) :
    σ.act (.collection k xs r) = (xs.mapM σ.act).map (fun ys => .collection k ys r) := by
  rw [mapM_eq, act, reads, substitute]
  cases (readList xs).all σ.allowed <;> rfl

/-- Substitution by the predecessor map is defined only for patterns
independent of the discarded variables. -/
def drop (n : ℕ) : PartialAssignment where
  allowed i := decide (n ≤ i)
  image i := .bvar (i - n)

theorem drop_lift (n : ℕ) (p : Pattern) :
    substitute (drop n).image (liftBVars 0 n p) = p := by
  rw [← substitute_shiftAssignment, substitute_comp]
  have cancel : (fun i => substitute (drop n).image (shiftAssignment 0 n i)) = Pattern.bvar := by
    funext i
    simp [drop, substitute, shiftAssignment]
  rw [cancel, substitute_id]

theorem lift_drop_iff (n : ℕ) (p : Pattern) :
    liftBVars 0 n (substitute (drop n).image p) = p ↔ (reads p).all (drop n).allowed := by
  rw [← substitute_raised]
  have exactAt := substitute_eq_iff (raised n (drop n).image) Pattern.bvar p
  rw [substitute_id] at exactAt
  rw [exactAt, List.all_eq_true]
  unfold Agree
  refine forall₂_congr fun i _ => ?_
  simp only [raised, drop, liftBVars, Nat.zero_le, ↓reduceIte, Pattern.bvar.injEq, decide_eq_true_eq]
  omega

theorem drop_exact (n : ℕ) (p : Pattern) : (drop n).act p = lowerBVars? 0 n p := by
  unfold act
  split
  · rename_i ok
    exact (lowerBVars?_eq_some_iff.mpr ((lift_drop_iff n p).mpr ok)).symm
  · rename_i no
    cases h : lowerBVars? 0 n p with
    | none => rfl
    | some q =>
      have eq := lowerBVars?_eq_some_iff.mp h
      apply False.elim
      apply no
      rw [← eq, ← lift_drop_iff, drop_lift]

def raise (n : ℕ) : PartialAssignment where
  allowed _ := true
  image := shiftAssignment 0 n

theorem raise_exact (n : ℕ) (p : Pattern) : (raise n).act p = some (liftBVars 0 n p) := by
  rw [act_some_iff]
  exact ⟨fun _ _ => rfl, substitute_shiftAssignment p 0 n⟩

def movement (source target : ℕ) : PartialAssignment :=
  if source ≤ target then raise (target - source) else drop (source - target)

theorem movement_exact (source target : ℕ) (p : Pattern) :
    (movement source target).act p = moveBVars source target p := by
  rw [movement, moveBVars]
  split
  · exact raise_exact _ _
  · exact drop_exact _ _

theorem movement_ambient {source i : ℕ} (target : ℕ) (ambient : source ≤ i) :
    (movement source target).act (.bvar i) = some (.bvar (target + (i - source))) := by
  rw [movement]
  split
  · simp [raise, shiftAssignment, show i + (target - source) = target + (i - source) by omega]
  · simp [drop, show i - (source - target) = target + (i - source) by omega]
    omega

end PartialAssignment

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
