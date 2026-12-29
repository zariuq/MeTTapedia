module

public import Mettapedia.Languages.MeTTa.HE.LetChainResumption
public import Mettapedia.Languages.MeTTa.PeTTa.BindingForms
public import Mettapedia.Languages.ProcessCalculi.Common.VisibleSolutions

/-!
# Continuations for the ordered answers of MeTTa let

A consumer sees an ordered list, including repeated occurrences. Bindings
travel in HE's result pairs. In PeTTa each matched environment contributes
its own list. These laws concern completed answers. They make no exchange
of effects, progress or run-time cost.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.LetContinuations

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

/-- Send every occurrence to the continuation, preserving its position. -/
def deliver (xs : List A) (next : A → List B) : List B := xs.flatMap next

/-- Singletons recover the input list, including order and multiplicity. -/
theorem faithful (xs ys : List A) :
    (∀ k : A → List A, deliver xs k = deliver ys k) ↔ xs = ys := by
  constructor
  · intro h
    simpa [deliver] using h (fun x => [x])
  · rintro rfl _
    rfl

theorem deliver_bind (xs : List A) (f : A → List B) (k : B → List C) :
    deliver (xs.flatMap f) k = deliver xs (fun x => deliver (f x) k) :=
  List.flatMap_assoc

/-- Continuations interpret a producer at result type R. For the ordered
reading, specialize R to a list. A body can still use its lexical argument. -/
def Represents (xs : List A) (p : (A → List C) → List C) : Prop :=
  ∀ k, p k = deliver xs k

/-- The higher-order let clause preserves representation. In particular
it does not require the body to have exactly one answer. -/
theorem Represents.bind {xs : List A} {ys : A → List B}
    {p : (A → List C) → List C} {body : A → (B → List C) → List C}
    (source : Represents xs p) (bodies : ∀ x, Represents (ys x) (body x)) :
    Represents (xs.flatMap ys) (fun k => p (fun x => body x k)) := by
  intro k
  exact (source (fun x => body x k)).trans
    ((congrArg (deliver xs) (funext fun x => bodies x k)).trans (deliver_bind xs ys k).symm)

/-- This is the observation at which equality of continuation terms
implies equality of actual answer sequences, in both directions. -/
theorem represents_iff_same_answers {xs ys : List A} {p q : (A → List A) → List A}
    (left : Represents xs p) (right : Represents ys q) : p = q ↔ xs = ys := by
  rw [funext_iff, ← faithful]
  exact forall_congr' fun k => by rw [left k, right k]

open Mettapedia.Languages.ProcessCalculi

/-- If the visible sequence is unchanged, every consumer that uses just
that view receives the same ordered answers, even with private state. -/
theorem deliver_of_visible_eq (view : A → B) {xs ys : List A}
    (same : xs.map view = ys.map view) (k : A → List C)
    (locality : ∀ x y, view x = view y → k x = k y) :
    deliver xs k = deliver ys k := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [deliver]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      exact congrArg₂ List.append (locality x y head) (ih tail)

/-- Returning the visible value once detects every lost or reordered occurrence. -/
theorem visible_eq_iff (view : A → B) (xs ys : List A) :
    xs.map view = ys.map view ↔ ∀ k : A → List B,
      (∀ x y, view x = view y → k x = k y) → deliver xs k = deliver ys k := by
  refine ⟨fun same => deliver_of_visible_eq view same, fun all => ?_⟩
  have single (zs : List A) : deliver zs (fun x => [view x]) = zs.map view := by
    induction zs <;> simp_all [deliver]
  rw [← single xs, ← single ys]
  exact all _ fun _ _ h => congrArg (fun b => [b]) h

/-- Erasing a completed pure binding replaces its output by the incoming
state once. The result is exact for every caller restricted to this view. -/
theorem erase_binding_iff (view : A → B) (before : A) (after : List A) :
    (∀ k : A → List B, (∀ x y, view x = view y → k x = k y) →
      deliver after k = k before) ↔
      ∃ s, after = [s] ∧ view s = view before := by
  have unit (k : A → List B) : deliver [before] k = k before := by simp [deliver]
  have criterion := (visible_eq_iff view after [before]).symm
  simp only [unit] at criterion
  rw [criterion]
  cases after with
  | nil => simp
  | cons a rest => simp [and_comm]

/-- Keeping every possibility is the set-level consequence. -/
theorem preserves_visible_solutions (view : A → B) {xs ys : List A}
    (same : xs.map view = ys.map view) :
    VisibleSolutions.Preserves (fun x y => view x = view y) (· ∈ xs) (· ∈ ys) := by
  intro x hx
  exact List.mem_map.mp (same ▸ List.mem_map_of_mem (f := view) hx)

/-- Two copies still represent the same visible possibilities as one.
An unused binding with these answers cannot be erased. -/
theorem duplicate_separation (view : A → B) (s : A) :
    VisibleSolutions.Preserves (fun x y => view x = view y) (· ∈ [s]) (· ∈ [s, s]) ∧
    VisibleSolutions.Preserves (fun x y => view x = view y) (· ∈ [s, s]) (· ∈ [s]) ∧
    ¬ (∀ k : A → List B, (∀ x y, view x = view y → k x = k y) →
      deliver [s, s] k = k s) := by
  rw [erase_binding_iff]
  exact ⟨fun x hx => ⟨x, by simpa using hx, rfl⟩,
    fun x hx => ⟨x, by simpa using hx, rfl⟩, by simp⟩

section HE

open HE

/-- Regrouping two HE source frames leaves every ordered consumer unchanged. -/
theorem he_nested (xs : ResultList) (f g : ResultPair → ResultList) (k : ResultPair → List A) :
    deliver (LetChainFrame.run g (.source ⟨LetChainFrame.run f (.source ⟨xs⟩)⟩)) k =
      deliver xs (fun x => deliver (f x) (fun y => deliver (g y) k)) := by
  simp only [LetChainFrame.run_source_eq_flatMap, deliver_bind]

end HE

section PeTTa

open OSLFCore (Atom)
open SubstitutionAlgebra (Subst)
open PeTTa.ValueOccurrences (Program evalIn)
open PeTTa.BindingForms

/-- A matcher may fail or produce several environments. The continuation
runs once on each occurrence returned by each matching environment. -/
theorem petta_deliver (p : Program) (xs : List Atom) (m : Atom → List Subst)
    (b : Atom) (k : Atom → List A) :
    deliver (relationalLet p xs m b) k =
      deliver xs (fun x => deliver (m x) (fun σ => deliver (evalIn p σ b) k)) := by
  simp only [relationalLet, deliver_bind]

/-- The two bodies may use different patterns. The executable occurrence
plan in the inner binding can be replaced by relational evaluation. -/
theorem petta_nested (p : Program) (xs : List Atom) (m n : Atom → List Subst)
    (b c : Atom) (k : Atom → List A) :
    deliver (relationalLet p (materializedLet p xs m b) n c) k =
      deliver xs (fun x => deliver (relationalLet p [x] m b)
        (fun y => deliver (relationalLet p [y] n c) k)) := by
  simp only [materializedLet_eq_relationalLet, petta_deliver]
  simp [deliver]

end PeTTa

theorem multiplicity_matters :
    ∃ k : Nat → List Nat, deliver [0, 0] k ≠ deliver [0] k :=
  ⟨fun x => [x], by decide⟩

theorem order_matters :
    ∃ k : Nat → List Nat, deliver [0, 1] k ≠ deliver [1, 0] k :=
  ⟨fun x => [x], by decide⟩

end Mettapedia.Languages.MeTTa.LetContinuations
