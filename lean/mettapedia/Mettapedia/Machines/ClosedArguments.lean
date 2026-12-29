module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Closed arguments, private results and later alternatives

A bounded inspection may use cached facts about immutable subgraphs.
A successful inspection certifies every part reachable in the current
view. Building nodes from those parts preserves closure. That permits
groundness tests on intermediate values to be discharged together at
entry to a pure run.

A retry can have a different view. Refuting its result in advance
requires a separate argument about the observations on which it depends.
The list application uses a closed input spine in place of a private
output spine during reversal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ClosedArguments

open Mettapedia.Machines.ReadOnlyQuery

variable {V K S A B : Type*}

structure Graph (V : Type*) where
  bound : V → Bool
  fields : V → List V

/-- A path may revisit a location. -/
inductive Path (g : Graph V) : V → V → Prop
  | here (v) : Path g v v
  | next {v x w} : x ∈ g.fields v → Path g x w → Path g v w

def Closed (g : Graph V) (x : V) : Prop :=
  ∀ y, Path g x y → g.bound y = true

theorem closed_iff (g : Graph V) (x : V) :
    Closed g x ↔ g.bound x = true ∧ ∀ y ∈ g.fields x, Closed g y := by
  constructor
  · intro h
    exact ⟨h x (.here x), fun _ hy z hz => h z (.next hy hz)⟩
  · rintro ⟨h,fields⟩ y path
    cases path with
    | here => exact h
    | next member tail => exact fields _ member _ tail

/-- Each inspected root spends one unit, including a root whose cached
fact lets us skip a whole subtree. Insufficient fuel means no decision. -/
def inspect (g : Graph V) (cached : V → Bool) : Nat → List V → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, x :: xs =>
    if cached x then inspect g cached n xs
    else g.bound x && inspect g cached n (g.fields x ++ xs)

theorem inspect_sound (g : Graph V) (cached : V → Bool)
    (valid : ∀ v, cached v = true → Closed g v) (fuel : Nat) (xs : List V)
    (h : inspect g cached fuel xs = true) : ∀ x ∈ xs, Closed g x := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons => simp [inspect] at h
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [inspect] at h
      split at h
      next already =>
        exact List.forall_mem_cons.mpr ⟨valid x already, ih xs h⟩
      next =>
        obtain ⟨bound,children⟩ := Bool.and_eq_true_iff.mp h
        have all := ih _ children
        simp only [List.mem_append, or_imp, forall_and] at all
        exact List.forall_mem_cons.mpr ⟨(closed_iff _ _).mpr ⟨bound,all.1⟩,all.2⟩

/-- Values obtained solely by following fields or constructing fresh
nodes. The graph includes the fresh nodes, whose fields are fixed. -/
inductive Produced (g : Graph V) (xs : List V) : V → Prop
  | input {x} : x ∈ xs → Produced g xs x
  | part {x y} : Produced g xs x → y ∈ g.fields x → Produced g xs y
  | build {x} : g.bound x = true → (∀ y ∈ g.fields x, Produced g xs y) → Produced g xs x

theorem produced_closed {g : Graph V} {xs : List V} (inputs : ∀ v ∈ xs, Closed g v)
    {x : V} (h : Produced g xs x) : Closed g x := by
  induction h with
  | input member => exact inputs _ member
  | part _ member ih => exact ((closed_iff _ _).mp ih).2 _ member
  | build bound _ ih => exact (closed_iff _ _).mpr ⟨bound,ih⟩

theorem discharge {g : Graph V} {xs : List V} {cached : V → Bool}
    (valid : ∀ v, cached v = true → Closed g v) {fuel : Nat}
    (accepted : inspect g cached fuel xs = true)
    {x : V} (made : Produced g xs x) (yes no : A) [Decidable (Closed g x)] :
    (if Closed g x then yes else no) = yes :=
  ite_eq_left (produced_closed (inspect_sound g cached valid fuel xs accepted) made)

section Retry

/-- Each suspended alternative is paired with the store seen at its retry. -/
abbrev Later (K S A : Type*) := List (Program K S (List A) × (K → S))

def resumed (xs : Later K S A) : List A :=
  xs.flatMap fun p => (run p.2 p.1).answer

def anticipated (initial : K → S) (xs : Later K S A) : List A :=
  xs.flatMap fun p => (run initial p.1).answer

/-- Writes outside the observed keys need no restrictions. Successive
alternatives can read different stores and give repeated answers. -/
theorem stable_retries (initial : K → S) (xs : Later K S A)
    (stable : ∀ p ∈ xs, ∀ r ∈ (run initial p.1).reads, p.2 r.1 = initial r.1) :
    resumed xs = anticipated initial xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have same := run_eq_of_agrees initial p.2 p.1 (fun r hr =>
      (stable p (by simp) r hr).trans (run_agrees initial p.1 r hr))
    have tail := ih (fun q hq => stable q (List.mem_cons_of_mem _ hq))
    simpa [resumed, anticipated, same] using
      congrArg (List.append (run initial p.1).answer) tail

theorem omit_refuted (initial : K → S) (xs : Later K S A) (first : List A)
    (fixed : ∀ p ∈ xs, ∀ r ∈ (run initial p.1).reads, p.2 r.1 = initial r.1)
    (empty : ∀ p ∈ xs, (run initial p.1).answer = []) :
    first ++ resumed xs = first := by
  rw [stable_retries initial xs fixed]
  have no : anticipated initial xs = [] := by
    unfold anticipated
    exact List.flatMap_eq_nil_iff.mpr empty
  simp [no]

def box (n : Nat) : Program Unit Nat (List Nat) :=
  .read () fun value => .pure (if value = n then [value] else [])

theorem permanent_change :
    let later : Later Unit Nat Nat := [(box 2,fun _ => 2)]
    [1] ++ anticipated (fun _ => 1) later = [1] ∧
    [1] ++ resumed later = [1,2] := by
  simp [anticipated, resumed, box, run]

end Retry

section Reversal

/-- Both spines must end together. The witness elements are ignored. -/
def reverseBounded : List A → List A → List B → Option (List A)
  | [], acc, [] => some acc
  | x :: xs, acc, _ :: ys => reverseBounded xs (x :: acc) ys
  | _, _, _ => none

theorem reverse_spec (xs acc : List A) (witness : List B) :
    reverseBounded xs acc witness =
      if xs.length = witness.length then some (xs.reverse ++ acc) else none := by
  induction xs generalizing acc witness with
  | nil => cases witness <;> simp [reverseBounded]
  | cons x xs ih =>
    cases witness with
    | nil => simp [reverseBounded]
    | cons y ys => simp [reverseBounded,ih]

/-- With an initially empty accumulator the output itself has exactly
the required length. Replacing it by the input preserves and reflects
the relation for every possible result. -/
theorem supply_input (xs ys : List A) :
    reverseBounded xs [] ys = some ys ↔ reverseBounded xs [] xs = some ys := by
  simp only [reverse_spec, List.append_nil, ite_true, Option.some.injEq]
  by_cases same : xs.length = ys.length
  · simp [same]
  · have different : xs.reverse ≠ ys := by
      intro eq
      exact same (by rw [← eq, List.length_reverse])
    simp [same, different]

theorem nonempty_accumulator :
    reverseBounded [1] [2] [1,2] = none ∧
    reverseBounded [1] [2] [1] = some [1,2] := by
  simp [reverseBounded]

end Reversal

end Mettapedia.Machines.ClosedArguments
