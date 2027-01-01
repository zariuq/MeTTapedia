module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Basic

/-!
# Keeping an unconstrained result as a parameter

An open answer may consist of a constructor expression together with a
parameter that the expression mentions. The parameter is part of the
query. A caller can refine it after receiving the answer. Only the
expression needs to be built. In particular, constructing a list segment
does not require manufacturing its tail or searching for its value.

A context can mention the parameter more than once. We compare the source
equations with plugging the caller's value, including subsequent
observations and ordered retries. The attainable state bound counts
independent parameter values when the parameter itself is observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FreeParameters

variable {X V A : Type}

/-- A context may be composed from arbitrary total constructors. -/
inductive Context (X V : Type) where
  | param (get : X → V)
  | const (a : V)
  | map (f : V → V) (part : Context X V)
  | build (f : V → V → V) (left right : Context X V)

def plug (x : X) : Context X V → V
  | .param get => get x
  | .const a => a
  | .map f a => f (plug x a)
  | .build f a b => f (plug x a) (plug x b)

/-- Existential intermediate variables give the relational reading
of the context, before deciding which fields to supply first. -/
def equations (x : X) : Context X V → V → Prop
  | .param get, y => y = get x
  | .const a, y => y = a
  | .map f a, y => ∃ u, equations x a u ∧ y = f u
  | .build f a b, y =>
      ∃ u v, equations x a u ∧ equations x b v ∧ y = f u v

theorem graph (x : X) (c : Context X V) (y : V) :
    equations x c y ↔ y = plug x c := by
  induction c generalizing y with
  | param | const => rfl
  | map f a ih => simp [equations, ih, plug]
  | build f a b ih ig => simp [equations, ih, ig, plug]

theorem unforced (x : X) (c : Context X V) : ∃! y, equations x c y := by
  exact ⟨_,(graph x c _).mpr rfl,fun _ h => (graph x c _).mp h⟩

/-- All refinements on the original parameter, in the same order. -/
theorem refinements (c : Context X V) (xs : List X) (observe : X → V → List A) :
    xs.flatMap (fun x => observe x (unforced x c).choose) =
      xs.flatMap (fun x => observe x (plug x c)) := by
  apply congrArg (fun f => xs.flatMap f)
  funext x
  exact congrArg (observe x) ((graph x c _).mp (unforced x c).choose_spec.left)

/-- Composition for an arbitrary sequence of layers around a seed,
allowing sharing between a layer and the seed. -/
def surround (step : A → V → V) : List A → Context X V → Context X V
  | [], c => c
  | a :: rest, c => .map (step a) (surround step rest c)

theorem accumulated (step : A → V → V) (xs : List A) (c : Context X V) (x : X) :
    plug x (surround step xs c) = xs.foldr step (plug x c) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [surround, plug, ih]

theorem segment (xs tail : List A) (answer : List A) :
    equations tail (surround List.cons xs (.param id)) answer ↔ answer = xs ++ tail := by
  rw [graph, accumulated]
  simp [plug]

/-- Every representation of an open answer that supports both
observations must distinguish all possible parameter values. -/
theorem necessary [Fintype X] {C : Type} [Fintype C]
    (encode : X → C) (result : C → V × X)
    (visible : ∀ x, (result (encode x)).2 = x) :
    Fintype.card X ≤ Fintype.card C := by
  apply Fintype.card_le_of_injective encode
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (fun z => (result z).2) encode from visible)

/-- Retaining the parameter itself attains that bound. The very same
context can be used after each refinement. -/
theorem attains (c : Context X V) :
    ∃ read : X → V × X, ∀ x, equations x c (read x).1 ∧ (read x).2 = x :=
  ⟨fun x => (plug x c, x), fun x => ⟨(graph x c _).mpr rfl,rfl⟩⟩

theorem independent_bits (n : Nat) {C : Type} [Fintype C]
    (encode : (Fin n → Bool) → C) (result : C → V × (Fin n → Bool))
    (visible : ∀ x, (result (encode x)).2 = x) :
    2 ^ n ≤ Fintype.card C := by
  simpa [Fintype.card_fun] using necessary encode result visible

/-- Imposing a single additional test on the tail can invalidate the
parameter interpretation, even for an empty prefix. -/
theorem constrained_tail :
    let c : Context (List Nat) (List Nat) := .param id
    equations [1] c [1] ∧ ¬ ∃ y, equations [1] c y ∧ y = [] := by
  simp [equations]

end Mettapedia.Machines.FreeParameters
