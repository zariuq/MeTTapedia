module

public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Set.Lattice.Indexed
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Generation

/-!
# Different sorts are different types

In an environment without equations, one that is empty or only declares constants with their types, `Sort v` is a type
of `Sort u` exactly when `v` is the level after `u` (`sort_typing`). That different sorts are not convertible is not
among the proved facts of lean4lean; here it is read off a model.

**Terms denote sets of numbers.** A number codes a finite set and a result, so that a set of numbers acts as a
function: it gives a result where the argument contains the finite set (`apply`). Every function that finds each result
in finitely many elements of its argument is given by such a set (`graph`, `apply_graph`).

**Types denote closure operations** (`IsClosure`), and the elements of a type are the sets to which it adds nothing.
There is a type of functions (`functions`), a type with a single element, the set of all numbers, and a type of all
types, which is an element of itself (`types`, `types_iff`).

**A cut separates the sorts.** The sorts of a level below the cut are types with a single element, and all others are
the type of all types (`value`). For every cut above the propositions the rules of the core hold (`sound`): proofs of
a proposition are equal, since a proposition has a single element, and functions into such types make such a type. All
types have an element in common, so every context has values and every constant has one. With the cut between two
levels, their sorts have different values (`sort_injective`). With the cut just above the propositions, `Prop` has a
single element and `Type` has more; then `Prop → Type` is not a type of functions on `Type`, and
`(fun _ : Prop => Prop) Prop` has no type (`prop_not_argument`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Sorts

open Lean4Lean

/-! ## Sets of numbers as functions -/

/-- A number codes a finite set of numbers and a number. -/
def code : Finset ℕ × ℕ ≃ ℕ := Denumerable.eqv _

/-- **A set of numbers as a function**: it gives `m` where the argument contains `s`, when it contains the code of `s`
and `m`. -/
def apply (f x : Set ℕ) : Set ℕ := {m | ∃ s : Finset ℕ, ↑s ⊆ x ∧ code (s, m) ∈ f}

/-- The set that acts as a function. -/
def graph (F : Set ℕ → Set ℕ) : Set ℕ := {k | (code.symm k).2 ∈ F ↑(code.symm k).1}

/-- A function that finds each result in finitely many elements of its argument. -/
def Finitary (F : Set ℕ → Set ℕ) : Prop := ∀ x m, m ∈ F x ↔ ∃ s : Finset ℕ, ↑s ⊆ x ∧ m ∈ F ↑s

theorem mem_graph {F : Set ℕ → Set ℕ} {s : Finset ℕ} {m : ℕ} : code (s, m) ∈ graph F ↔ m ∈ F ↑s := by
  simp [graph]

theorem apply_graph {F : Set ℕ → Set ℕ} (finitary : Finitary F) (x : Set ℕ) : apply (graph F) x = F x := by
  ext m
  simp only [apply, Set.mem_ofPred_eq, mem_graph, finitary x m]

theorem apply_mono (f : Set ℕ) {x y : Set ℕ} (inside : x ⊆ y) : apply f x ⊆ apply f y :=
  fun _ ⟨s, sub, found⟩ => ⟨s, sub.trans inside, found⟩

namespace Finitary

theorem mono {F : Set ℕ → Set ℕ} (finitary : Finitary F) {x y : Set ℕ} (inside : x ⊆ y) : F x ⊆ F y := fun m found => by
  obtain ⟨s, sub, found⟩ := (finitary x m).mp found
  exact (finitary y m).mpr ⟨s, sub.trans inside, found⟩

theorem const (c : Set ℕ) : Finitary fun _ => c := fun _ _ =>
  ⟨fun found => ⟨∅, by simp, found⟩, fun ⟨_, _, found⟩ => found⟩

theorem id : Finitary fun x => x := fun _ m =>
  ⟨fun found => ⟨{m}, by simpa using found, by simp⟩, fun ⟨_, sub, found⟩ => sub found⟩

/-- Finitely many results are found in finitely many elements. -/
theorem finite {F : Set ℕ → Set ℕ} (finitary : Finitary F) {x : Set ℕ} (s : Finset ℕ) (inside : ↑s ⊆ F x) :
    ∃ t : Finset ℕ, ↑t ⊆ x ∧ ↑s ⊆ F ↑t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert k s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at inside
    obtain ⟨t, sub, found⟩ := ih inside.2
    obtain ⟨t', sub', found'⟩ := (finitary x k).mp inside.1
    refine ⟨t ∪ t', by simp [sub, sub'], ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff, Finset.coe_union]
    exact ⟨finitary.mono Set.subset_union_right found', found.trans (finitary.mono Set.subset_union_left)⟩

theorem apply {f a : Set ℕ → Set ℕ} (function : Finitary f) (argument : Finitary a) :
    Finitary fun x => Sorts.apply (f x) (a x) := fun x m => by
  constructor
  · rintro ⟨s, sub, found⟩
    obtain ⟨t, inside, found⟩ := (function x _).mp found
    obtain ⟨t', inside', sub⟩ := argument.finite s sub
    refine ⟨t ∪ t', by simp [inside, inside'], s, ?_, ?_⟩
    · exact sub.trans (argument.mono (by simp))
    · exact function.mono (by simp) found
  · rintro ⟨t, inside, s, sub, found⟩
    exact ⟨s, sub.trans (argument.mono inside), function.mono inside found⟩

theorem graph {G : Set ℕ → Set ℕ → Set ℕ} (each : ∀ y, Finitary fun x => G x y) :
    Finitary fun x => Sorts.graph (G x) := fun x _ => each _ x _

theorem union {F G : Set ℕ → Set ℕ} (first : Finitary F) (second : Finitary G) : Finitary fun x => F x ∪ G x :=
  fun x m => by
    simp only [Set.mem_union, first x m, second x m]
    exact ⟨fun | .inl ⟨s, sub, found⟩ => ⟨s, sub, .inl found⟩ | .inr ⟨s, sub, found⟩ => ⟨s, sub, .inr found⟩,
      fun | ⟨s, sub, .inl found⟩ => .inl ⟨s, sub, found⟩ | ⟨s, sub, .inr found⟩ => .inr ⟨s, sub, found⟩⟩

theorem iUnion {F : ℕ → Set ℕ → Set ℕ} (each : ∀ n, Finitary (F n)) : Finitary fun x => ⋃ n, F n x := fun x m => by
  simp only [Set.mem_iUnion, (each _) x m]
  exact ⟨fun ⟨n, s, sub, found⟩ => ⟨s, sub, n, found⟩, fun ⟨s, sub, n, found⟩ => ⟨n, s, sub, found⟩⟩

end Finitary

/-! ## Types as closure operations -/

/-- **A type** is a closure operation, given by its graph. Its elements are the sets to which it adds nothing. -/
structure IsClosure (a : Set ℕ) : Prop where
  given : graph (apply a) = a
  extends_ : ∀ x, x ⊆ apply a x
  idempotent : ∀ x, apply a (apply a x) = apply a x

/-- The set of all numbers is the function with only this result. -/
@[simp] theorem apply_univ (x : Set ℕ) : apply Set.univ x = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨∅, by simp, trivial⟩

@[simp] theorem graph_univ : graph (fun _ => Set.univ) = Set.univ := Set.eq_univ_of_forall fun _ => trivial

/-- As a type, the set of all numbers has a single element, itself. -/
theorem single : IsClosure Set.univ where
  given := by simp [show apply Set.univ = fun _ => Set.univ from funext apply_univ]
  extends_ x := by simp
  idempotent x := by simp

/-- Every type has the set of all numbers as an element. -/
theorem IsClosure.inhabited {a : Set ℕ} (closed : IsClosure a) : apply a Set.univ = Set.univ :=
  Set.univ_subset_iff.mp (closed.extends_ _)

/-- **The type of functions** from the elements of `a` to those of a family of types. -/
def functions (a : Set ℕ) (b : Set ℕ → Set ℕ) : Set ℕ :=
  graph fun f => graph fun x => apply (b (apply a x)) (apply f (apply a x))

section Functions

variable {a : Set ℕ} {b : Set ℕ → Set ℕ}

theorem apply_functions (f : Set ℕ) :
    apply (functions a b) f = graph fun x => apply (b (apply a x)) (apply f (apply a x)) :=
  apply_graph (.graph fun _ => .apply (.const _) (.apply .id (.const _))) f

theorem inner_finitary (family : Finitary b) (f : Set ℕ) :
    Finitary fun x => apply (b (apply a x)) (apply f (apply a x)) := by
  have argument : Finitary fun x => apply a x := .apply (.const _) .id
  refine .apply (fun x m => ?_) (.apply (.const _) argument)
  constructor
  · intro found
    obtain ⟨s, sub, found⟩ := (family _ m).mp found
    obtain ⟨t, inside, sub⟩ := argument.finite s sub
    exact ⟨t, inside, family.mono sub found⟩
  · rintro ⟨t, inside, found⟩
    exact family.mono (argument.mono inside) found

/-- An element of a type of functions is determined by what it gives on the elements of the domain. -/
theorem apply_of_mem (family : Finitary b) {f : Set ℕ} (function : apply (functions a b) f = f) (x : Set ℕ) :
    apply f x = apply (b (apply a x)) (apply f (apply a x)) := by
  conv_lhs => rw [← function, apply_functions, apply_graph (inner_finitary family f)]

/-- An element of a type of functions gives elements of the family. -/
theorem apply_mem (family : Finitary b) {f x : Set ℕ} (function : apply (functions a b) f = f)
    (argument : apply a x = x) : apply (b x) (apply f x) = apply f x := by
  have found := apply_of_mem family function x
  rw [argument] at found
  exact found.symm

theorem functions_closed (domain : IsClosure a) (family : Finitary b)
    (codomain : ∀ x, apply a x = x → IsClosure (b x)) : IsClosure (functions a b) where
  given := by
    rw [show apply (functions a b) = _ from funext apply_functions]
    rfl
  extends_ f k found := by
    obtain ⟨⟨s, m⟩, rfl⟩ := code.surjective k
    rw [apply_functions, mem_graph]
    exact (codomain _ (domain.idempotent ↑s)).extends_ _
      (apply_mono f (domain.extends_ _) ⟨s, subset_rfl, found⟩)
  idempotent f := by
    rw [apply_functions, apply_functions]
    congr 1
    funext x
    rw [apply_graph (inner_finitary family f), domain.idempotent, (codomain _ (domain.idempotent x)).idempotent]

end Functions

/-! ## The type of all types -/

/-- What `a` adds to `x` in some steps. -/
def stage (a x : Set ℕ) : ℕ → Set ℕ
  | 0 => x
  | n + 1 => stage a x n ∪ apply a (stage a x n)

/-- **The closure operation that a set generates**: what it adds in any number of steps. -/
def closure (a x : Set ℕ) : Set ℕ := ⋃ n, stage a x n

section Closure

variable {a x : Set ℕ}

theorem closure_finitary {f g : Set ℕ → Set ℕ} (first : Finitary f) (second : Finitary g) :
    Finitary fun x => closure (f x) (g x) :=
  .iUnion fun n => by
    induction n with
    | zero => exact second
    | succ n ih => exact ih.union (first.apply ih)

theorem subset_closure : x ⊆ closure a x := Set.subset_iUnion (stage a x) 0

theorem apply_closure : apply a (closure a x) ⊆ closure a x := by
  rintro m ⟨s, sub, found⟩
  have reached : ∃ n, ↑s ⊆ stage a x n := by
    clear found
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert k s _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      obtain ⟨n, inside⟩ := ih sub.2
      obtain ⟨n', member⟩ := Set.mem_iUnion.mp sub.1
      have rising : Monotone (stage a x) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
      refine ⟨max n n', ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨rising (Nat.le_max_right n n') member, inside.trans (rising (Nat.le_max_left n n'))⟩
  obtain ⟨n, inside⟩ := reached
  exact Set.mem_iUnion.mpr ⟨n + 1, .inr ⟨s, inside, found⟩⟩

theorem closure_least {y : Set ℕ} (inside : x ⊆ y) (closed : apply a y ⊆ y) : closure a x ⊆ y :=
  Set.iUnion_subset fun n => by
    induction n with
    | zero => exact inside
    | succ n ih => exact Set.union_subset ih ((apply_mono a ih).trans closed)

variable (a) in
theorem apply_graph_closure (x : Set ℕ) : apply (graph (closure a)) x = closure a x :=
  apply_graph (closure_finitary (.const a) .id) x

variable (a) in
theorem closure_closed : IsClosure (graph (closure a)) where
  given := by rw [show apply (graph (closure a)) = closure a from funext (apply_graph_closure a)]
  extends_ x := by
    rw [apply_graph_closure]
    exact subset_closure
  idempotent x := by
    rw [apply_graph_closure, apply_graph_closure]
    exact (closure_least subset_rfl apply_closure).antisymm subset_closure

end Closure

/-- **The type of all types**: it takes a set to the closure operation that the set generates. -/
def types : Set ℕ := graph fun a => graph (closure a)

theorem apply_types (a : Set ℕ) : apply types a = graph (closure a) :=
  apply_graph (.graph fun y => closure_finitary .id (.const y)) a

/-- **Its elements are the types.** -/
theorem types_iff {a : Set ℕ} : apply types a = a ↔ IsClosure a := by
  rw [apply_types]
  refine ⟨fun same => same ▸ closure_closed a, fun closed => ?_⟩
  have same : closure a = apply a := funext fun x =>
    (closure_least (closed.extends_ x) (closed.idempotent x).le).antisymm
      ((apply_mono a subset_closure).trans apply_closure)
  rw [same, closed.given]

/-- It is a type itself, hence an element of itself. -/
theorem types_closed : IsClosure types where
  given := by
    rw [show apply types = _ from funext apply_types]
    rfl
  extends_ a k found := by
    obtain ⟨⟨s, m⟩, rfl⟩ := code.surjective k
    rw [apply_types, mem_graph]
    exact apply_closure (apply_mono a subset_closure ⟨s, subset_rfl, found⟩)
  idempotent a := by
    have same := types_iff.mpr (closure_closed a)
    rwa [← apply_types] at same

/-- The operation that adds nothing, as an element of the type of all types, is not the set of all numbers. -/
theorem apply_types_empty : apply types ∅ ≠ Set.univ := by
  intro same
  have found : code (∅, 0) ∈ apply types ∅ := same ▸ trivial
  rw [apply_types, mem_graph] at found
  exact closure_least (y := ∅) (by simp) (fun _ ⟨_, _, impossible⟩ => impossible.elim) found

theorem types_ne_univ : types ≠ Set.univ := fun same => apply_types_empty (by rw [same, apply_univ])

/-! ## The values of terms -/

/-- Values for the variables, with one more for the innermost. -/
def push (x : Set ℕ) (ρ : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => x
  | i + 1 => ρ i

/-- **The value of a term**, at values of the level parameters and of the variables. The sorts of a level below `cut`
have a single element, and the others are the type of all types. Every constant denotes the element that all types
have. -/
def value (cut : ℕ) (ns : List ℕ) : VExpr → (ℕ → Set ℕ) → Set ℕ
  | .bvar i, ρ => ρ i
  | .sort u, _ => if u.eval ns < cut then Set.univ else types
  | .const _ _, _ => Set.univ
  | .app f x, ρ => apply (value cut ns f ρ) (value cut ns x ρ)
  | .lam A b, ρ => graph fun x => value cut ns b (push (apply (value cut ns A ρ) x) ρ)
  | .forallE A B, ρ => functions (value cut ns A ρ) fun x => value cut ns B (push x ρ)

variable {cut : ℕ} {ns : List ℕ}

theorem push_finitary {F : Set ℕ → Set ℕ} {E : Set ℕ → ℕ → Set ℕ} (first : Finitary F)
    (rest : ∀ i, Finitary fun x => E x i) : ∀ i, Finitary fun x => push (F x) (E x) i
  | 0 => first
  | i + 1 => rest i

/-- A value finds each of its elements in finitely many elements of the values of the variables. -/
theorem value_finitary : ∀ (e : VExpr) {E : Set ℕ → ℕ → Set ℕ}, (∀ i, Finitary fun x => E x i) →
    Finitary fun x => value cut ns e (E x)
  | .bvar i, _, each => each i
  | .sort _, _, _ | .const _ _, _, _ => .const _
  | .app f x, _, each => .apply (value_finitary f each) (value_finitary x each)
  | .lam A b, _, each => .graph fun y =>
      value_finitary b (push_finitary (.apply (value_finitary A each) (.const y)) each)
  | .forallE A B, _, each => .graph fun f => .graph fun y =>
      have argument := Finitary.apply (value_finitary A each) (.const y)
      .apply (value_finitary B (push_finitary argument each)) (.apply (.const f) argument)

/-- A value depends in this way on the innermost variable. -/
theorem family_finitary (B : VExpr) (ρ : ℕ → Set ℕ) : Finitary fun x => value cut ns B (push x ρ) :=
  value_finitary B (push_finitary .id fun _ => .const _)

/-- A function gives the value of its body, at the element of its domain that the argument generates. -/
theorem apply_lam (A b : VExpr) (ρ : ℕ → Set ℕ) (x : Set ℕ) :
    apply (value cut ns (.lam A b) ρ) x = value cut ns b (push (apply (value cut ns A ρ) x) ρ) :=
  apply_graph (F := fun x => value cut ns b (push (apply (value cut ns A ρ) x) ρ))
    (value_finitary b (push_finitary (E := fun _ => ρ) (.apply (.const _) .id) fun i => .const (ρ i))) x

theorem value_liftN (n : ℕ) : ∀ (e : VExpr) (k : ℕ) (ρ : ℕ → Set ℕ),
    value cut ns (e.liftN n k) ρ = value cut ns e fun i => ρ (liftVar n i k)
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, k, ρ => by simp only [VExpr.liftN, value, value_liftN n f, value_liftN n x]
  | .lam A b, k, ρ => by
    have under : ∀ x, (fun i => push x ρ (liftVar n i (k + 1))) = push x fun i => ρ (liftVar n i k) := fun x =>
      funext fun | 0 => by simp [push] | i + 1 => by simp [push]
    simp only [VExpr.liftN, value, value_liftN n A, value_liftN n b, under]
  | .forallE A b, k, ρ => by
    have under : ∀ x, (fun i => push x ρ (liftVar n i (k + 1))) = push x fun i => ρ (liftVar n i k) := fun x =>
      funext fun | 0 => by simp [push] | i + 1 => by simp [push]
    simp only [VExpr.liftN, value, value_liftN n A, value_liftN n b, under]

theorem value_lift (e : VExpr) (x : Set ℕ) (ρ : ℕ → Set ℕ) : value cut ns e.lift (push x ρ) = value cut ns e ρ := by
  rw [VExpr.lift, value_liftN]
  exact congrArg _ (funext fun i => by simp [liftVar, Nat.add_comm 1 i, push])

theorem value_instN (a : VExpr) : ∀ (e : VExpr) (k : ℕ) (ρ : ℕ → Set ℕ),
    value cut ns (e.inst a k) ρ = value cut ns e fun i => value cut ns (VExpr.instVar i a k) ρ
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, k, ρ => by simp only [VExpr.inst, value, value_instN a f, value_instN a x]
  | .lam A b, k, ρ => by
    have under : ∀ x, (fun i => value cut ns (VExpr.instVar i a (k + 1)) (push x ρ)) =
        push x fun i => value cut ns (VExpr.instVar i a k) ρ := fun x =>
      funext fun | 0 => by simp [push, value] | i + 1 => by simp [push, value_lift]
    simp only [VExpr.inst, value, value_instN a A, value_instN a b, under]
  | .forallE A b, k, ρ => by
    have under : ∀ x, (fun i => value cut ns (VExpr.instVar i a (k + 1)) (push x ρ)) =
        push x fun i => value cut ns (VExpr.instVar i a k) ρ := fun x =>
      funext fun | 0 => by simp [push, value] | i + 1 => by simp [push, value_lift]
    simp only [VExpr.inst, value, value_instN a A, value_instN a b, under]

theorem value_inst (e a : VExpr) (ρ : ℕ → Set ℕ) :
    value cut ns (e.inst a) ρ = value cut ns e (push (value cut ns a ρ) ρ) := by
  rw [value_instN]
  exact congrArg _ (funext fun | 0 => by simp [push] | i + 1 => by simp [push, value])

/-! ## The rules of the core hold -/

variable (cut ns) in
/-- **Values for the variables of a context**: each is an element of the type that the context declares. -/
def Fits (Γ : List VExpr) (ρ : ℕ → Set ℕ) : Prop :=
  ∀ {i A}, Lookup Γ i A → apply (value cut ns A ρ) (ρ i) = ρ i

theorem Fits.push {Γ : List VExpr} {ρ : ℕ → Set ℕ} (fits : Fits cut ns Γ ρ) {A : VExpr} {x : Set ℕ}
    (member : apply (value cut ns A ρ) x = x) : Fits cut ns (A :: Γ) (Sorts.push x ρ) := fun lookup => by
  cases lookup with
  | zero => rw [value_lift]; exact member
  | succ lookup => rw [value_lift]; exact fits lookup

section OfSort

variable {u : VLevel} {ρ : ℕ → Set ℕ} {a : Set ℕ}

variable (cut ns u ρ) in
theorem sort_closed : IsClosure (value cut ns (.sort u) ρ) := by
  simp only [value]
  split
  · exact single
  · exact types_closed

/-- The elements of a sort are types. -/
theorem closed_of_sort (member : apply (value cut ns (.sort u) ρ) a = a) : IsClosure a := by
  simp only [value] at member
  split at member
  · rw [apply_univ] at member
    exact member ▸ single
  · exact types_iff.mp member

theorem eq_univ_of_sort (low : u.eval ns < cut) (member : apply (value cut ns (.sort u) ρ) a = a) : a = Set.univ := by
  simp only [value, low, ite_true, apply_univ] at member
  exact member.symm

theorem sort_of_closed (closed : IsClosure a) (single : u.eval ns < cut → a = Set.univ) :
    apply (value cut ns (.sort u) ρ) a = a := by
  simp only [value]
  split
  next low => rw [single low, apply_univ]
  next => exact types_iff.mpr closed

end OfSort

/-- The functions into types with a single element make such a type. -/
theorem functions_single {a : Set ℕ} {b : Set ℕ → Set ℕ} (domain : IsClosure a)
    (codomain : ∀ x, apply a x = x → b x = Set.univ) : functions a b = Set.univ := by
  simp [functions, codomain _ (domain.idempotent _)]

theorem le_imax (m : ℕ) : ∀ n : ℕ, n ≤ Lean.Nat.imax m n
  | 0 => Nat.zero_le _
  | n + 1 => by
    have positive : VLevel.IsNeverZero (.succ (.param 1)) := fun ls => by simp [VLevel.eval]
    have same := VLevel.equiv_def.mp (VLevel.IsNeverZero.imax_eq_max (a := .param 0) positive) [m, n]
    have same : Lean.Nat.imax m (n + 1) = max m (n + 1) := by simpa [VLevel.eval] using same
    exact same ▸ Nat.le_max_right m (n + 1)

/-- **The model is sound**: in an environment without equations, equal terms have the same value, and it is an element
of the value of their type. -/
theorem sound {env : VEnv} {U : ℕ} (plain : ∀ df, ¬ env.defeqs df) (positive : 0 < cut) {Γ : List VExpr}
    {e₁ e₂ A : VExpr} (equal : env.IsDefEqStrong U Γ e₁ e₂ A) : ∀ {ρ : ℕ → Set ℕ}, Fits cut ns Γ ρ →
      value cut ns e₁ ρ = value cut ns e₂ ρ ∧
        apply (value cut ns A ρ) (value cut ns e₁ ρ) = value cut ns e₁ ρ := by
  induction equal with
  | bvar lookup => exact fun fits => ⟨rfl, fits lookup⟩
  | symm _ ih =>
    intro ρ fits
    obtain ⟨same, member⟩ := ih fits
    exact ⟨same.symm, same ▸ member⟩
  | trans _ _ ih ih' => exact fun fits => ⟨(ih fits).1.trans (ih' fits).1, (ih fits).2⟩
  | sortDF _ _ same =>
    refine fun _ => ⟨by simp only [value, VLevel.equiv_def.mp same ns], sort_of_closed (sort_closed ..) fun low => ?_⟩
    simp only [value, show VLevel.eval ns _ < cut from Nat.lt_of_succ_lt low, ite_true]
  | constDF _ _ _ _ _ _ _ _ _ ih => exact fun fits => ⟨rfl, (closed_of_sort (ih fits).2).inhabited⟩
  | appDF _ _ _ _ _ _ _ _ _ function argument _ =>
    intro ρ fits
    refine ⟨by simp only [value, (function fits).1, (argument fits).1], ?_⟩
    rw [value_inst]
    exact apply_mem (family_finitary _ _) (function fits).2 (argument fits).2
  | lamDF _ _ _ _ _ _ _ domain _ _ body _ =>
    intro ρ fits
    have closed := closed_of_sort (domain fits).2
    have inner := fun x => body (fits.push (closed.idempotent x))
    constructor
    · simp only [value, ← (domain fits).1]
      exact congrArg graph (funext fun x => (inner x).1)
    · change apply (functions _ _) _ = _
      rw [apply_functions]
      refine congrArg graph (funext fun x => ?_)
      rw [apply_lam, closed.idempotent]
      exact (inner x).2
  | forallEDF _ _ _ _ _ domain body _ =>
    intro ρ fits
    have closed := closed_of_sort (domain fits).2
    refine ⟨?_, sort_of_closed ?_ fun low => ?_⟩
    · simp only [value, functions, ← (domain fits).1]
      exact congrArg graph (funext fun f => congrArg graph (funext fun x => by
        rw [(body (fits.push (closed.idempotent x))).1]))
    · exact functions_closed closed (family_finitary _ _) fun x member =>
        closed_of_sort (body (fits.push member)).2
    · exact functions_single closed fun x member =>
        eq_univ_of_sort ((le_imax _ _).trans_lt low) (body (fits.push member)).2
  | defeqDF _ _ _ types term => exact fun fits => ⟨(term fits).1, (types fits).1 ▸ (term fits).2⟩
  | beta _ _ _ _ _ _ _ _ _ _ _ argument _ result =>
    intro ρ fits
    refine (fun same => ⟨same, same ▸ (result fits).2⟩) ?_
    rw [value_inst]
    change apply (value cut ns (.lam _ _) ρ) _ = _
    rw [apply_lam, (argument fits).2]
  | eta _ _ _ _ _ _ _ _ domain _ _ function _ _ =>
    intro ρ fits
    have closed := closed_of_sort (domain fits).2
    refine (fun same => ⟨same, same ▸ (function fits).2⟩) ?_
    simp only [value, value_lift, Sorts.push]
    conv_rhs => rw [← (function fits).2]
    change _ = apply (functions _ _) _
    rw [apply_functions]
    exact congrArg graph (funext fun x =>
      (apply_mem (family_finitary _ _) (function fits).2 (closed.idempotent x)).symm)
  | proofIrrel _ _ _ proposition first second =>
    intro ρ fits
    have single := eq_univ_of_sort (u := .zero) positive (proposition fits).2
    have one := (first fits).2
    have two := (second fits).2
    rw [single, apply_univ] at one two
    exact ⟨one.symm.trans two, (first fits).2⟩
  | extra found => exact (plain _ found).elim

/-! ## Different sorts -/

section Different

variable {env : VEnv} {U : ℕ} (ordered : env.Ordered) (plain : ∀ df, ¬ env.defeqs df)
include ordered plain

/-- Every well-formed context has values: the element that all types have. -/
theorem fits_univ (positive : 0 < cut) :
    ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U) → Fits cut ns Γ fun _ => Set.univ
  | [], _ => fun lookup => nomatch lookup
  | A :: Γ, ⟨formed, u, typed⟩ => by
    have fits : Fits cut ns Γ fun _ => Set.univ := fits_univ positive formed
    have closed := closed_of_sort (sound plain positive (typed.strong ordered formed) fits).2
    have same : (fun _ => Set.univ) = push Set.univ fun _ => Set.univ := funext fun | 0 => rfl | _ + 1 => rfl
    exact same ▸ fits.push closed.inhabited

/-- Convertible types have the same value. -/
theorem value_of_convertible (positive : 0 < cut) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {A B : VExpr}
    (converts : Convertible env U Γ A B) {ρ : ℕ → Set ℕ} (fits : Fits cut ns Γ ρ) :
    value cut ns A ρ = value cut ns B ρ := by
  induction converts with
  | refl => rfl
  | tail _ step same =>
    obtain ⟨_, equal⟩ := step
    exact same.trans (sound plain positive (equal.strong ordered formed) fits).1

/-- **Convertible sorts are at the same level**, in every well-formed context of an environment without equations. -/
theorem sort_injective {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {u v : VLevel}
    (converts : Convertible env U Γ (.sort u) (.sort v)) : u ≈ v := by
  have apart : ∀ {u v : VLevel}, Convertible env U Γ (.sort u) (.sort v) → ∀ ns, ¬ u.eval ns < v.eval ns := by
    intro u v converts ns less
    have positive : 0 < v.eval ns := Nat.zero_lt_of_lt less
    have same := value_of_convertible ordered plain positive formed converts
      (fits_univ (ns := ns) ordered plain positive formed)
    simp only [value, less, ite_true, Nat.lt_irrefl, ite_false] at same
    exact types_ne_univ same.symm
  exact VLevel.equiv_def.mpr fun ns =>
    Nat.le_antisymm (Nat.not_lt.mp (apart converts.symm ns)) (Nat.not_lt.mp (apart converts ns))

/-- **The sorts that a sort has as types**: those at the next level. -/
theorem sort_typing {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {u v : VLevel} :
    env.HasType U Γ (.sort u) (.sort v) ↔ u.WF U ∧ v.WF U ∧ .succ u ≈ v := by
  constructor
  · intro typed
    obtain ⟨inScope, converts⟩ := (sort_iff ordered formed).mp typed
    exact ⟨inScope, level_inScope ordered formed typed, sort_injective ordered plain formed converts⟩
  · rintro ⟨inScope, inScope', same⟩
    exact (sort_iff ordered formed).mpr ⟨inScope, .step (.sortDF inScope inScope' same)⟩

/-- **No sort is a type of itself.** -/
theorem sort_not_self {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) (u : VLevel) :
    ¬ env.HasType U Γ (.sort u) (.sort u) := fun typed =>
  absurd (VLevel.equiv_def.mp ((sort_typing ordered plain formed).mp typed).2.2 []) (Nat.succ_ne_self _)

/-- **A function on propositions does not take `Prop` as its argument**: `(fun _ : Prop => Prop) Prop` has no type. With
the cut just above the propositions, the value of `Prop → Type` is not a type of functions on `Type`. In such a type,
functions that agree at an argument give the same there. In `Prop → Type`, where `Prop` has a single element, each gives
for every argument what it gives at that element. -/
theorem prop_not_argument {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) (T : VExpr) :
    ¬ env.HasType U Γ (.app (.lam (.sort .zero) (.sort .zero)) (.sort .zero)) T := by
  intro typed
  obtain ⟨A, B, function, argument, _⟩ := (app_iff ordered formed).mp typed
  obtain ⟨_, _, domain, body, converts⟩ := (lam_iff ordered formed).mp function
  have wider : OnCtx (.sort .zero :: Γ) (env.IsType U) := ⟨formed, _, domain⟩
  have fits : Fits 1 [] Γ fun _ => Set.univ := fits_univ ordered plain Nat.one_pos formed
  have fits' : Fits 1 [] (.sort .zero :: Γ) fun _ => Set.univ := fits_univ ordered plain Nat.one_pos wider
  have first := value_of_convertible ordered plain Nat.one_pos formed ((sort_iff ordered formed).mp argument).2 fits
  have second := value_of_convertible ordered plain Nat.one_pos wider ((sort_iff ordered wider).mp body).2 fits'
  have same := value_of_convertible ordered plain Nat.one_pos formed converts fits
  have single : push Set.univ (fun _ => Set.univ) = fun _ => Set.univ := funext fun | 0 => rfl | _ + 1 => rfl
  simp only [value, VLevel.eval, Nat.lt_irrefl, ite_false] at first second
  simp only [value, VLevel.eval, Nat.lt_one_iff, ite_true, ← first] at same
  have given : ∀ f x, apply types (apply f Set.univ) =
      apply (value 1 [] B (push (apply types x) fun _ => Set.univ)) (apply f (apply types x)) := fun f x => by
    have found := congrArg (fun functions => apply (apply functions f) x) same
    simpa only [apply_functions, apply_graph (inner_finitary (family_finitary _ _) f), apply_univ, single,
      ← second, apply_graph (.const (apply types (apply f Set.univ)))] using found
  have through := given (graph fun x => x) ∅
  have constant := given (graph fun _ => apply types ∅) ∅
  rw [apply_graph .id, apply_graph .id, types_closed.inhabited] at through
  rw [apply_graph (.const _), apply_graph (.const _), types_closed.idempotent] at constant
  exact apply_types_empty (constant.trans through.symm)

end Different

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Sorts
