module

public import Mettapedia.OSLF.Syntax.RuleAvailability

/-!
# Controls for rule availability and scope

The sort of keys has no constants. A local key can still open a door,
and an abstraction from keys to keys can be supplied in the empty
context. A recursive field with no productive alternative stays empty
even as its binder list grows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RuleAvailability.Controls

open FieldScopes ContextualRootEvents
open ContextualRootEvents.Inhabitation

inductive Kind where
  | process | key | door | function | cycle
  deriving DecidableEq

inductive Op : Kind → Type where
  | start : Op .process
  | finish : Op .process
  | enter : Op .door
  | useKey : Op .door
  | abstractKey : Op .function
  | again : Op .cycle

abbrev sig : Signature where
  Srt := Kind
  Op := Op
  arity op := match op with
    | .start => []
    | .finish => []
    | .enter => [([.key], .door)]
    | .useKey => [([], .key)]
    | .abstractKey => [([.key], .key)]
    | .again => [([.key], .cycle)]

def catalogue : FieldScopes.Inhabitation.Catalogue sig where
  sorts := [.process, .key, .door, .function, .cycle]
  operators _
    | .process => [.start, .finish]
    | .key => []
    | .door => [.enter, .useKey]
    | .function => [.abstractKey]
    | .cycle => [.again]
  covers s := by cases s <;> decide
  sufficient _ _ _ op := ⟨op, by cases op <;> simp, Set.Subset.rfl⟩

def sealedKey : Policy sig
  | _, Op.useKey, _ => true
  | _, _, _ => false

theorem absent : (term catalogue [] .key).isSome = false := by decide
theorem available : (term catalogue [.key] .key).isSome = true := by decide
theorem identity_available : (term catalogue [] .function).isSome = true := by decide

/-- Prioritizing the cycle must not prevent use of the second operation.
The recursive goal first needs to acquire a key. -/
theorem through_binder : (term catalogue [] .door).isSome = true := by decide

theorem hiding_matters :
    (FieldScopes.Inhabitation.supply catalogue sealedKey [.key] .door).isSome = false := by
  decide

theorem growing_scope_cycle : ¬ Nonempty (Term sig [] .cycle) := by
  rw [← term_exact catalogue]
  decide

abbrev base : UnpositionedRewrite (withMetas sig []) where
  ctx := []
  sort := .process
  lhs := .op (.inl .start) .nil
  rhs := .op (.inl .finish) .nil

abbrev start : Term sig [] .process := .op .start .nil
abbrev finish : Term sig [] .process := .op .finish .nil

def direct : Event base start finish :=
  ⟨⟨(fun i => nomatch i), (fun _ i => nomatch i)⟩, rfl, rfl⟩

theorem no_closed_step : ¬ (Unused.extend base [.key]).RootStep start finish := by
  rw [Unused.rootStep_iff, ← valuation_exact catalogue]
  rintro ⟨_, h⟩
  exact (by decide : (valuation catalogue [.key] []).isSome ≠ true) h

theorem under_key :
    (firing catalogue (Unused.extend base [.key]) [.key]).isSome = true := by decide

def assign (v : Term sig [] .process) : Sub sig [.process] [] := by
  intro s i
  cases i with
  | zero => exact v
  | succ j => cases j

/-- Every old firing has a lift, yet two choices of the spare process
can never be reconstructed from their common projection. -/
theorem same_endpoints_different_proofs :
    Function.Surjective (Unused.erase base [.process] (x := start) (y := finish)) ∧
    ¬ Function.Injective (Unused.erase base [.process] (x := start) (y := finish)) := by
  refine ⟨(Unused.surjective_iff base _ direct).mpr ⟨assign start⟩, ?_⟩
  intro one
  have unique := (Unused.injective_iff base _ direct).mp one
  have equal : start = finish := congrFun (congrFun (unique.elim (assign start) (assign finish)) _) .zero
  cases equal

/-- A genuine metavariable application under an abstraction. -/
abbrev applies : UnpositionedRewrite (withMetas sig [([.key], .key)]) where
  ctx := []
  sort := .function
  lhs := .op (.inl .abstractKey) (.cons
    (.op (.inr (.mk 0)) (.cons (.var .zero) .nil)) .nil)
  rhs := .op (.inl .abstractKey) (.cons (.var .zero) .nil)

abbrev independent : UnpositionedRewrite (withMetas sig [([], .key)]) where
  ctx := []
  sort := .function
  lhs := .op (.inl .abstractKey) (.cons (.op (.inr (.mk 0)) .nil) .nil)
  rhs := .op (.inl .abstractKey) (.cons (.var .zero) .nil)

theorem depends : (firing catalogue applies []).isSome = true := by decide
theorem independent_needs_key : (firing catalogue independent []).isSome = false := by decide
theorem ambient_suffices : (firing catalogue independent [.key]).isSome = true := by decide

abbrev table : UnpositionedPresentation sig where
  metas := []
  eqs := []
  rules := [Unused.extend base [.key], base, Unused.extend base [.process], base,
    Unused.extend base [.cycle]]

theorem closed_keeps_both_copies : (select catalogue table []).rules.length = 3 := by decide
theorem more_under_binder : (select catalogue table [.key]).rules.length = 4 := by decide

end Mettapedia.OSLF.Binding.RuleAvailability.Controls
