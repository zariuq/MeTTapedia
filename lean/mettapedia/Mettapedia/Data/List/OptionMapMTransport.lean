module

public import Mathlib.Data.List.Forall2
public import Batteries.Data.List.Lemmas

@[expose] public section

/-! Option-valued maps over lists: congruence, transport along a commuting square of decoding,
rewriting and observing, and a membership test by `anyM`; and the `all` of two lists whose tests agree
entrywise. -/

set_option autoImplicit false

namespace List

/-- Option `mapM` of two functions that agree on the entries. -/
theorem mapM_option_congr {α β : Type*} {entries : List α} {first second : α → Option β}
    (same : ∀ entry ∈ entries, first entry = second entry) : entries.mapM first = entries.mapM second := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.mapM_cons, List.mapM_cons, same entry (List.mem_cons_self ..),
      ih (fun other present => same other (List.mem_cons_of_mem _ present))]

/-- **Transport along a rewriting**: when every entry decodes and rewrites, and each rewritten value
observes as the reference of the decoded one, observing the rewritten list gives the reference of the
decoded list. -/
theorem mapM_option_transport {α β γ δ : Type*} {entries : List α} {before : List β} {after : List γ}
    {decode : α → Option β} {rewrite : α → Option γ} {observe : γ → Option δ} {reference : β → δ}
    (decoded : entries.mapM decode = some before) (rewritten : entries.mapM rewrite = some after)
    (agreement : ∀ entry wire result, decode entry = some wire → rewrite entry = some result →
      observe result = some (reference wire)) : after.mapM observe = some (before.map reference) := by
  have inputs := List.mapM_eq_some_iff_forall₂.mp decoded
  have outputs := List.mapM_eq_some_iff_forall₂.mp rewritten
  clear decoded rewritten
  apply List.mapM_eq_some_iff_forall₂.mpr
  apply List.forall₂_map_right_iff.mpr
  induction inputs generalizing after with
  | nil => cases outputs; exact .nil
  | cons input rest ih =>
    cases outputs with
    | cons output outputs => exact .cons (agreement _ _ _ input output) (ih outputs)

/-- **Membership by a monadic search**: reading every index as its value and testing each for `value`
finds it exactly when it is one of the values. -/
theorem anyM_option_decide_eq {α : Type*} [DecidableEq α] (value : α) (read : Nat → Option α)
    {indices : List Nat} {values : List α}
    (reads : List.Forall₂ (fun index cell => read index = some cell) indices values) :
    indices.anyM (fun index => (read index).map (fun cell => decide (cell = value))) =
      some (decide (value ∈ values)) := by
  induction reads with
  | nil => simp
  | @cons index cell _ _ found _ ih =>
    by_cases same : cell = value
    · simp [found, same, bind, Option.bind]
    · simp [found, same, Ne.symm same, bind, Option.bind, ih]

/-- Lists whose tests agree entrywise have equal `all`. -/
theorem Forall₂.all_eq {α β : Type*} {left : List α} {right : List β} {p : α → Bool} {q : β → Bool}
    (related : List.Forall₂ (fun a b => p a = q b) left right) : left.all p = right.all q := by
  induction related with
  | nil => rfl
  | cons here _ rest => simp only [List.all_cons, here, rest]

end List
