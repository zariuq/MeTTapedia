module

public import Mettapedia.GSLT.Control.PairedComparisonStore
public import Mettapedia.GSLT.Control.PairedComparisonControls

/-!
# Examples for `PairedComparisonStore`

The store of a question about pairs holds its answer and not the other one. A circular definition leaves its question
open: the store grows without an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Comparison.Controls

/-- `fst (x, y)` is `x`. -/
example : Atom.answer (.fst (.pair (.var 0) (.var 1))) (.var 0) true ∈
    store (pairs []) (.fst (.pair (.var 0) (.var 1))) (.var 0) :=
  closure_iff.mpr (Language.decides_of_answer (n := 100) (by decide))

/-- And the store does not say that it is not. -/
example : Atom.answer (.fst (.pair (.var 0) (.var 1))) (.var 0) false ∉
    store (pairs []) (.fst (.pair (.var 0) (.var 1))) (.var 0) := fun no => by
  cases answer_unique no (closure_iff.mpr (Language.decides_of_answer (n := 100) (r := true) (by decide)))

/-- `fst (x, y)` is not `y`. -/
example : Atom.answer (.fst (.pair (.var 0) (.var 1))) (.var 1) false ∈
    store (pairs []) (.fst (.pair (.var 0) (.var 1))) (.var 1) :=
  closure_iff.mpr (Language.decides_of_answer (n := 100) (by decide))

/-- The language in which `d` is defined as `d`. -/
abbrev circular : Language Term Key := pairs [(0, 0, .name 0)]

theorem circular_ends {n : ℕ} {r : Bool} :
    ¬ circular.comparison.Gives n (.goto (.ends (.stuck (.name 0) []) (.stuck (.var 0) []))) r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro gives
      cases gives with
      | @goto n _ _ gives =>
          have again : circular.comparison.next (.ends (.stuck (.name 0) []) (.stuck (.var 0) [])) =
              .goto (.back (.name 0) [] (.stuck (.var 0) [])) := by decide
          rw [again] at gives
          obtain ⟨v, m, ends, lt, gives⟩ := back_gives gives
          obtain rfl : v = .stuck (.name 0) [] := by
            cases ends with
            | here moved => cases moved; rfl
            | there moved _ => cases moved
          exact ih m (by omega) gives

/-- **A circular definition leaves a question open**, whatever the rules do. -/
theorem circular_unanswered {r : Bool} : Atom.answer (.name 0) (.var 0) r ∉ store circular (.name 0) (.var 0) := by
  intro found
  obtain ⟨n, gives⟩ := closure_iff.mp found
  cases gives with
  | goto gives =>
      have first : circular.comparison.next (.terms (.name 0) (.var 0)) = .goto (.left (.name 0) [] (.var 0) []) := by decide
      rw [first] at gives
      obtain ⟨v, _, endL, _, gives⟩ := left_gives gives
      obtain ⟨w, _, endR, _, gives⟩ := right_gives gives
      obtain rfl : v = .stuck (.name 0) [] := by
        cases endL with
        | here moved => cases moved; rfl
        | there moved _ => cases moved
      obtain rfl : w = .stuck (.var 0) [] := by
        cases endR with
        | here moved => cases moved; rfl
        | there moved _ => cases moved
      exact circular_ends gives

end Mettapedia.GSLT.Control.Comparison.Controls
