module

public import Init.Data.List.Find
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# First matches and their source positions

An ordered list of matching clauses retains the first match. A receipt that
exposes its position also depends on the placement of nonmatching clauses.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Core.FirstMatchObservation

open NonFactorization

variable {Clause : Type*}

/-- Take the head of the ordered candidates to recover the first match. -/
theorem first_match_factors_through_filter (accepts : Clause → Bool) :
    Factors (fun clauses : List Clause => clauses.filter accepts)
      (fun clauses => clauses.find? accepts) :=
  ⟨List.head?, fun _ => List.head?_filter⟩

/-- Even the original length and all ordered candidates leave the source
position ambiguous. Moving one nonmatching clause is enough to witness it. -/
theorem position_not_factors_through_filter_and_length (accepts : Clause → Bool)
    {selected skipped : Clause} (selected_matches : accepts selected = true)
    (skipped_misses : accepts skipped = false) :
    ¬ Factors (fun clauses : List Clause => (clauses.filter accepts, clauses.length))
      (fun clauses => clauses.findIdx? accepts) := by
  refine NonTrivialFiber.not_factors ⟨[selected, skipped], [skipped, selected], ?_, ?_⟩
  · simp [selected_matches, skipped_misses]
  · simp [List.findIdx?_cons, selected_matches, skipped_misses]

end Mettapedia.GSLT.Core.FirstMatchObservation
