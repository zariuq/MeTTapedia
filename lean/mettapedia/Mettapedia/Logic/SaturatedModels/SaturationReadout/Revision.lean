module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

/-!
# Which evidence survives an edit

For definite programs:

* adding clauses keeps every positive answer: the least model grows (`least_mono`), so a derivation
  stays a derivation once its clauses are still there;
* removing clauses keeps every negative answer certified by a closed automaton (`closed_mono`): the
  automaton is closed under fewer clauses;
* neither kind survives the other edit in general: adding `odd(z)` to the parity template turns the absent
  atom `fire` into a member (`negative_not_kept`).

So after an edit a receiver replays the old evidence against the new program, and reuses exactly what
replays.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

variable {σ : LPSignature.{u, u, v, u}}

/-- Adding clauses can only add atoms to the least model. -/
theorem least_mono {prog prog' : Program σ} (h : ∀ c ∈ prog, c ∈ prog') :
    leastHerbrandModel (kbOf prog) ⊆ leastHerbrandModel (kbOf prog') := by
  apply leastHerbrandModel_least
  rw [T_P_LP_le_iff]
  refine ⟨Set.empty_subset _, ?_⟩
  intro c g hc hbody
  exact leastHerbrandModel_clause _ c (h c hc) g hbody

/-- A closed automaton stays closed when clauses are removed. -/
theorem closed_mono {Q : Type w} {A : DTA σ Q} {R : Reps A} {prog prog' : Program σ}
    (h : ∀ c ∈ prog, c ∈ prog') (hc : ClosedUnder A R prog') : ClosedUnder A R prog :=
  fun c hcp => hc c (h c hcp)

namespace Template

/-- The revision contains the program. -/
theorem prog_sub_revised : ∀ c ∈ prog, c ∈ revised := fun _ hc => List.mem_cons_of_mem _ hc

/-- Positive answers of the program stay true after the revision. -/
theorem positive_kept (a : GroundAtom sig) (h : a ∈ leastHerbrandModel (kbOf prog)) :
    a ∈ leastHerbrandModel (kbOf revised) :=
  least_mono prog_sub_revised h

/-- A negative answer does not survive the addition of `odd(z)`. -/
theorem negative_not_kept : fireG ∉ leastHerbrandModel (kbOf prog) ∧ fireG ∈ leastHerbrandModel (kbOf revised) :=
  ⟨fire_absent, revised_fire⟩

end Template

end Mettapedia.Logic.SaturatedModels.SaturationReadout
