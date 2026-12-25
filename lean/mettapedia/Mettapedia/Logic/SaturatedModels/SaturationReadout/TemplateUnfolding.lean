module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Unfolding

/-!
# The parity certificate, checked by the kernel

`Template.parity_justified` proves the justification of the parity automaton by hand. Here the finite
check of `Unfolding` is decided by the kernel at depth 2 (the depth of `even(s(s(x)))`), and the least
model follows from two decided conditions: closure and the finite check.

The check fails at depth 1: the cut term `s(hole)` of the even state fits no conclusion of `even`, since
`even(s(s(x)))` needs two symbols (`depth_one_fails`). For the revision the parity automaton is not
even closed: `odd(z)` is a fact and `z` has the even state (`parity_not_closed_revised`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout

/-- The finite data of the parity automaton. -/
def parityFinite : Finite sig Bool where
  states := [true, false]
  states_complete q := by cases q <;> simp
  consts := [()]
  consts_complete _ := by simp
  funs := [()]
  funs_complete _ := by simp
  rels := [.even, .odd, .fire, .pair]
  rels_complete r := by cases r <;> simp
  ground := gz

/-- The finite check at depth 2, decided by the kernel. -/
theorem parity_check : JustCheck parity parityReps parityFinite prog rank 2 := by
  unfold JustCheck
  decide

/-- Justification from the finite check. -/
theorem parity_justified_by_check : Justified parity prog rank :=
  justified_of_check parity_check

/-- The least model from two decided conditions. -/
theorem exact_parity_by_check : leastHerbrandModel (kbOf prog) = parity.interp :=
  exact parity_closed parity_justified_by_check

/-- At depth 1 the check fails: the even state has the cut term `s(hole)`, which no conclusion fits. -/
theorem depth_one_fails : ¬ JustCheck parity parityReps parityFinite prog rank 1 := by
  unfold JustCheck
  decide

/-- After the revision the parity automaton is not closed: `odd(z)` is a fact. -/
theorem parity_not_closed_revised : ¬ ClosedUnder parity parityReps revised := by
  unfold ClosedUnder
  decide

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
