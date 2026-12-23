module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms

/-!
# Size of a formation problem

A small fixed signature may describe arbitrarily deep terms. In
particular, growing a table of numerals changes the terms in the table
without adding a single type to the signature. Compute the initial
search allowance from both. The mathematical judgments and the fair
search through alternative derivations are independent of this estimate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def contextDepth : {n : Nat} → Context n → Nat
  | _,.nil => 0
  | _,.snoc Γ a => max (contextDepth Γ) (DependentFormation.depth a)

def checkDepth : Check → Nat
  | .scope Γ => contextDepth Γ
  | .field Γ t a => max (contextDepth Γ) (max (DependentFormation.depth t) (DependentFormation.depth a))

def allowanceFor (e : Entry) (qs : List Check) :=
  allowance e + 4 * (qs.map checkDepth).foldr max 0

theorem includedDepth (e : Entry) {qs : List Check} {q : Check} (mem : q ∈ qs) :
    allowance e + 4 * checkDepth q ≤ allowanceFor e qs := by
  unfold allowanceFor
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  induction qs with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_max_left ..
    · exact le_trans (ih later) (le_max_right ..)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
