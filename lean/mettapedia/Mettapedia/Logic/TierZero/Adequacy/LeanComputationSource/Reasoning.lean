module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.StoredProofs
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Ground
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Ground
import all Init.Data.Repr

/-!
# How the inferences of Lean's kernel are shown

The judgments of Lean's logic have a ground (`ground_holds`). The further judgments of the kernel hold by the
inferences `meanings`, and the inferences of the kernel are shown from both. This file says what a proof may use, so
that a proof is checked by computation.

* `ranks`: how often hypotheses are assumed at most until only judgments of the logic are left.
* `texts`: the judgments that speak only of how terms are written. They stay true for all terms in the place of
  variables.
* `reasoning`: the logic, the meanings, the ranks and the texts, and `reasoning_right`: they fit each other.
* `limitAt`: from what an inference may be shown. A fact is shown from the inferences before it, and an inference of the
  kernel from those before the first inference of the kernel.
* `read_proofs% t`: the proofs in the texts `t`, written out.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Ranks and texts -/

/-- The number of the judgment that a scheme states. -/
def statedNumber (t : SchemeTree) : Nat := (judgmentOf t).getD 0

/-- The rank that an inference asks for its conclusion: at least 1, no premise has a higher one, and the hypotheses
have lower ones. -/
def rankAsked (ranks : List Nat) (c : InferenceCode) : Nat :=
  let rank (t : SchemeTree) := ranks.getD (statedNumber t) 0
  c.premises.foldl (init := max 1 (rank c.conclusion)) fun n p =>
    p.hypotheses.foldl (init := max n (rank p.judgment)) fun n h => max n (rank h + 1)

/-- **The ranks of the judgments.** Those of the logic have the rank 0. -/
def ranks : List Nat := evaluated% ((List.range 30).foldl (init := judgmentNames.map fun _ => 0) fun ranks _ =>
  meanings.foldl (init := ranks) fun ranks c => ranks.set (statedNumber c.conclusion) (rankAsked ranks c))

/-- The highest rank. -/
def height : Nat := evaluated% (ranks.foldl max 0)

/-- Whether an inference assumes nothing and asks only judgments of these. -/
def asksOnly (texts : List Bool) (c : InferenceCode) : Bool := c.premises.all fun p =>
  p.binders.isEmpty && p.hypotheses.isEmpty && texts.getD (statedNumber p.judgment) false

/-- **The judgments about texts**: those that are not of the logic and hold by inferences that assume nothing and ask
only judgments about texts. -/
def texts : List Bool := evaluated% ((List.range 30).foldl (init := ranks.map (· != 0)) fun texts _ =>
  meanings.foldl (init := texts) fun texts c =>
    if asksOnly texts c then texts else texts.set (statedNumber c.conclusion) false)

/-! ## What a proof may use -/

/-- The rank of a judgment. -/
def rankAt (i : Nat) : Nat := match ranks[i]? with
  | some n => n
  | none => 0

/-- Whether a judgment is about texts. -/
def textAt (i : Nat) : Bool := match texts[i]? with
  | some b => b
  | none => false

/-- **What a proof may use**: the inferences of the logic, and those by which the further judgments hold. -/
def reasoning : Reasoning where
  arity := arityIn table judgmentArities
  kinds := leanKinds.kinds levelSemantics formers.arities
  logic := ground
  layers := ⟨meanings, rankAt, height⟩
  text := textAt
  fuel := 200

theorem reasoning_right : reasoning.Right where
  fits := by kernel_reflexivity
  apart i own := by
    have small : ((List.range firstClaim).all fun i => !reasoning.kinds.own i || Nat.beq (rankAt i) 0) = true := by
      kernel_reflexivity
    have length : ranks.length = firstClaim := by kernel_reflexivity
    by_cases inside : i < firstClaim
    · have here := List.all_eq_true.mp small i (List.mem_range.mpr inside)
      rw [own] at here
      exact Nat.eq_of_beq_eq_true here
    · change rankAt i = 0
      rw [rankAt, List.getElem?_eq_none (length ▸ Nat.le_of_not_lt inside)]
  sorted := List.all_eq_true.mp (by kernel_reflexivity : ground.all (·.sorted reasoning.arity) = true)
  consists := List.all_eq_true.mp (by kernel_reflexivity : ground.all (·.consistsOf reasoning.kinds.own) = true)
  textual := by kernel_reflexivity
  ranked i is := by
    have small : ((List.range firstClaim).all fun i => !textAt i || !Nat.beq (rankAt i) 0) = true := by
      kernel_reflexivity
    have length : texts.length = firstClaim := by kernel_reflexivity
    change textAt i = true at is
    by_cases inside : i < firstClaim
    · have here := List.all_eq_true.mp small i (List.mem_range.mpr inside)
      rw [is] at here
      intro none
      change rankAt i = 0 at none
      rw [none] at here
      exact Bool.false_ne_true here
    · rw [textAt, List.getElem?_eq_none (length ▸ Nat.le_of_not_lt inside)] at is
      exact (Bool.false_ne_true is).elim

/-- The inferences before this place may be used for the one at the place `k`. -/
def limitAt (k : Nat) : Nat := bif Nat.blt k firstClause then k else firstClause

theorem limitAt_le : ∀ k, firstShown ≤ k → limitAt k ≤ k := by
  intro k _
  unfold limitAt
  cases small : Nat.blt k firstClause with
  | true => exact Nat.le_refl k
  | false => exact Nat.le_of_not_lt fun less => Bool.false_ne_true (small.symm.trans (Nat.blt_eq.mpr less))

/-- Whether the entries of one portion prove the inferences that they name. -/
abbrev showsPortion (entries : List (Nat × Reasoning.Proof)) (size k : Nat) : Bool :=
  reasoning.showsFrom rules limitAt entries (k * size) size

/-! ## Reading proofs -/

/-- `read_proofs% t` stands for the proofs in the texts `t`, written out, each with the place of its inference in
`rules`. In the texts the operations have their names without the prefix `lean:`. A proof that is not read is an
error. -/
macro "read_proofs% " t:term:max : term => `(proofs% (ProofTexts.subject reasoning
  (operationNames.map (·.replace "lean:" "")) judgmentNames ruleNames rules) from $t)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
