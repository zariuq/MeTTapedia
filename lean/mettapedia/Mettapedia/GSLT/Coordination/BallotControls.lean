module

public import Mettapedia.GSLT.Coordination.BallotThresholds

/-!
# Four corners of a voting protocol

The first change makes duplicate delivery possible on the red route.
The second changes how a recipient counts. The example uses two different
recipients, each with a single opportunity to answer.

A second example varies the decision threshold and tolerated faults,
leaving transport and distinct-sender counting unchanged.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.BallotDelivery.Controls

open Quorums

def single (_ : Bool) := 1
def retryRed (b : Bool) := if b then 2 else 1

/-- All four protocols have the same electorate. Only the last one
permits a split. The two middle protocols remove different safeguards. -/
theorem retry_square :
    ¬ Conflict (Fin 3) 0 single .signers 2 ∧
    ¬ Conflict (Fin 3) 0 single .copies 2 ∧
    ¬ Conflict (Fin 3) 0 retryRed .signers 2 ∧
      Conflict (Fin 3) 0 retryRed .copies 2 := by
  have a : ∀ b, 0 < single b := by decide
  have b : ∀ c, 0 < retryRed c := by decide
  simp only [conflict_iff (by decide : 0 < 2) a, conflict_iff (by decide : 0 < 2) b]
  decide

/-- The extra receipt belongs to voter 0. No voter changed their mind. -/
def fourMessages : Mail (Fin 3) := [(0,true), (0,true), (1,false), (2,false)]

theorem retry_example :
    Receivable ∅ fourMessages ∧ Delivery retryRed fourMessages ∧
    score .copies fourMessages true = 2 ∧ score .copies fourMessages false = 2 ∧
    score .signers fourMessages true = 1 ∧ score .signers fourMessages false = 2 := by
  rw [receivable_iff, Delivery]
  decide

theorem retry_shortest {V : Type*} [DecidableEq V] (s : Mail V)
    (red : 2 ≤ score .copies s true) (blue : 2 ≤ score .copies s false) : 4 ≤ s.length := by
  change 2 ≤ (messages s true).length at red
  change 2 ≤ (messages s false).length at blue
  have := split_length s
  omega

/-- A majority remains safe if all voters are honest. Tolerating a
single equivocator also works with a higher threshold. Combining the
two changes permits a split. All four have an available quorum. -/
theorem threshold_square :
    ¬ Conflict (Fin 5) 0 single .signers 4 ∧
    ¬ Conflict (Fin 5) 0 single .signers 3 ∧
    ¬ Conflict (Fin 5) 1 single .signers 4 ∧
      Conflict (Fin 5) 1 single .signers 3 ∧
      (∀ q f : ℕ, 3 ≤ q → q ≤ 4 → f ≤ 1 →
        Available (thresholdFamily (Fin 5) q) f 0) := by
  have a : ∀ b, 0 < single b := by decide
  simp only [conflict_iff (by decide : 0 < 4) a, conflict_iff (by decide : 0 < 3) a]
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q f lower upper few
  apply (available_thresholdFamily_iff (by omega : 1 ≤ q) f 0).mpr
  rw [Fintype.card_fin]
  omega

/-- The edge of the safe region. Knowing five deliveries cannot
produce a split gives no assurance about the sixth. -/
theorem sixth_delivery (limit : ℕ) :
    (∃ (bad : Finset (Fin 5)) (s : Mail (Fin 5)), bad.card ≤ 1 ∧ Receivable bad s ∧
       Accepted 3 s true ∧ Accepted 3 s false ∧ s.length ≤ limit) ↔ 6 ≤ limit := by
  rw [split_iff (by simp : 3 ≤ Fintype.card (Fin 5))]
  simp

/-- Raising the threshold to unanimity prevents the split but loses
availability if even one voter is unreachable. -/
theorem unanimity :
    ¬ Conflict (Fin 5) 1 single .signers 5 ∧
    ¬ Available (thresholdFamily (Fin 5) 5) 0 1 := by
  rw [conflict_iff (by decide : 0 < 5) (by decide : ∀ b, 0 < single b),
      available_thresholdFamily_iff (by decide : 1 ≤ 5) 0 1]
  decide

end Mettapedia.GSLT.Coordination.BallotDelivery.Controls
