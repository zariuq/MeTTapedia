module

public import Mettapedia.Machines.DemandSummary

/-!
# When a repeated call pays for tabling

The two runs use the same observation, with the same output charge. A table has separate setup,
validation and lookup costs. Residency and latency to the first answer are reported as separate
coordinates; winning on work alone proves no inequality in those coordinates.

The repeated-subcall example uses the existing demand graph. Its two child edges are two
occurrences, even though they request the same key. Sharing removes the duplicate combinations,
not the edge requests or the two uses of the child's result.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableWork

structure Prices where
  ordinarySearch : Nat
  tableSetup : Nat
  validate : Nat
  lookup : Nat
  output : Nat
  heldBytes : Nat
  ordinaryFirst : Nat
  tableFirst : Nat

structure Bill where
  work : Nat
  residentBytes : Nat
  firstLatency : Nat

def plain (p : Prices) (calls : Nat) : Bill :=
  ⟨calls * (p.ordinarySearch + p.output), 0, if calls = 0 then 0 else p.ordinaryFirst⟩

def tabled (p : Prices) (calls : Nat) : Bill :=
  ⟨p.tableSetup + calls * (p.validate + p.lookup + p.output), p.heldBytes,
    if calls = 0 then 0 else p.tableFirst⟩

/-- The output price cancels, but not the validation of every use or the initial setup. -/
theorem work_wins_iff (p : Prices) (calls : Nat) :
    (tabled p calls).work < (plain p calls).work ↔
      p.tableSetup + calls * (p.validate + p.lookup) < calls * p.ordinarySearch := by
  change p.tableSetup + calls * (p.validate + p.lookup + p.output) < calls * (p.ordinarySearch + p.output) ↔ _
  rw [Nat.mul_add calls (p.validate + p.lookup) p.output,
    Nat.mul_add calls p.ordinarySearch p.output, ← Nat.add_assoc, Nat.add_lt_add_iff_right]

/-- Repetition alone is not enough for even a strict work gain, regardless of output size. -/
theorem no_gain_for_small_search (p : Prices) (calls : Nat) (small : p.ordinarySearch ≤ p.validate + p.lookup) :
    (plain p calls).work ≤ (tabled p calls).work := by
  apply Nat.le_of_not_gt
  intro contrary
  have won := (work_wins_iff p calls).mp contrary
  have expensive := Nat.mul_le_mul_left calls small
  omega

open DemandSummary

/-- At the next level both child requests are for the previous proof obligation. -/
def duplicated : Graph Nat where
  label := fun _ => 1
  children
    | 0 => []
    | n + 1 => [⟨n, Nat.lt_succ_self _⟩, ⟨n, Nat.lt_succ_self _⟩]

def nodeCharge (label : Nat) (children : List Nat) := label + children.sum

/-- Each visit charges one input-combination, so ordinary unfolding has this many visits. -/
theorem expansion_visits (n : Nat) : eager duplicated nodeCharge n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rw [eager]; rfl
  | succ n ih =>
    rw [eager]
    change 1 + (eager duplicated nodeCharge n + (eager duplicated nodeCharge n + 0)) + 1 = _
    rw [Nat.pow_succ]
    omega

theorem table_visits (n : Nat) : (demand duplicated nodeCharge n (fun _ => none)).computed.length ≤ n + 1 := by
  have valid := demand_valid duplicated nodeCharge n (fun _ => none) (empty_sound duplicated nodeCharge)
  rw [← List.toFinset_card_of_nodup valid.nodup, ← Finset.card_range (n + 1)]
  apply Finset.card_le_card
  intro key inside
  exact Finset.mem_range.mpr (valid.bounded key (List.mem_toFinset.mp inside))

theorem edge_prices (visited : List Nat) : edgeCount duplicated visited ≤ 2 * visited.length := by
  induction visited with
  | nil => rfl
  | cons h rest tail =>
    cases h <;> simp [edgeCount, duplicated] at tail ⊢ <;> omega

/-- The shared route still issues a lookup for every actual child edge it visits. -/
theorem table_requests (n : Nat) : demandRequests duplicated nodeCharge n (fun _ => none) ≤ 2 * (n + 1) + 1 := by
  rw [demandRequests_eq]
  have visits := table_visits n
  have edges := edge_prices (demand duplicated nodeCharge n (fun _ => none)).computed
  omega

theorem shared_answer (n : Nat) :
    (demand duplicated nodeCharge n (fun _ => none)).value = eager duplicated nodeCharge n :=
  demand_exact duplicated nodeCharge n (fun _ => none) (empty_sound duplicated nodeCharge)

def literalPrices : Prices := ⟨1, 2, 1, 1, 0, 8, 1, 4⟩

theorem even_repeated_literals_lose (calls : Nat) : (plain literalPrices calls).work < (tabled literalPrices calls).work := by
  simp [plain, tabled, literalPrices]; omega

/-- Depth five uses at most six combinations and thirteen lookups. We charge the bound,
including setup. Work can win while an upfront build delays the first answer or occupies memory. -/
def oneDiamond : Prices := ⟨eager duplicated nodeCharge 5, 6 + 13, 1, 1, 0, 48, 10, 21⟩

theorem shared_work_can_win_while_latency_and_residency_lose :
    (tabled oneDiamond 2).work < (plain oneDiamond 2).work ∧
    (plain oneDiamond 2).firstLatency < (tabled oneDiamond 2).firstLatency ∧
    (plain oneDiamond 2).residentBytes < (tabled oneDiamond 2).residentBytes := by
  decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableWork
