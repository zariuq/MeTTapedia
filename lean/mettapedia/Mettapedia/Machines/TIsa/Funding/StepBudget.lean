module

public import Mettapedia.Machines.TIsa.Fuel
public import Mettapedia.Machines.TIsa.FundingTrace

/-!
# When a reset-on-entry allowance can be transported

The per-step interface starts a fresh count and interprets zero as
unbounded. The explicit interface keeps the previous receipt and
charges only at named points. Suppose a call has at most N old steps
and a unit payment is placed at each old step boundary.

The minimum new ceiling preserving every prefix is the previous
receipt plus N, capped on the increment alone by any positive old
allowance. This works exactly when that sum fits a word. It preserves
the first unpaid step and every completed prefix, even if a call
returns early. This statement concerns the funding policy alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Funding

open FundingTrace


namespace StepBudget

def single : Grade := ⟨1,by decide⟩

/-- An observation after a local count, before it is added to the
caller's receipt. -/
def localRun (budget : Word) : Word → ℕ → Observation
  | used, 0 => .complete used
  | used, n+1 =>
    if fuelAvailable budget used then (localRun budget (used+1) n).afterPayment
    else .exhausted 0 used

def increment (budget : Word) (bound : ℕ) :=
  if budget = 0 then bound else min bound budget.toNat

def lift (start : Word) : Observation → Observation
  | .complete x => .complete (start+x)
  | .exhausted k x => .exhausted k (start+x)
  | .invalidReceipt x => .invalidReceipt (start+x)

theorem lift_after (start : Word) (x : Observation) :
    lift start x.afterPayment = (lift start x).afterPayment := by cases x <;> rfl

theorem gates {budget used : Word} {bound : ℕ} (more : used.toNat < bound) :
    fuelAvailable budget used = true ↔ used.toNat < increment budget bound := by
  by_cases zero : budget = 0
  · simp [increment,zero,fuelAvailable,more]
  · rw [fuelAvailable_positive _ _ zero]
    rw [increment,ite_eq_right zero,lt_min_iff]
    exact ⟨fun h => ⟨more,h⟩,And.right⟩

theorem each_prefix {budget start ceiling used receipt : Word} {bound : ℕ} (n : ℕ)
    (limit : ceiling.toNat = start.toNat + increment budget bound)
    (same : receipt.toNat = start.toNat + used.toNat)
    (available : used.toNat ≤ increment budget bound) (length : used.toNat+n ≤ bound) :
    run ceiling receipt (List.replicate n single) = lift start (localRun budget used n) := by
  induction n generalizing used receipt with
  | zero =>
    have eq : start + used = receipt := by
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add,← same,Nat.mod_eq_of_lt receipt.isLt])
    have fits : ¬ ceiling.toNat < receipt.toNat := by omega
    simp [localRun,lift,run,eq,fits]
  | succ n ih =>
    rw [List.replicate_succ, run, localRun]
    have room := ceiling.isLt
    have again := gates (budget := budget) (used := used) (bound := bound) (by omega)
    by_cases ready : fuelAvailable budget used = true
    · rw [ite_eq_left ready]
      have covered := again.mp ready
      have paid : charge ceiling receipt single = .paid (receipt + single.word) :=
        (paid_iff ..).mpr ⟨by change receipt.toNat + 1 ≤ _; omega,rfl⟩
      have spent := (paid_no_wrap _ _ _ _ paid).1
      have next : (used+1).toNat = used.toNat + 1 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by change used.toNat + 1 < 2 ^ 64; omega)
      have one : single.units.toNat = 1 := rfl
      rw [paid,lift_after]
      exact congrArg Observation.afterPayment (ih (used := used+1) (receipt := receipt+single.word)
        (by omega) (by omega) (by omega))
    · rw [ite_eq_right ready]
      have last := mt again.mpr ready
      have exhausted : charge ceiling receipt single = .exhausted :=
        (exhausted_iff ..).mpr ⟨by omega,by change _ < receipt.toNat + 1; omega⟩
      have eq : start + used = receipt :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add,← same,Nat.mod_eq_of_lt receipt.isLt])
      rw [exhausted,lift,eq]

def Simulates (budget start ceiling : Word) (bound : ℕ) :=
  ∀ n ≤ bound, run ceiling start (List.replicate n single) = lift start (localRun budget 0 n)

theorem transfer {budget start ceiling : Word} {bound : ℕ}
    (limit : ceiling.toNat = start.toNat + increment budget bound) :
    Simulates budget start ceiling bound := by
  intro n hn
  exact each_prefix n limit (by simp) (by simp) (by simpa)

private theorem full {budget used : Word} {bound : ℕ} (n : ℕ)
    (legal : used.toNat + n ≤ increment budget bound) :
    ∃ r, localRun budget used n = .complete r := by
  induction n generalizing used with
  | zero => exact ⟨used,rfl⟩
  | succ n ih =>
    have within : used.toNat < bound := by unfold increment at legal; split at legal <;> omega
    have ready := (gates (budget := budget) within).mpr (by omega)
    have le : (used + 1).toNat ≤ used.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_le _ _
    obtain ⟨r,h⟩ := ih (used := used+1) (by omega)
    exact ⟨r,by rw [localRun,ite_eq_left ready,h]; rfl⟩

theorem minimum {budget start ceiling : Word} {bound : ℕ}
    (all : Simulates budget start ceiling bound) :
    start.toNat + increment budget bound ≤ ceiling.toNat := by
  have cap : increment budget bound ≤ bound := by unfold increment; split <;> omega
  obtain ⟨r,yes⟩ := full (used := 0) (budget := budget) (bound := bound)
    (increment budget bound) (by simp)
  have both := all _ cap
  rw [yes,lift] at both
  have enough := ((complete_iff ..).mp both).1
  rwa [cost_replicate,show single.units.toNat = 1 from rfl,Nat.mul_one] at enough

theorem possible (budget start : Word) (bound : ℕ) :
    (∃ ceiling, Simulates budget start ceiling bound) ↔
      start.toNat + increment budget bound < 2 ^ 64 := by
  constructor
  · rintro ⟨ceiling,h⟩
    exact (minimum h).trans_lt ceiling.isLt
  · intro h
    exact ⟨BitVec.ofNat 64 _,transfer (Nat.mod_eq_of_lt h)⟩

theorem no_unbounded_word (start ceiling : Word) :
    ¬ Simulates 0 start ceiling (2^64) := by
  intro h
  have := minimum h
  simp [increment] at this
  have := ceiling.isLt
  omega

theorem zero_changes :
    localRun 0 0 1 = .complete 1 ∧ run 0 0 [single] = .exhausted 0 0 ∧
    run 10 7 (List.replicate 4 single) = .exhausted 3 10 := by decide

end StepBudget

end Mettapedia.Machines.TIsa.Funding
