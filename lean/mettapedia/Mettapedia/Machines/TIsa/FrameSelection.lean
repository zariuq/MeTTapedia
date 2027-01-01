module

public import Mettapedia.Machines.TIsa.FrameDemand
public import Mettapedia.Machines.RankedResources

/-!
# Realizing a ranked selection for the word machine

A candidate may be any fixed frame slot other than the receipt.
The position pool consists of spare registers after reservation.
One choice is made for the whole run. Each selected word uses
its own register. Known equalities can justify sharing more widely
by FrameRegisters.possible.

Count one unit per completed read from the original frame and a
fixed nonnegative entry and exit cost for each used location.
A hit on a preloaded register does not read the original frame.
The metric says nothing about eliminating dead instructions,
folding a memory operand, instruction bytes or processor cycles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters

open SourceSyntax WordExecution ResourceSelection Finset

variable {P : Type} {L : Layout P} {p q : Plan Slot P}
    {keys : Finset Slot} {pool : Finset P} {s : State} {c : Stmt} {fee : P → ℕ}

structure Implements (p : Plan Slot P) (L : Layout P) : Prop where
  chosen : ∀ i, (∃ r, L.place i = some r) ↔ i ∈ p.kept
  physical : ∀ r, (∃ i, L.place i = some r) ↔ r ∈ p.used
  exclusive : ∀ i j r, L.place i = some r → L.place j = some r → i = j

theorem Implements.coherent (ok : Implements p L) (s : State) : Compatible L s :=
  fun i j r a b => congrArg s.frameWord (ok.exclusive i j r a b)

def assign (e : ↥p.kept ≃ ↥p.used) (safe : (21 : Slot) ∉ p.kept) : Layout P where
  place i := if h : i ∈ p.kept then some (e ⟨i, h⟩).val else none
  dynamic := dite_eq_right safe

theorem realization (e : ↥p.kept ≃ ↥p.used) (safe : (21 : Slot) ∉ p.kept) :
    Implements p (assign e safe) := by
  constructor
  · intro i
    by_cases h : i ∈ p.kept <;> simp [assign, h]
  · intro r
    constructor
    · rintro ⟨i, hit⟩
      simp only [assign] at hit
      split at hit
      · next h =>
        rw [← Option.some.inj hit]
        exact (e ⟨i, h⟩).property
      · contradiction
    · intro h
      obtain ⟨⟨i, m⟩, same⟩ := e.surjective ⟨r, h⟩
      exact ⟨i, by simp only [assign, dite_eq_left m, same]⟩
  · intro i j r a b
    simp only [assign] at a b
    split at a <;> split at b <;> try contradiction
    exact congrArg Subtype.val (e.injective
      (Subtype.ext ((Option.some.inj a).trans (Option.some.inj b).symm)))

def cost (keys : Finset Slot) (s : State) (code : Stmt) (fee : P → ℕ)
    (p : Plan Slot P) : ℕ :=
  demand (keys \ p.kept) s code + ∑ j ∈ p.used, fee j

theorem balance (ok : Feasible keys pool p) :
    (cost keys s c fee p : ℤ) + saving (calls s c) fee p = demand keys s c := by
  have split := sum_sdiff (f := calls s c) ok.values
  rw [by_slot, by_slot, by_slot] at split
  simp only [cost, saving, ← Nat.cast_sum, by_slot]
  omega

theorem cost_iff (hp : Feasible keys pool p) (hq : Feasible keys pool q) :
    cost keys s c fee p ≤ cost keys s c fee q ↔
      saving (calls s c) fee q ≤ saving (calls s c) fee p := by
  have a := balance (s := s) (c := c) (fee := fee) hp
  have b := balance (s := s) (c := c) (fee := fee) hq
  omega

/-- An exact criterion for a proposed assignment, without fixing any
tie order or requiring that the whole pool be used. -/
theorem minimum_iff (ok : Feasible keys pool p) :
    (∀ q, Feasible keys pool q → cost keys s c fee p ≤ cost keys s c fee q) ↔
      ∃ k, Price keys pool (calls s c) fee p k := by
  rw [← best_iff ok]
  exact ⟨fun least => ⟨ok, fun q legal => (cost_iff ok legal).mp (least q legal)⟩,
    fun best q legal => (cost_iff ok legal).mpr (best.2 q legal)⟩

/-- Ranking supplies both an attainable cost bound and a program with
the correct complete result on every input, regardless of prediction
accuracy. The minimum refers to the measured source state only. -/
theorem deploy [DecidableEq P] {is : List Slot} {js : List P}
    (values : is.Nodup) (positions : js.Nodup) (noReceipt : (21 : Slot) ∉ is)
    (hot : is.Pairwise (fun i j => calls s c j ≤ calls s c i))
    (cheap : js.Pairwise (fun i j => fee i ≤ fee j)) :
    let plan := choose (calls s c) fee is js
    (∀ q, Feasible is.toFinset js.toFinset q →
      cost is.toFinset s c fee plan ≤ cost is.toFinset s c fee q) ∧
    ∃ L, Implements plan L ∧ ∀ t (file : P → Word),
      ∃ x : Resident L (preload L t file), x.core = t ∧ x.calls = (fun _ => 0) ∧
        (executeFrom x c).map Resident.core = execute t c := by
  have best := ranked values positions hot cheap
  refine ⟨fun q h => (cost_iff best.1 h).mpr (best.2 q h), ?_⟩
  obtain ⟨e⟩ := best.1.assignment
  have clear : (21 : Slot) ∉ (choose (calls s c) fee is js).kept :=
    fun m => noReceipt (List.mem_toFinset.mp (best.1.values m))
  have ok := realization e clear
  exact ⟨_, ok, fun t file =>
    ⟨⟨t, fun _ => 0, ready (ok.coherent t) file⟩, rfl, rfl, preloaded (ok.coherent t) file c⟩⟩

end Mettapedia.Machines.TIsa.FrameRegisters
