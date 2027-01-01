module

public import Mettapedia.Machines.TIsa.EquationCompiler.IndexAddress
public import Mettapedia.GSLT.Memo.Recursion

/-!
# Cost of deciding a word interval

Suppose the only observations available at a region are tests of
whether an individual index is in range. The endpoint comparison
is optimal for a nonempty interval. It is the only distinguishing
question between the two lengths just at the boundary. This cost
model concerns tests, independent of how the target emits one.
When a span has already been established it needs no further test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

open Mettapedia.GSLT.Memo

namespace Checks

abbrev Test := Calls Nat Bool Bool

def inside (bytes : Word) (i : Nat) := decide (i < words bytes)

def endTest (x : Word) (k : Nat) : Test := .call (x.toNat + k) fun b => .pure b

def Exact (t : Test) (x : Word) (k : Nat) :=
  ∀ bytes, t.run (inside bytes) = true ↔ Room bytes x (k+1)

theorem one (x : Word) (k : Nat) :
    Exact (endTest x k) x k ∧ ∀ bytes,
      (endTest x k).trace (inside bytes) = [x.toNat+k] := by
  refine ⟨?_,fun _ => rfl⟩
  intro b
  simp only [endTest,Calls.run,inside,decide_eq_true_eq,Room]
  omega

variable {x : Word} {k : Nat} {t : Test}

/-- Necessity at the boundary, for adaptive tests including tests
whose next address depends on earlier answers. -/
theorem required (correct : Exact t x k) {low high : Word}
    (l : words low = x.toNat+k) (h : words high = x.toNat+k+1) :
    x.toNat + k ∈ t.trace (inside high) ∧ x.toNat + k ∈ t.trace (inside low) := by
  have yes := (correct high).mpr (by unfold Room; omega)
  have no : t.run (inside low) ≠ true := fun passed => by
    have := (correct low).mp passed
    unfold Room at this
    omega
  have same (i) (ne : i ≠ x.toNat+k) : inside low i = inside high i := by
    simp only [inside,l,h]
    by_cases earlier : i < x.toNat + k
    · simp [earlier,show i < x.toNat+k+1 by omega]
    · simp [earlier,show ¬i < x.toNat+k+1 by omega]
  constructor
  · by_contra miss
    exact no ((t.run_congr (fun i hi => same i (by rintro rfl; exact miss hi))).trans yes)
  · by_contra miss
    have eq : t.run (inside high) = t.run (inside low) :=
      t.run_congr (fun i hi => (same i (by rintro rfl; exact miss hi)).symm)
    exact no (eq.symm.trans yes)

/-- Any possible nonempty span needs at least one test on every input
without prior information, including a rejecting input. -/
theorem minimum (correct : Exact t x k) (possible : x.toNat+k+1 < 2^61) (bytes : Word) :
    ((endTest x k).trace (inside bytes)).length ≤ (t.trace (inside bytes)).length := by
  let low := BitVec.ofNat 64 (8 * (x.toNat+k))
  let high := BitVec.ofNat 64 (8 * (x.toNat+k+1))
  have a : words low = x.toNat+k := by
    rw [words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have b : words high = x.toNat+k+1 := by
    rw [words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have need := (required correct a b).1
  cases t with
  | pure => exact (List.not_mem_nil need).elim
  | call => simp [endTest,Calls.trace]

/-- With a validated interval, the test may be removed outright.
The access itself still takes place. -/
theorem elide {f : Extent} {bytes : Word} (ok : f.Valid bytes x)
    (within : k < f.sure) :
    (endTest x k).run (inside bytes) = true ∧
      (Calls.pure true : Test).trace (inside bytes) = [] :=
  ⟨((one x k).1 bytes).mpr ((ok.1 (by omega)).fewer within),rfl⟩

end Checks

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
