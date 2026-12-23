module

public import Mettapedia.Machines.Resources.CappedAdmission
public import Mettapedia.GSLT.Logic.ResourceFrame
public import Mathlib.Data.Multiset.Replicate

/-!
# Peak reservations for nested work

A cut records the jobs simultaneously holding reservations. A sequence
has a join between its parts. Parallel siblings may overlap at arbitrary
phases. A waiting parent that retains a heap runs alongside its children
for accounting purposes. A cancellation request alone changes no cut.

The exact bound is on reservations. The bound on use additionally relies
on enforcement of each leaf's cap. Fuel spent on earlier steps is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Resources.NestedAdmission

open CappedAdmission
open Mettapedia.GSLT.SeparationAlgebra

inductive Plan where
  | empty
  | job (j : Job)
  | seq (p q : Plan)
  | par (p q : Plan)

/-- An observation during a run. Sibling clocks need not agree. -/
inductive Cut : Plan → Running → Prop where
  | idle (p : Plan) : Cut p []
  | live (j : Job) (t : Nat) : Cut (.job j) [(j, t)]
  | left {p q r} : Cut p r → Cut (.seq p q) r
  | right {p q r} : Cut q r → Cut (.seq p q) r
  | both {p q r s} : Cut p r → Cut q s → Cut (.par p q) (r ++ s)

def peak : Plan → Nat
  | .empty => 0
  | .job j => j.cap
  | .seq p q => max (peak p) (peak q)
  | .par p q => peak p + peak q

theorem capSum_append (r s : Running) : capSum (r ++ s) = capSum r + capSum s := by
  induction r with
  | nil => simp [capSum]
  | cons a r ih => simp [capSum, ih, Nat.add_assoc]

theorem Cut.bound {p : Plan} {r : Running} (h : Cut p r) : capSum r ≤ peak p := by
  induction h with
  | idle => exact Nat.zero_le _
  | live => simp [capSum, peak]
  | left _ ih => exact Nat.le_trans ih (le_max_left _ _)
  | right _ ih => exact Nat.le_trans ih (le_max_right _ _)
  | both _ _ ih ik =>
    rw [capSum_append]
    exact Nat.add_le_add ih ik

theorem attained (p : Plan) : ∃ r, Cut p r ∧ capSum r = peak p := by
  induction p with
  | empty => exact ⟨[], .idle _, by simp [capSum, peak]⟩
  | job j => exact ⟨_, .live j 0, by simp [capSum, peak]⟩
  | seq p q hp hq =>
    obtain ⟨r, hr, er⟩ := hp
    obtain ⟨s, hs, es⟩ := hq
    rcases Nat.le_total (peak p) (peak q) with h | h
    · exact ⟨_, .right hs, by rw [peak, max_eq_right h, es]⟩
    · exact ⟨_, .left hr, by rw [peak, max_eq_left h, er]⟩
  | par p q hp hq =>
    obtain ⟨r, hr, er⟩ := hp
    obtain ⟨s, hs, es⟩ := hq
    exact ⟨_, .both hr hs, by rw [capSum_append, er, es, peak]⟩

/-- A plan fits when every possible overlap fits. -/
def Fits (p : Plan) (budget : Nat) : Prop :=
  ∀ r, Cut p r → capSum r ≤ budget

theorem fits_iff (p : Plan) (b : Nat) : Fits p b ↔ peak p ≤ b := by
  obtain ⟨r, h, e⟩ := attained p
  exact ⟨fun ok => e ▸ ok r h, fun le _ cut => Nat.le_trans cut.bound le⟩

/-- A child sequence can reuse the same grant after joining. -/
theorem seq_iff (p q : Plan) (b : Nat) :
    Fits (.seq p q) b ↔ Fits p b ∧ Fits q b := by
  simp only [fits_iff, peak, max_le_iff]

/-- A fork splits one grant. Unused capacity may go to either child. -/
theorem par_iff (p q : Plan) (b : Nat) :
    Fits (.par p q) b ↔ sepConj (Fits p) (Fits q) b := by
  simp only [fits_iff, peak, sepConj]
  constructor
  · intro h
    exact ⟨peak p, b - peak p, trivial, by omega, Nat.le_refl _, by omega⟩
  · rintro ⟨x, y, _, rfl, hx, hy⟩
    exact Nat.add_le_add hx hy

/-- The frame includes retained parents, pending cleanup and unrelated
jobs. A frame within its share can change independently of the child. -/
theorem framed_use {p : Plan} {r frame : Running} {b f : Nat}
    (h : Fits p b) (cut : Cut p r) (hf : capSum frame ≤ f) :
    total capped (frame ++ r) ≤ f + b := by
  apply Nat.le_trans (total_capped_le_capSum _)
  rw [capSum_append]
  exact Nat.add_le_add hf (h r cut)

/-- A positive reservation cannot be lent to two simultaneous copies. -/
theorem no_duplicate (p : Plan) (h : 0 < peak p) :
    Fits (.seq p p) (peak p) ∧ ¬ Fits (.par p p) (peak p) := by
  simp only [fits_iff, peak, max_self]
  omega

/-- The same batches under two schedules. -/
def batch (compose : Plan → Plan → Plan) (p : Plan) : Nat → Plan
  | 0 => .empty
  | n + 1 => compose p (batch compose p n)

theorem peak_parallel (p : Plan) (n : Nat) :
    peak (batch .par p n) = n * peak p := by
  induction n with
  | zero => simp [batch, peak]
  | succ n ih => rw [batch, peak, ih, Nat.succ_mul, Nat.add_comm]

theorem peak_serial (p : Plan) (n : Nat) :
    peak (batch .seq p (n + 1)) = peak p := by
  induction n with
  | zero => simp [batch, peak]
  | succ n ih => rw [batch, peak, ih, max_self]

/-- At each outer task the parent can retain a separate reservation. -/
theorem nested_peak (parent child : Plan) (outer inner : Nat) :
    peak (batch .par (.par parent (batch .seq child (inner + 1))) outer) =
      outer * (peak parent + peak child) := by
  rw [peak_parallel, peak, peak_serial]

example (j : Job) (h : j.cap = 1) :
    ¬ Fits (batch .par (batch .par (.job j) 6) 3) 6 := by
  rw [fits_iff, peak_parallel, peak_parallel, peak, h]
  decide

example (j : Job) (h : j.cap = 1) :
    Fits (batch .par (batch .seq (.job j) 6) 3) 3 := by
  rw [fits_iff, peak_parallel, peak_serial _ 5, peak, h]

section
open Mettapedia.GSLT.Causality.ResourceInteraction

universe u v
variable {R : Type u} [DecidableEq R] (S : System.{u,v} R)
  {s t : S.Site} (i : S.Instance s) (j : S.Instance t)

/-- Realize admission in the existing consume/read/produce calculus.
Each instance takes its reservation from a common bag of permits. The two
guards may read the same facts. Counting permits reflects admission only
when the frame cannot supply extra permits. -/
theorem concurrent_iff_split (p q : Plan) (permit : R) (b : Nat) (frame : Multiset R)
    (apart : permit ∉ frame)
    (ci : S.consume i = Multiset.replicate (peak p) permit)
    (cj : S.consume j = Multiset.replicate (peak q) permit)
    (ri : S.read i ≤ frame) (rj : S.read j ≤ frame) :
    S.Concurrent (Multiset.replicate b permit + frame) i j ↔
      sepConj (Fits p) (Fits q) b := by
  rw [← par_iff, fits_iff, peak]
  constructor
  · intro h
    have le := Multiset.count_le_of_le permit h.1
    rw [ci, cj, Multiset.count_add, Multiset.count_add, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.count_replicate_self,
        Multiset.count_replicate_self, Multiset.count_eq_zero_of_notMem apart] at le
    omega
  · intro h
    apply S.concurrent_of_shared_read _ i j frame ri rj
    rw [ci, cj, ← Multiset.replicate_add]
    exact add_le_add_left ((Multiset.replicate_le_replicate permit).2 h) _

omit [DecidableEq R] in
/-- Merely looking at available capacity lets two requests pass the
same check even when two reservations cannot fit. -/
theorem read_only_overbooks (p : Plan) (h : 0 < peak p) (permit : R)
    (ci : S.consume i = 0) (ri : S.read i = Multiset.replicate (peak p) permit) :
    S.Concurrent (Multiset.replicate (peak p) permit) i i ∧
      ¬ Fits (.par p p) (peak p) := by
  exact ⟨by simp [System.Concurrent, ci, ri], (no_duplicate p h).2⟩
end

#print axioms concurrent_iff_split
#print axioms read_only_overbooks
#print axioms attained
#print axioms par_iff
#print axioms framed_use
#print axioms no_duplicate

end Mettapedia.Machines.Resources.NestedAdmission
