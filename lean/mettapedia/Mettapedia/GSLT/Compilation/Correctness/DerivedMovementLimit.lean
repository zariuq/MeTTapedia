module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementPeel

/-!
# Every finite observation agrees later, yet the runs stay distinct

Place one retry and one certificate in each block. The certificates
on one side use one more leading reflexivity at each tick. After k
revisions precisely the first k blocks agree with the other history.
Every tick of either execution still contains the very same firing.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Audit

open Signal (machine retrying)
open Retry (retry)

def stream (cost : ℕ → ℕ) : Stream machine :=
  ⟨⟨fun _ => retry,fun i => [retrying.val,record (cost i)],by
      intro i
      exact (cons ..).mpr ⟨rfl,retrying.property,
        (cons ..).mpr ⟨rfl,legal _,(nil ..).mpr rfl⟩⟩⟩,
    fun i => ⟨i,le_rfl,List.cons_ne_nil _ _⟩⟩

def short := stream (fun _ => 0)
def growing := stream (fun n => n+1)

theorem pulse (n : ℕ) : reduction.edit^[n] retrying.val = retrying.val :=
  Function.iterate_fixed (show reduction.edit retrying.val = retrying.val from rfl) n

theorem row (cost : ℕ → ℕ) (k i : ℕ) :
    (reduction.update^[k] (stream cost)).val.part i =
      [retrying.val,record (cost i-k)] := by
  rw [Revision.parts]
  change List.map _ [retrying.val,record (cost i)] = _
  rw [List.map_cons,List.map_cons,List.map_nil,pulse,remaining]

theorem same_firings (k i : ℕ) :
    proper ((reduction.update^[k] growing).val.part i) =
      proper ((reduction.update^[k] short).val.part i) := by
  rw [growing,short,row,row]
  rfl

theorem same_at (k i : ℕ) :
    (reduction.update^[k] growing).val.part i =
      (reduction.update^[k] short).val.part i ↔ i < k := by
  rw [growing,short,row,row,List.cons.injEq,List.cons.injEq,exact_steps.eq_iff]
  simp [Nat.sub_eq_zero_iff_le]

theorem equal_segment (k n : ℕ) (enough : n ≤ k) :
    (reduction.update^[k] growing).val.segment 0 n =
      (reduction.update^[k] short).val.segment 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Run.segment,Run.segment,ih (by omega),Nat.zero_add,(same_at k n).mpr enough]

theorem bound (n k : ℕ) :
    reduction.path^[k] (growing.val.take 0 n) = reduction.path^[k] (short.val.take 0 n) ↔ n ≤ k := by
  rw [Revision.commute,Revision.commute]
  constructor
  · intro yes
    cases n with
    | zero => exact Nat.zero_le _
    | succ i =>
      have eq := congrArg (fun p => p.steps.getLast?) yes
      change ((reduction.update^[k] growing).val.segment 0 (i+1)).getLast? =
        ((reduction.update^[k] short).val.segment 0 (i+1)).getLast? at eq
      rw [Run.segment,Run.segment,Nat.zero_add,growing,short,row,row] at eq
      rw [List.getLast?_append,List.getLast?_append] at eq
      have same := exact_steps (show record (i+1-k) = record (0-k) from Option.some.inj eq)
      omega
  · intro enough
    apply Path.ext
    · change (reduction.update^[k] growing).val.state 0 = (reduction.update^[k] short).val.state 0
      rw [Revision.points,Revision.points]
      rfl
    · change (reduction.update^[k] growing).val.state (0+n) =
        (reduction.update^[k] short).val.state (0+n)
      rw [Revision.points,Revision.points]
      rfl
    exact equal_segment k n enough

theorem finite : reduction.AtEveryDepth growing short :=
  fun i => (reduction.past ..).mpr ⟨i,(bound ..).mpr le_rfl⟩

theorem apart :
    stream_strict.pack reduction.series 0 {growing} ≠
      stream_strict.pack reduction.series 0 {short} := by
  intro eq
  obtain ⟨k,same⟩ := (reduction.future ..).mp eq
  have wrong := (same_at k k).mp (congrArg (fun t => t.val.part k) same)
  exact lt_irrefl _ wrong

end Audit

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
