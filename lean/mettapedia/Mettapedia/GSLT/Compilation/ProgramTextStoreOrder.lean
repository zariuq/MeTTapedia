module

public import Mettapedia.GSLT.Compilation.ProgramTextRounds

/-! # The order of a positive set store is invisible even to its work meter

Two initial lists can contain the same facts in different orders or with
different repetitions. All synchronous snapshots have the same support.
This preserves both tests made by the paid inspector, hence its first
terminal cost and the complete outcome as a set.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ProgramText.Execution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open EvaluationLocalWords.FiniteRounds

def measured (r : Meter) := (r.states,r.work,r.outcome.map List.toFinset)

theorem order_invariant {rules xs ys} (good : rules.all covered = true)
    (gx : ∀ x ∈ xs, isGroundAtom x = true) (gy : ∀ y ∈ ys, isGroundAtom y = true)
    (same : xs.toFinset = ys.toFinset) (halts : List Atom) (limit : Nat) :
    measured (Observer.run (advance rules) halts limit (begin_ xs)) =
      measured (Observer.run (advance rules) halts limit (begin_ ys)) := by
  let step := advance rules
  let l := begin_ xs
  let r := begin_ ys
  have membership (j) (x : Atom) : x ∈ (step^[j] l).rows ↔ x ∈ (step^[j] r).rows := by
    exact Set.ext_iff.mp ((stage_exact good gx j).trans (same ▸ (stage_exact good gy j).symm)) _
  have support (j) : (step^[j] l).rows.toFinset = (step^[j] r).rows.toFinset := by
    ext x; exact (List.mem_toFinset.trans (membership j x)).trans List.mem_toFinset.symm
  have terminal (j) : Observer.terminalAt step halts l j = Observer.terminalAt step halts r j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Observer.terminalAt,stopped,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
    simp only [membership]
  by_cases hit : ∃ j < limit, Observer.terminalAt step halts l j = true
  · let n := Nat.find hit
    obtain ⟨le,last⟩ := Nat.find_spec hit
    have first (j) (lt : j < n) : Observer.terminalAt step halts l j = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => (Nat.find_min hit lt) ⟨lt_trans lt le,yes⟩
    have paid : n+1+(limit-(n+1)) = limit := by omega
    rw [←paid, Observer.finishes first last, Observer.finishes (fun j lt => (terminal j) ▸ first j lt) ((terminal n) ▸ last)]
    simp [measured,support n]
    rfl
  · have early (j) (lt : j < limit) : Observer.terminalAt step halts l j = false :=
      Bool.eq_false_iff.mpr (fun yes => hit ⟨j,lt,yes⟩)
    rw [Observer.exhausted early,Observer.exhausted (fun j lt => (terminal j) ▸ early j lt)]

end Mettapedia.GSLT.Compilation.ProgramText.Execution
