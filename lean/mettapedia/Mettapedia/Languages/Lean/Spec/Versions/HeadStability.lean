module

public import Mettapedia.Machines.SliceDependencies
public import Mettapedia.Languages.Lean.Spec.Versions.ObservedHead

/-!
# What a fresh declaration can invalidate

An available head is either opaque or reducible. A fresh extension
preserves both observations. Missing heads need revalidation. A slice
whose residual has not entered refusal cannot have observed such a
miss, so a valid prefix remains reusable across any fresh extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Head

open HeadMachine
open Mettapedia.Machines Delayed
open _root_.Lean (DefinitionSafety)

variable {t u : Theory} {U : Nat} {s : DefinitionSafety} {k : Key}
    {x y T : Expr} {n m : Nat} {q : Residual}

theorem symbol_depends (same : t.visible.lookup k.1 = u.visible.lookup k.1) :
    symbol t U s k = symbol u U s k := by
  simp only [symbol,Check.constJ,Check.deltaJ,same]

theorem hit_kept (more : Grows t u) (found : symbol t U s k ≠ .absent) :
    symbol u U s k = symbol t U s k := by
  cases h : t.visible.lookup k.1 with
  | none => exact (found (by simp [symbol,Check.constJ,h])).elim
  | some ci => exact symbol_depends ((more.visible.lookup h).trans h.symm)

/-- In an extending environment, only the previously absent replies
require an explicit check. They include inaccessible symbols. -/
theorem valid_iff_misses (more : Grows t u) :
    validate u U s (observe t U s n q) = true ↔
      ∀ p ∈ (observe t U s n q).reads, p.2 = .absent → symbol u U s p.1 = .absent := by
  rw [validate_iff]
  constructor
  · intro valid p m miss
    exact (valid p m).trans miss
  · intro checked p m
    by_cases miss : p.2 = .absent
    · exact (checked p m miss).trans miss.symm
    · have atSource : symbol t U s p.1 = p.2 :=
        ReadOnlyQuery.run_agrees (symbol t U s) (service.machine.slice n q) p m
      exact (hit_kept more (by rwa [atSource])).trans atSource

private theorem step_reads (store : Key → Reply Expr) (q : Residual) :
    let seen := ReadOnlyQuery.run store (service.machine.advance q)
    seen.answer.getD q ≠ none → q ≠ none ∧ ∀ p ∈ seen.reads, p.2 ≠ .absent := by
  cases q with
  | none => exact fun bad => (bad rfl).elim
  | some state =>
    change (ReadOnlyQuery.run store (service.advance (some state))).answer.getD (some state) ≠ none →
      some state ≠ none ∧ ∀ p ∈ (ReadOnlyQuery.run store (service.advance (some state))).reads,
        p.2 ≠ .absent
    rw [Service.advance]
    cases move : step language.view state with
    | some => simp [ReadOnlyQuery.run]
    | none =>
      cases read : service.probe state with
      | none => simp [ReadOnlyQuery.run]
      | some a =>
        cases h : store a <;> simp [ReadOnlyQuery.run,h,Service.reply]

theorem live_reads (live : (observe t U s n q).answer.1 ≠ none) :
    ∀ p ∈ (observe t U s n q).reads, p.2 ≠ .absent :=
  (service.machine.dependencies (symbol t U s) (· ≠ none) (fun p => p.2 ≠ .absent)
    (step_reads _) n q live).2

theorem live_valid (more : Grows t u) (live : (observe t U s n q).answer.1 ≠ none) :
    validate u U s (observe t U s n q) = true :=
  (valid_iff_misses more).mpr fun p m miss => (live_reads live p m miss).elim

theorem success_forward (more : Grows t u)
    (ok : answer t U s n q = .ok y) (increase : n ≤ m) : answer u U s m q = .ok y := by
  have settled : answer t U s n q ≠ .out := by rw [ok]; nofun
  have live : (observe t U s n q).answer.1 ≠ none := by
    intro failed
    rw [answer,status,ite_eq_left (enough.mp settled),failed] at ok
    contradiction
  exact (stable (live_valid more live) settled increase).trans ok

end Mettapedia.Languages.Lean.Spec.Revision.Head
