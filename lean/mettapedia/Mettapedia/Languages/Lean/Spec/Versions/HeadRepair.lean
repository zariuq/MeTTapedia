module

public import Mettapedia.GSLT.Dynamics.RegionSliceReuse
public import Mettapedia.Languages.Lean.Spec.Versions.HeadStability

/-!
# Head evaluation across changes of theory and fuel

The store used for validation includes the level context and safety.
A settled result remains available down to the first budget that observed
finality. A shorter budget only sees exhaustion. If validation fails,
retain the maximal prefix of complete attempts and repair the suffix.
All statements here concern operational head results. Publishing a typed
equality still requires checking the endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Head

open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines AdaptiveSlice
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability

variable {t u : Theory} {U V : Nat} {s d : DefinitionSafety} {q : Residual} {n m : Nat}

/-- Without an observation of finality, a shorter allowance can still be
classified by the validated debit. -/
theorem short_out (ok : validate u V d (observe t U s n q))
    (short : m ≤ (observe t U s n q).answer.2) : answer u V d m q = .out := by
  have same : observe u V d n q = observe t U s n q :=
    service.machine.validated ((ReadOnlyQuery.checkReads_iff _ _).mp ok)
  rw [← same] at short
  have full : (observe u V d m q).answer.2 = m :=
    service.machine.exhausts_to_debit short
  simp [answer,status,full]

/-- Decisions at *all* new budgets follow from a validated final slice.
The debit alone would omit the last attempt to advance. -/
theorem retime (ok : validate u V d (observe t U s n q))
    (settled : answer t U s n q ≠ .out) (m : Nat) :
    answer u V d m q =
      if (observe t U s n q).answer.2 < m then answer t U s n q else .out := by
  have same : observe u V d n q = observe t U s n q :=
    service.machine.validated ((ReadOnlyQuery.checkReads_iff _ _).mp ok)
  have done := enough.mp settled
  split
  · rename_i fits
    have result : observe u V d m q = observe t U s n q := by
      rw [← same] at fits done ⊢
      exact service.machine.finished_at done fits
    rw [answer,answer,result,status,status,ite_eq_left fits,ite_eq_left done]
  · rename_i short
    exact short_out ok (Nat.le_of_not_gt short)

theorem retime_iff (ok : validate u V d (observe t U s n q))
    (settled : answer t U s n q ≠ .out) :
    answer u V d m q = answer t U s n q ↔ (observe t U s n q).answer.2 < m := by
  rw [retime ok settled]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (Ne.symm settled) (by assumption)

abbrev Checkpoint (q : Residual) := service.machine.Snapshot q

def checkpoint (t : Theory) (U : Nat) (s : DefinitionSafety) (n : Nat) (q : Residual) :
    Checkpoint q :=
  service.machine.capture (symbol t U s) n q

def repair (u : Theory) (V : Nat) (d : DefinitionSafety) (m : Nat) (saved : Checkpoint q) :=
  service.machine.revise (symbol u V d) m saved

theorem repaired (saved : Checkpoint q) :
    (repair u V d m saved).1 = checkpoint u V d m q :=
  service.machine.revise_exact _ _ _

def result (m : Nat) (saved : Checkpoint q) :=
  status m (Machine.summarize q saved.journal).answer

theorem repaired_answer (saved : Checkpoint q) :
    result m (repair u V d m saved).1 = answer u V d m q := by
  rw [repaired,result,checkpoint,Machine.capture,Machine.summarize_record]
  rfl

/-- Which exact slice replies can be carried across this particular edit?
The test ranges over complete attempts, so a failed final lookup can be
the first invalidated observation. -/
theorem retained (k : Nat) :
    k ≤ (repair u V d m (checkpoint t U s n q)).2 ↔
      k ≤ min n ((observe t U s n q).answer.2 + 1) ∧ k ≤ m ∧
        (⟨k,observe t U s k q⟩ : Sigma (Slices.Reply Residual Key (Delayed.Reply Expr))) ∈
          Reuse.safe (Slices.prior service.machine)
            (Slices.current service.machine (symbol u V d)) Set.univ Set.univ := by
  have cut := Slices.retained_iff service.machine (symbol u V d) (symbol t U s,q) n m k
  rw [Machine.record_length] at cut
  exact cut

/-- An extending theory and a live old residual suffice to retain every
attempt that fits. Absent replies need the more general validation test. -/
theorem retain_live (more : Grows t u) (live : (observe t U s n q).answer.1 ≠ none)
    (increase : n ≤ m) :
    (repair u U s m (checkpoint t U s n q)).2 =
      min n ((observe t U s n q).answer.2 + 1) := by
  let rows := service.machine.record (symbol t U s) n q
  have valid := live_valid more live
  have equal : rows = service.machine.record (symbol u U s) n q :=
    (service.machine.record_iff _ _ n q).mpr valid
  have short : rows.length ≤ n := (service.machine.record_length _ n q).le.trans (min_le_left _ _)
  have agrees : validate u U s (observe t U s rows.length q) := by
    apply (service.machine.record_iff _ _ _ _).mp
    rw [← service.machine.record_take (symbol t U s) short,
      ← service.machine.record_take (symbol u U s) short]
    exact congrArg (List.take rows.length) equal
  have cut := service.machine.kept_reads_iff (symbol t U s) (symbol u U s) n m q
  rw [← show rows.length = min n ((observe t U s n q).answer.2 + 1) from
    service.machine.record_length _ _ _]
  exact le_antisymm ((cut _).mp le_rfl).1 ((cut _).mpr ⟨le_rfl,short.trans increase,agrees⟩)

end Mettapedia.Languages.Lean.Spec.Revision.Head
