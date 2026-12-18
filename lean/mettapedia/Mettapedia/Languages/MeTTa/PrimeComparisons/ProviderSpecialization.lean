module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderJurisdiction
public import Mettapedia.Machines.ReadOnlyQuery.SharedReads
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedRetiming

/-!
# Specializing the real provider frontier

The split occurs between the two primitive calls on each branch. The
first wave of requests becomes fixed; the second remains live even when
its argument mentions the first answer. All final machines, receipts and
event histories are retained. External reads count physical requests to
a pure table, not computation time, allocation, or invocations with effects.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSpecialization

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Mettapedia.Machines.Specialization.PlanCapture (prepare)
open Mettapedia.Machines
open ProviderStrategies ProviderMemory Queries

abbrev Key := Input Tower.Head Operation 0
abbrev Result := Output Tower.Head Empty Empty 0

def handle (service : Service) : Handler Tower.Head Operation Empty Empty 0 :=
  fun op x => .value (service op x)

def route (tick : ℕ) (q : Key) : Key ⊕ Key :=
  if tick < 33 then .inl q else .inr q

def table (service : Service) (k : Key) : Result := handle service k.1 k.2

variable (s t u : Service) (a : Term) (b : Tower.Tm 1)

def program (a : Term) (b : Tower.Tm 1) := explore route (start a b) 44

def requests (s : Service) (a : Term) (b : Tower.Tm 1) : List (ℕ × Key) :=
  let first : Key := (.check, subst Fin.elim0 a)
  let second : Key := (.check, subst (Fin.cases (ask s a) Fin.elim0) b)
  [(25,first), (25,first), (32,first), (32,first),
   (38,second), (38,second), (38,second), (38,second), (41,second), (41,second)]

set_option maxHeartbeats 1500000 in
theorem visits_exact :
    visits (fun k => resolve (Sum.elim (table s) (table t)) (route k))
        (start a b) 44 = requests s a b := by
  run_tac ProviderDeclaration.byConversion

def frozenRead (s : Service) (a : Term) : Key × Result :=
  ((.check, subst Fin.elim0 a), .value (ask s a))

def liveRead (s t : Service) (a : Term) (b : Tower.Tm 1) : Key × Result :=
  ((.check, subst (Fin.cases (ask s a) Fin.elim0) b), .value (second t b (ask s a)))

def prepared (s : Service) (a : Term) (b : Tower.Tm 1) :=
  prepare (table s) (program a b)

set_option maxHeartbeats 1500000 in
theorem prefix_exact :
    (prepared s a b).prefixReads = List.replicate 4 (frozenRead s a) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 1500000 in
theorem residual_exact :
    ReadOnlyQuery.run (Sum.elim (table u) (table t)) (prepared s a b).residual =
      ⟨continueWith s t a b, List.replicate 6
        (Sum.inr (liveRead s t a b).1, (liveRead s t a b).2)⟩ := by
  run_tac ProviderDeclaration.byConversion

/-- Reusing the prepared query validates only one key, even though
the prefix records four occurrences. -/
theorem valid_iff :
    ReadOnlyQuery.Agrees (table t) (prepared s a b).prefixReads ↔ ask s a = ask t a := by
  rw [prefix_exact]
  constructor
  · intro valid
    have same := valid (frozenRead s a) (List.mem_replicate.mpr ⟨by decide, rfl⟩)
    exact (Produced.value.inj same).symm
  · intro eq r hr
    rw [(List.mem_replicate.mp hr).2]
    exact congrArg Produced.value eq.symm

theorem prepared_iff :
    prepared s a b = prepared t a b ↔ cut s a b = cut t a b := by
  rw [cut_eq_iff, ← valid_iff s t a b]
  exact Specialization.PlanCapture.prepare_eq_iff ..

theorem staged :
    ((prepared s a b).resume (table u) (table t)).answer = continueWith s t a b := by
  simp only [Specialization.PlanCapture.Plan.resume, residual_exact]

theorem fresh_iff :
    ((prepared s a b).resume (table t) (table t)).answer = run t 44 (start a b) ↔
      ReadOnlyQuery.Agrees (table t) (prepared s a b).prefixReads := by
  rw [staged, resume_eq_fresh_iff, valid_iff]

abbrev sharedQuery (a : Term) (b : Tower.Tm 1) :=
  ReadOnlyQuery.SharedReads.remember id (program a b) (fun _ => none)

def both (s t : Service) := Sum.elim (table s) (table t)

theorem shared_correct (memory : Key ⊕ Key → Result) :
    (ReadOnlyQuery.run memory (sharedQuery a b)).answer =
      ReadOnlyQuery.run memory (program a b) :=
  ReadOnlyQuery.SharedReads.answer id memory (program a b) _ (fun _ _ h => by cases h)

theorem ten_requests :
    ReadOnlyQuery.SharedReads.requests id (both s t) (program a b) =
      List.replicate 4 (.inl (frozenRead s a).1) ++
      List.replicate 6 (.inr (liveRead s t a b).1) := by
  rw [ReadOnlyQuery.SharedReads.requests, Function.comp_id, program,
    both, explore_reads, visits_exact]
  rfl

private theorem two_keys (x y : Key) :
    ((List.replicate 4 (Sum.inl x) ++ List.replicate 6 (Sum.inr y) :
      List (Key ⊕ Key))).dedup.length = 2 := by
  simp [List.replicate_succ]

private theorem replies_nontrivial : Nontrivial Result :=
  ⟨.value (.const .anonymous), .value (.refl (.const .anonymous)), by intro h; cases h⟩

theorem two_probes :
    (ReadOnlyQuery.run (both s t) (sharedQuery a b)).reads.length = 2 := by
  let _ := replies_nontrivial
  rw [sharedQuery, ReadOnlyQuery.SharedReads.cold_count, ten_requests, two_keys]

/-- No implementation preserving the observation for arbitrary backing
tables can skip either of the two addresses on this path. -/
theorem probes_lower_bound
    (impl : ReadOnlyQuery.Program (Key ⊕ Key) Result
      (ReadOnlyQuery.Observation (Key ⊕ Key) Result (List State)))
    (exactRun : ∀ memory, (ReadOnlyQuery.run memory impl).answer =
      ReadOnlyQuery.run memory (program a b)) :
    2 ≤ (ReadOnlyQuery.run (both s t) impl).reads.length := by
  let _ := replies_nontrivial
  rw [← two_probes s t a b]
  exact ReadOnlyQuery.SharedReads.optimal id _ _ (fun _ => none)
    (fun _ _ h => by cases h) impl (fun m _ => exactRun m)

theorem run_result :
    (ReadOnlyQuery.run (both s t) (program a b)).answer = continueWith s t a b := by
  rw [both, ← Specialization.PlanCapture.resume_eq_run (table s) (table s) (table t)
    (program a b) (Specialization.PlanCapture.prepare_valid _ _)]
  exact staged s t s a b

def unversioned (a : Term) (b : Tower.Tm 1) :=
  ReadOnlyQuery.SharedReads.remember (Sum.elim id id) (program a b) (fun _ => none)

private theorem merge_table :
    table s ∘ Sum.elim (id : Key → Key) (id : Key → Key) = both s s := by
  funext k
  cases k <;> rfl

theorem unversioned_run :
    (ReadOnlyQuery.run (table s) (unversioned a b)).answer =
      ReadOnlyQuery.run (both s s) (program a b) := by
  rw [unversioned, ReadOnlyQuery.SharedReads.answer _ _ _ _ (by intro _ _ h; cases h)]
  rw [merge_table]

theorem one_probe_same_input :
    (ReadOnlyQuery.run (table s) (unversioned a (rename wk a))).reads.length = 1 := by
  let _ := replies_nontrivial
  rw [unversioned, ReadOnlyQuery.SharedReads.cold_count,
    ReadOnlyQuery.SharedReads.requests, merge_table, program, both, explore_reads, visits_exact]
  have same : subst (Fin.cases (ask s a) Fin.elim0) (rename wk a) = subst Fin.elim0 a := by
    rw [subst_rename]
    rfl
  rw [requests]
  simp only [same]
  change (List.replicate 10 ((.check, subst Fin.elim0 a) : Key)).dedup.length = 1
  simp [List.replicate_succ]

/-- The criterion is pointwise at the *adaptive* second query. The two
services can disagree arbitrarily elsewhere. -/
theorem forget_epochs_iff :
    (ReadOnlyQuery.run (table s) (unversioned a b)).answer =
      ReadOnlyQuery.run (both s t) (program a b) ↔
      second s b (ask s a) = second t b (ask s a) := by
  rw [unversioned_run, program, replay_iff, both, visits_exact]
  simp [requests, route, both, table, handle, second]

open ProviderJurisdiction

/-- The input expression and its instantiated query did not change.
The proof checker now answers from a different jurisdiction. -/
theorem one_probe_unsound (old current : Scope) (changeScope : old ≠ current) :
    let arg := candidateTerm (n := 0) (exampleAt old)
    let cached := unversioned arg (rename wk arg)
    (ReadOnlyQuery.run (table (checkAt old)) cached).reads.length = 1 ∧
    (ReadOnlyQuery.run (table (checkAt old)) cached).answer ≠
      ReadOnlyQuery.run (both (checkAt old) (checkAt current)) (program arg (rename wk arg)) := by
  refine ⟨one_probe_same_input .., ?_⟩
  rw [Ne, forget_epochs_iff]
  simp only [second, subst_rename]
  change ask (checkAt old) (candidateTerm (exampleAt old)) ≠
    ask (checkAt current) (candidateTerm (exampleAt old))
  rw [Ne, reads_first, reads_first, receipt_eq_iff]
  exact fun h => changeScope (h.mp rfl)

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSpecialization
