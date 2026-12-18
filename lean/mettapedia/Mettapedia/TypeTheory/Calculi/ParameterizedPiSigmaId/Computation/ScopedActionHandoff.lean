module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionFocus

/-!
# Staging a dependent computation between its two components

The first computation runs to completion on its own. Each successful
occurrence becomes the environment of the next computation. There is
no machine handoff if even one result is still pending. The second
program and primitive responses can be supplied after the first cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace.Handoff

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open Mettapedia.GSLT.Distinction FrontierOccurrences
open PolarizedNeed PolarizedNeedMachine PolarizedNeedMachine.Settlement
open ScopedComputation (Code)

variable {H O E F U : Type} {n m v k : ℕ}

abbrev State (H O E F U : Type) (m : ℕ) := NeedMachine H O E F U m

variable (tag : O → Option E) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId)

def mount (s : State H O E F U m) (r : Reading H E m) : Focus H O E F U (n+1) v k m :=
  ⟨s.world,s.work,r.answer,consSub r.answer σ,env,cells⟩

def issue (q : Code H O (n+1)) (s : State H O E F U m) : Option (State H O E F U m) :=
  (inspect s).map fun r => (mount σ env cells s r).plug (compile tag q)

def transfer (q : Code H O (n+1)) (xs : List (State H O E F U m)) :=
  xs.mapM (issue tag σ env cells q)

variable (g : O → Tm H m → Tm H m) (q : Code H O (n+1))

def continuation (x : Tm H m) := plan tag g (consSub x σ) q

theorem start_pending (p : Closure H O E m) :
    issue tag σ env cells q (start (F := F) (U := U) p) = none := rfl

theorem issue_one {s : State H O E F U m} {r : Reading H E m}
    (seen : inspect s = some r) (bounded : SlotBound s.world) :
    ∃ t, issue tag σ env cells q s = some t ∧ t.world = s.world ∧ t.work = s.work ∧
      (observe (implementation g) E).Settles inspect [t]
        (((continuation tag σ g q r.answer).readings.map (Plan.combine true r)).map some)
        (continuation tag σ g q r.answer).cost := by
  let z := mount σ env cells s r
  refine ⟨z.plug (compile tag q),by rw [issue,seen]; rfl,rfl,rfl,?_⟩
  have logged : history s.world = r.history := by
    unfold inspect at seen
    split at seen <;> cases seen
    rfl
  have agree : z.prepend = Plan.combine true r := by
    funext x
    simp only [Focus.prepend,z,mount,logged,Plan.combine,Plan.pairIf,ite_true]
  rw [← agree,List.map_map]
  exact z.compiled tag q bounded

def nextRows (rs : List (Reading H E m)) :=
  rs.flatMap fun r => (continuation tag σ g q r.answer).readings.map (Plan.combine true r)

def nextCost (rs : List (Reading H E m)) :=
  (rs.map fun r => (continuation tag σ g q r.answer).cost).sum

theorem transfer_all {xs : List (State H O E F U m)} {rs : List (Reading H E m)}
    (seen : xs.map inspect = rs.map some)
    (bounded : ∀ s ∈ xs, SlotBound s.world) :
    ∃ ys, transfer tag σ env cells q xs = some ys ∧
      xs.map Machine.world = ys.map Machine.world ∧ xs.map Machine.work = ys.map Machine.work ∧
      (observe (implementation g) E).Settles inspect ys
        ((nextRows tag σ g q rs).map some) (nextCost tag σ g q rs) := by
  induction xs generalizing rs with
  | nil =>
    cases rs with
    | nil =>
      refine ⟨[],rfl,rfl,rfl,0,fun n _ => ?_⟩
      simp only [OrderedSystem.runFrontier_nil,List.all_nil,List.map_nil,true_and]
      refine ⟨rfl,?_⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Ledger.Stage.count_succ]
        exact (Nat.zero_add _).trans (ih (Nat.zero_le _))
    | cons => cases seen
  | cons s xs ih =>
    cases rs with
    | nil => cases seen
    | cons r rs =>
      obtain ⟨one,many⟩ := List.cons.inj seen
      obtain ⟨t, issued, world, cost, last⟩ :=
        issue_one tag σ env cells g q one (bounded s (by simp))
      obtain ⟨ts, put, worlds, prices, rest⟩ :=
        ih many (fun b hb => bounded b (List.mem_cons_of_mem _ hb))
      refine ⟨t::ts,?_,?_,?_,?_⟩
      · unfold transfer at put ⊢
        rw [List.mapM_cons,issued,put]
        rfl
      · simp only [List.map_cons,worlds,world]
      · simp only [List.map_cons,prices,cost]
      · unfold nextRows nextCost
        rw [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons]
        exact last.append rest

def charges (xs : List (State H O E F U m)) :=
  (EffectOccurrences.visible (fun _ => true) xs).card

def continueWith (ys : List (State H O E F U m)) (fuel : ℕ) :=
  NeedLocalSteps.runFrontier (extension (implementation g)) fuel ys

theorem bounded {api : API H O F U m} (t : Closure H O E m) (fuel : ℕ) :
    ∀ x ∈ run api t fuel, SlotBound x.world := by
  apply NeedLocalSteps.frontier_preserves_world _ slotBoundWorldInvariant
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact SlotBound.of_empty _ rfl

theorem lawful {api : API H O F U m} (t : Closure H O E m) (fuel : ℕ) :
    (EffectOccurrences.book (fun _ => true)).Valid (run api t fuel) := by
  unfold run
  rw [← EffectOccurrences.resume_eq (fun _ => true)]
  apply Ledger.resume_valid
  exact EffectOccurrences.initial_valid _
    (by simp [start,ReceiptGraph.SerialBound,ReceiptGraph.empty])

theorem after_cut {api : API H O F U m} {t : Closure H O E m} {fuel : ℕ} {r : Plan H E m}
    (seen : (run api t fuel).map inspect = r.readings.map some)
    (charged : charges (run api t fuel) = r.cost) :
    let xs := run api t fuel
    let full := r.seq true (continuation tag σ g q)
    ∃ ys, transfer tag σ env cells q xs = some ys ∧
      xs.map Machine.world = ys.map Machine.world ∧ xs.map Machine.work = ys.map Machine.work ∧
      ∃ cut, ∀ n ≥ cut,
        let out := continueWith g ys n
        out.all isHalted = true ∧ out.map inspect = full.readings.map some ∧
        charges out = full.cost := by
  obtain ⟨ys,ready,worlds,work,done⟩ :=
    transfer_all tag σ env cells g q seen (bounded t fuel)
  have ok := EffectOccurrences.valid_same _ worlds (lawful t fuel)
  obtain ⟨cut,h⟩ := done.large_enough ok
  refine ⟨ys,ready,worlds,work,cut,fun n le => ?_⟩
  have result := h n le
  have prior : charges ys = r.cost := by
    unfold charges EffectOccurrences.visible at charged ⊢
    rw [← EffectOccurrences.archive_same _ worlds,charged]
  unfold continueWith
  rw [← NeedLocalSteps.ordered_run]
  exact ⟨result.1,result.2.1,result.2.2.trans (congrArg (· + _) prior)⟩

/-- The first stopping bound is independent of the second program,
its lexically scoped parameters and the later service. No equality
between the two services is required. -/
theorem stages {api : API H O F U m} {t : Closure H O E m} {r : Plan H E m}
    (ok : Realizes api t r) :
    ∃ cut, ∀ n₁ ≥ cut,
      let xs := run api t n₁
      xs.all isHalted = true ∧ xs.map inspect = r.readings.map some ∧ charges xs = r.cost ∧
      ∀ {n v k : ℕ} (tag : O → Option E) (σ : Sub H n m)
        (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId)
        (g : O → Tm H m → Tm H m) (q : Code H O (n+1)),
        let full := r.seq true (continuation tag σ g q)
        ∃ ys, transfer tag σ env cells q xs = some ys ∧
          xs.map Machine.world = ys.map Machine.world ∧ xs.map Machine.work = ys.map Machine.work ∧
          ∃ bound, ∀ n₂ ≥ bound,
            let out := continueWith g ys n₂
            out.all isHalted = true ∧ out.map inspect = full.readings.map some ∧
            charges out = full.cost := by
  obtain ⟨cut,h⟩ := ok.exact
  refine ⟨cut,fun n₁ le => ?_⟩
  obtain ⟨done,seen,paid⟩ := h n₁ le
  refine ⟨done,seen,paid,?_⟩
  intro _ _ _ a b c d e f
  exact after_cut a b c d e f seen paid

def execute (p : Code H O n) (fuel : ℕ) : List (State H O E F U m) :=
  run (implementation g) ⟨n,v,k,compile tag p,σ,env,cells⟩ fuel

/-- Stable interpretation: splitting a dependent pair into two
computations changes neither the ordered histories nor the number
of distinct source actions. It may change administrative work. -/
theorem stable (p : Code H O n) :
    ∃ cut, ∀ n₁ ≥ cut,
      ∃ ys : List (State H O E F U m),
        transfer tag σ env cells q (execute tag σ env cells g p n₁) = some ys ∧
        ∃ bound, ∀ n₂ ≥ bound,
          let separate := continueWith g ys n₂
          let combined := execute (F := F) (U := U) tag σ env cells g (.sequenceSigma p q) n₂
          separate.all isHalted = true ∧ combined.all isHalted = true ∧
          separate.map inspect = combined.map inspect ∧ charges separate = charges combined := by
  obtain ⟨cut,h⟩ := stages (realize_compile (F := F) (U := U) tag g p σ env cells)
  obtain ⟨later,l⟩ := (realize_compile (F := F) (U := U) tag g (.sequenceSigma p q) σ env cells).exact
  refine ⟨cut,fun n₁ le => ?_⟩
  obtain ⟨ys,ready,_,_,bound,s⟩ := (h n₁ le).2.2.2 tag σ env cells g q
  refine ⟨ys,ready,max bound later,fun n₂ hn => ?_⟩
  obtain ⟨halt,answers,paid⟩ := s n₂ (le_trans (le_max_left ..) hn)
  obtain ⟨stop,results,count⟩ := l n₂ (le_trans (le_max_right ..) hn)
  exact ⟨halt,stop,answers.trans results.symm,paid.trans count.symm⟩

theorem pending_blocks (t : Closure H O E m) (ss : List (State H O E F U m)) :
    transfer tag σ env cells q (start t :: ss) = none := by
  rw [transfer,List.mapM_cons,start_pending]
  rfl

theorem transfer_iff (ss : List (State H O E F U m)) :
    (transfer tag σ env cells q ss).isSome = true ↔ ∀ s ∈ ss, (inspect s).isSome = true := by
  induction ss with
  | nil => simp [transfer]
  | cons s ss ih =>
    rw [List.forall_mem_cons,← ih]
    unfold transfer
    rw [List.mapM_cons]
    cases h : inspect s <;> cases ss.mapM (issue tag σ env cells q) <;> simp [issue,h]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace.Handoff
