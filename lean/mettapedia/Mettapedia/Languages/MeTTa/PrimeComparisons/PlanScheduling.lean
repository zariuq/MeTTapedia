module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyRevision
public import Mettapedia.Machines.Specialization.ServicePlans

/-!
# Scheduling a compiler query in a revisable world

Choosing when to prepare a plan is not choosing when to execute its client.
At a particular sequence of uses only the reads between the preparation
world and the *corresponding use* need to agree. A revision in between
may be visible to no use at all. The observation includes all replies.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.PlanScheduling

open Atlas.StrategyRevision

variable {W V : Type}

private theorem runFrom_map (strategy : Strategy) (read : W → V) (w : W)
    (cache : Option W) (script : List (Step W)) :
    runFrom strategy read w (cache.map read) script =
      (runFrom strategy id w cache script).map read := by
  induction script generalizing w cache with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | revise f => exact ih _ _
    | use =>
      cases strategy <;> cases cache <;>
        simp only [runFrom, Option.map, Option.getD, List.map_cons, id] <;>
        first | exact congrArg (_ :: ·) (ih _ (some _)) | exact congrArg (_ :: ·) (ih _ none)

/-- Sampling worlds first and then reading them gives the same values.
This does not replace effects by observations of their results. -/
theorem samples (strategy : Strategy) (read : W → V) (w : W) (script : List (Step W)) :
    run strategy read w script = (run strategy id w script).map read := by
  unfold run
  split <;> [exact runFrom_map _ _ _ (some _) _; exact runFrom_map _ _ _ none _]

theorem same_uses_iff (strategy : Strategy) (read : W → V) (w : W) (script : List (Step W)) :
    run strategy read w script = run .name read w script ↔
      List.Forall₂ (fun old now => read old = read now)
        (run strategy id w script) (run .name id w script) := by
  rw [samples strategy, samples .name]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]

open Mettapedia.Machines.Specialization.PlanCapture
open Mettapedia.Machines.ReadOnlyQuery (Program Agrees)
open Mettapedia.GSLT.Dynamics.ServiceResumption (runWorldsAt)
open Mettapedia.GSLT.Dynamics.ServiceResumption.Frontier (finish)
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers (BranchTrace)

variable {L I A : Type} (view : W → L → V) (query : Program (L ⊕ I) V A)

theorem at_uses (strategy : Strategy) (w : W) (script : List (Step W)) :
    run strategy (fun v => prepare (view v) query) w script =
      run .name (fun v => prepare (view v) query) w script ↔
      List.Forall₂ (fun old now => Agrees (view now) (prepare (view old) query).prefixReads)
        (run strategy id w script) (run .name id w script) := by
  rw [same_uses_iff]
  exact ⟨List.Forall₂.imp (fun _ _ => (prepare_eq_iff ..).mp),
    List.Forall₂.imp (fun _ _ => (prepare_eq_iff ..).mpr)⟩

/-- Even for a fixed choice of live inputs, states and clients, the
full execution test at each use is equivalent to equality of scheduled
plans. The client runs at use, never at preparation. -/
theorem clients_at_uses {State Value Event : Type*} (strategy : Strategy)
    (w : W) (script : List (Step W))
    (input : W → I → V) (state : W → State) (branch : W → BranchTrace)
    (client : W → A → Service (L ⊕ I) V State Value Event) :
    run strategy (fun v => prepare (view v) query) w script =
      run .name (fun v => prepare (view v) query) w script ↔
      List.Forall₂ (fun old now =>
        finish (R := fun _ => V) (Sum.elim (view now) (input now))
          ((prepare (view old) query).front (state now) (branch now) (client now)) =
        runWorldsAt (Sum.elim (view now) (input now)) ((asService query).bind (client now))
          (state now) (branch now))
        (run strategy id w script) (run .name id w script) := by
  rw [at_uses]
  exact ⟨List.Forall₂.imp (fun _ _ => (client_iff ..).mpr),
    List.Forall₂.imp (fun _ _ => (client_iff ..).mp)⟩

/-- If all allowed scripts must be interchangeable, even a single
intervening edit is observable by an immediate use. -/
theorem all_scripts (allowed : Set (W → W)) :
    let plan := fun v => prepare (view v) query
    (∀ w script, (∀ f, Step.revise f ∈ script → f ∈ allowed) →
        run .value plan w script = run .need plan w script ∧
        run .need plan w script = run .name plan w script) ↔
      ∀ f ∈ allowed, ∀ w, Agrees (view (f w)) (prepare (view w) query).prefixReads := by
  intro plan
  rw [strategies_agree_iff]
  exact ⟨fun h f hf w => (prepare_eq_iff ..).mp (h f hf w).symm,
    fun h f hf w => ((prepare_eq_iff ..).mpr (h f hf w)).symm⟩

namespace Incremental

open Mettapedia.Machines.ReadOnlyQuery (Reads checkReads checkReads_iff)

structure Charge where
  preparations : ℕ
  tests : ℕ
  deriving DecidableEq

variable [DecidableEq V]

/-- Short-circuit at the first discrepancy. Counts value comparisons,
not their internal cost. -/
def scan (mem : L → V) : Reads L V → Bool × ℕ
  | [] => (true,0)
  | (l,v) :: rest =>
    if mem l = v then
      let tail := scan mem rest
      (tail.1, tail.2 + 1)
    else (false,1)

theorem scan_spec (mem : L → V) (rs : Reads L V) :
    (scan mem rs).1 = checkReads mem rs ∧ (scan mem rs).2 ≤ rs.length := by
  induction rs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons r rs ih =>
    obtain ⟨l,v⟩ := r
    by_cases h : mem l = v
    · simp [scan,checkReads,h] at ih ⊢
      exact ih
    · simp [scan,checkReads,h]

/-- An empty slot, a possibly stale plan, or a plan established in the
current uninterrupted interval. None of these stores an old world. -/
inductive Slot (P : Type) where
  | empty
  | saved (plan : P)
  | current (plan : P)

def Slot.last {P : Type} : Slot P → Option P
  | .empty => none
  | .saved p | .current p => some p

def Slot.dirty {P : Type} : Slot P → Slot P
  | .empty => .empty
  | .saved p | .current p => .saved p

def Slot.hot {P : Type} : Slot P → Bool
  | .current _ => true
  | _ => false

def get (w : W) : Slot (Plan L I V A) → Plan L I V A × Charge
  | .empty => (prepare (view w) query, ⟨1,0⟩)
  | .current p => (p, ⟨0,0⟩)
  | .saved p =>
    let (ok,n) := scan (view w) p.prefixReads
    if ok then (p, ⟨0,n⟩) else (prepare (view w) query, ⟨1,n⟩)

def serve : W → Slot (Plan L I V A) → List (Step W) → List (Plan L I V A × Charge)
  | _, _, [] => []
  | w, c, .revise f :: rest => serve (f w) c.dirty rest
  | w, c, .use :: rest =>
    let answer := get view query w c
    answer :: serve w (.current answer.1) rest

inductive Sound (w : W) : Slot (Plan L I V A) → Prop
  | empty : Sound w .empty
  | saved (old : W) : Sound w (.saved (prepare (view old) query))
  | current : Sound w (.current (prepare (view w) query))

variable {view query} {w : W} {c : Slot (Plan L I V A)}

omit [DecidableEq V] in
theorem Sound.dirty (sound : Sound view query w c) (f : W → W) :
    Sound view query (f w) c.dirty := by
  cases sound with
  | empty => exact .empty
  | saved old => exact .saved old
  | current => exact .saved w

theorem get_spec (sound : Sound view query w c) :
    (get view query w c).1 = prepare (view w) query ∧
    ((get view query w c).2.preparations = 0 ↔
      c.last = some (prepare (view w) query)) ∧
    (get view query w c).2.preparations ≤ (if c.hot then 0 else 1) := by
  cases sound with
  | empty => simp [get, Slot.last, Slot.hot]
  | current => simp [get, Slot.last, Slot.hot]
  | saved old =>
    have eq := prepare_eq_iff (view old) (view w) query
    have valid : (scan (view w) (prepare (view old) query).prefixReads).1 = true ↔
        prepare (view old) query = prepare (view w) query := by
      rw [(scan_spec _ _).1, checkReads_iff, eq]
    simp only [get, Slot.last, Slot.hot]
    split <;> simp_all

def builds {P : Type} (served : List (P × Charge)) : ℕ :=
  (served.map fun x => x.2.preparations).sum

def tests {P : Type} (served : List (P × Charge)) : ℕ :=
  (served.map fun x => x.2.tests).sum

theorem serve_exact (script : List (Step W)) (sound : Sound view query w c) :
    (serve view query w c script).map Prod.fst =
      run .name (fun v => prepare (view v) query) w script ∧
    builds (serve view query w c script) ≤ readsInvalidating c.hot script := by
  induction script generalizing w c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons step rest ih =>
    cases step with
    | revise f =>
      have after := ih (sound.dirty f)
      have cold : c.dirty.hot = false := by cases c <;> rfl
      rw [cold] at after
      exact after
    | use =>
      have next := ih (w := w) (.current (view := view) (query := query))
      obtain ⟨exactPlan,_,le⟩ := get_spec sound
      have count : readsInvalidating c.hot (.use :: rest) =
          (if c.hot then 0 else 1) + readsInvalidating true rest := by
        cases c <;> simp [Slot.hot, readsInvalidating, Nat.add_comm]
      rw [count]
      simp only [serve, exactPlan, List.map_cons]
      refine ⟨congrArg (_ :: ·) next.1, ?_⟩
      simp only [builds, List.map_cons, List.sum_cons]
      exact Nat.add_le_add le next.2

/-- A one-slot schedule must serve the requested plans in order. It may
rebuild, or reuse the last plan if it is exactly the one required. There is
no second cache, plan mutation, or alternative producer in this cost model. -/
inductive Schedule {P : Type} : Option P → List P → ℕ → Prop
  | endOf (slot : Option P) : Schedule slot [] 0
  | reuse {p ps count} : Schedule (some p) ps count →
      Schedule (some p) (p :: ps) count
  | rebuild {p ps count} (slot : Option P) : Schedule (some p) ps count →
      Schedule slot (p :: ps) (count + 1)

theorem attainable (script : List (Step W)) (sound : Sound view query w c) :
    Schedule c.last (run .name (fun v => prepare (view v) query) w script)
      (builds (serve view query w c script)) := by
  induction script generalizing w c with
  | nil => exact .endOf _
  | cons step rest ih =>
    cases step with
    | revise f =>
      have later := ih (sound.dirty f)
      have same : c.dirty.last = c.last := by cases c <;> rfl
      rw [same] at later
      exact later
    | use =>
      have next := ih (w := w) (.current (view := view) (query := query))
      obtain ⟨eq,free,le⟩ := get_spec sound
      let price := (get view query w c).2.preparations
      have split : builds (serve view query w c (.use :: rest)) =
          builds (serve view query w (.current (prepare (view w) query)) rest) + price := by
        simp [serve, builds, eq, price, Nat.add_comm]
      rw [split]
      by_cases h : price = 0
      · rw [h, Nat.add_zero, free.mp h]
        exact .reuse next
      · have one : price = 1 := by unfold price at *; split at le <;> omega
        rw [one]
        exact .rebuild _ next

private theorem Schedule.first {P : Type} {slot : Option P} {p : P} {ps : List P} {count : ℕ}
    (h : Schedule slot (p :: ps) count) :
    (slot = some p ∧ Schedule (some p) ps count) ∨
      ∃ n, count = n + 1 ∧ Schedule (some p) ps n := by
  cases h with
  | reuse rest => exact .inl ⟨rfl,rest⟩
  | rebuild _ rest => exact .inr ⟨_,rfl,rest⟩

/-- Minimize full preparations, not validation work or elapsed time. -/
theorem optimal (script : List (Step W)) (sound : Sound view query w c)
    {count : ℕ} (other : Schedule c.last (run .name (fun v => prepare (view v) query) w script) count) :
    builds (serve view query w c script) ≤ count := by
  induction script generalizing w c count with
  | nil => exact Nat.zero_le _
  | cons step rest ih =>
    cases step with
    | revise f =>
      apply ih (sound.dirty f)
      have same : c.dirty.last = c.last := by cases c <;> rfl
      rw [same]
      exact other
    | use =>
      have next := @ih w (.current (prepare (view w) query)) .current
      obtain ⟨eq,free,le⟩ := get_spec sound
      let p := prepare (view w) query
      change Schedule _ (p :: run .name (fun v => prepare (view v) query) w rest) _ at other
      have split : builds (serve view query w c (.use :: rest)) =
          builds (serve view query w (.current p) rest) + (get view query w c).2.preparations := by
        simp [serve, builds, eq, p, Nat.add_comm]
      rw [split]
      rcases other.first with ⟨same,tail⟩ | ⟨n,rfl,tail⟩
      · rw [free.mpr same, Nat.add_zero]
        exact next tail
      · exact Nat.add_le_add (next tail) (by split at le <;> omega)

end Incremental

namespace Controls

/-- Preparation reads one switch. The operand remains an input. -/
def program : Program (Bool ⊕ ℕ) Bool Bool :=
  .read (.inl true) fun b => .read (.inr 0) fun v => .pure (b && v)

def switch (w : Bool) (_ : Bool) := w
def plan (w : Bool) := prepare (switch w) program

/-- The gate changes and changes back between uses. Validity here is
by reply, not by holder identity or a right to reuse a live handle. -/
theorem restored :
    let script : List (Step Bool) := [.use, .revise not, .revise not, .use]
    run .value plan true script = run .name plan true script ∧
    run .need plan true script = run .name plan true script := ⟨rfl,rfl⟩

theorem flip_observable :
    let script : List (Step Bool) := [.use, .revise not, .use]
    run .need plan true script ≠ run .name plan true script ∧
    run .value plan true [.revise not, .use] ≠ run .need plan true [.revise not, .use] := by
  intro script
  constructor <;> intro same <;>
    have h := congrArg (List.map Plan.prefixReads) same <;>
    simp [script, run, runFrom, plan, program, switch, prepare] at h

open Incremental

/-- Each iteration edits the switch and then uses the plan. -/
def workload (edits : List (Step Bool)) (n : ℕ) : List (Step Bool) :=
  .use :: (List.replicate n (edits ++ [.use])).flatten

theorem charges :
    let twice := workload [.revise not, .revise not] 7
    let once := workload [.revise not] 7
    let serveAll := serve switch program true .empty
    (readsInvalidating false twice, builds (serveAll twice), tests (serveAll twice)) = (8,1,7) ∧
    (readsInvalidating false once, builds (serveAll once), tests (serveAll once)) = (8,8,7) := by
  decide +kernel

/-- Constant price per preparation and comparison. This states when
validation pays for these scripts, not a latency or allocation bound. -/
theorem break_even (buildPrice testPrice : ℕ) :
    let twice := workload [.revise not, .revise not] 7
    let once := workload [.revise not] 7
    let cost := fun script =>
      let kept := serve switch program true .empty script
      builds kept * buildPrice + tests kept * testPrice
    let discard := fun script => readsInvalidating false script * buildPrice
    (cost twice < discard twice ↔ testPrice < buildPrice) ∧
    (4 * cost twice ≤ discard twice ↔ 7 * testPrice ≤ buildPrice) ∧
    cost once = discard once + 7 * testPrice := by
  change (1 * buildPrice + 7 * testPrice < 8 * buildPrice ↔ _) ∧
    (4 * (1 * buildPrice + 7 * testPrice) ≤ 8 * buildPrice ↔ _) ∧
    8 * buildPrice + 7 * testPrice = 8 * buildPrice + 7 * testPrice
  omega

/-- A fixed language and a live input. The answer of the plan is used
by an effectful client. Reusing the plan does not memoize its result. -/
def call (w : Bool) (p : Plan Bool ℕ Bool Bool) : List (Bool × List Bool) :=
  let now := Sum.elim (switch true) (fun _ : ℕ => w)
  let client (b : Bool) : Service (Bool ⊕ ℕ) Bool Bool Bool Bool := .intent b (.pure b)
  (finish (R := fun _ => Bool) now (p.front false [] client)).map
    fun r => (r.world.answer,r.world.intents)

theorem plan_not_invocation :
    let script : List (Step Bool) := [.use, .revise not, .use]
    let saved := plan true
    let invoke := fun w => call w saved
    run .need (fun _ => saved) false script = run .name (fun _ => saved) false script ∧
    traces .need invoke false script = [([false,false],[false])] ∧
    traces .name invoke false script = [([false,true],[false,true])] :=
  ⟨rfl,rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.PlanScheduling
