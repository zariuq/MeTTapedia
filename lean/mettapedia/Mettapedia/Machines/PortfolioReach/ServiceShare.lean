module

public import Mettapedia.Machines.PortfolioReach.Race

/-!
# Protecting a resumable search against changing advice

Count successful steps, not elapsed time. The ordinary worker can change
its selection policy every turn. The other worker receives its next step
whenever another ordinary selection would exceed the allowed lead.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PortfolioReach.ServiceShare

structure Counts where
  ordinary : ℕ
  reserved : ℕ
deriving DecidableEq

def zero : Counts := ⟨0,0⟩

def tick (burst : ℕ) (s : Counts) (wantsOrdinary : Bool) : Counts :=
  if wantsOrdinary && s.ordinary < burst * (s.reserved+1)
    then ⟨s.ordinary+1,s.reserved⟩
    else ⟨s.ordinary,s.reserved+1⟩

def run (burst : ℕ) (s : Counts) (advice : List Bool) : Counts :=
  advice.foldl (tick burst) s

theorem resume (burst : ℕ) (s : Counts) (first next : List Bool) :
    run burst s (first ++ next) = run burst (run burst s first) next :=
  List.foldl_append

theorem spent (burst : ℕ) (s : Counts) (advice : List Bool) :
    (run burst s advice).ordinary + (run burst s advice).reserved =
      s.ordinary + s.reserved + advice.length := by
  induction advice generalizing s with
  | nil => simp [run]
  | cons a rest ih =>
    rw [show run burst s (a :: rest) = run burst (tick burst s a) rest from rfl, ih]
    simp only [tick,List.length_cons]
    split <;> simp only <;> omega

theorem lead (burst : ℕ) (s : Counts) (advice : List Bool) :
    (run burst s advice).ordinary ≤
      max s.ordinary (burst * ((run burst s advice).reserved+1)) ∧
    s.reserved ≤ (run burst s advice).reserved := by
  induction advice generalizing s with
  | nil => simp [run]
  | cons a rest ih =>
    rw [show run burst s (a :: rest) = run burst (tick burst s a) rest from rfl]
    have prior := ih (tick burst s a)
    have more := Nat.mul_le_mul_left burst (Nat.add_le_add_right prior.2 1)
    by_cases h : (a && decide (s.ordinary < burst * (s.reserved+1))) = true
    · simp only [tick,h,↓reduceIte] at prior more ⊢
      have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      omega
    simp [tick,h] at prior ⊢
    omega



theorem demanding (burst len : ℕ) (s : Counts) (h : burst * s.reserved ≤ s.ordinary) :
    let last := run burst s (List.replicate len true)
    burst * last.reserved ≤ last.ordinary := by
  induction len generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ]
    apply ih
    simp only [tick,Bool.true_and,decide_eq_true_eq]
    split <;> simp only <;> omega



/-- No earlier effort is charged twice, including after a change of
quota. If p is already large, only the remaining reserved steps are due. -/
def budget (burst : ℕ) (s : Counts) (need : ℕ) : ℕ :=
  if need ≤ s.reserved then 0 else
    (need - s.reserved) + (burst*need - s.ordinary)

theorem enough (burst : ℕ) (s : Counts) (advice : List Bool) (need : ℕ)
    (available : budget burst s need ≤ advice.length) :
    need ≤ (run burst s advice).reserved := by
  by_contra! h
  have far := Nat.mul_le_mul_left burst (show (run burst s advice).reserved+1 ≤ need from h)
  have spent' := spent burst s advice
  have lead' := lead burst s advice
  unfold budget at available
  split at available <;> omega

theorem alwaysOrdinary (burst len : ℕ) (s : Counts) :
    let endState := run burst s (List.replicate len true)
    s.ordinary ≤ endState.ordinary ∧ (s.reserved < endState.reserved →
      burst * endState.reserved ≤ endState.ordinary) := by
  induction len generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ]
    have prior := ih (tick burst s true)
    rw [show run burst s (true :: List.replicate n true) =
      run burst (tick burst s true) (List.replicate n true) from rfl]
    by_cases h : s.ordinary < burst * (s.reserved+1)
    · simp [tick,h] at prior ⊢
      omega
    have d := demanding burst n ⟨s.ordinary,s.reserved+1⟩ (Nat.le_of_not_gt h)
    simp [tick,h] at prior ⊢
    exact ⟨prior.1,fun _ => d⟩

theorem budget_exact (burst : ℕ) (s : Counts) (need n : ℕ) :
    (∀ advice : List Bool, advice.length = n → need ≤ (run burst s advice).reserved) ↔
      budget burst s need ≤ n := by
  constructor
  · intro h
    specialize h (List.replicate n true) List.length_replicate
    have low := Nat.mul_le_mul_left burst h
    have full := alwaysOrdinary burst n s
    have eq := spent burst s (List.replicate n true)
    rw [List.length_replicate] at eq
    unfold budget
    split <;> omega
  intro h a ha
  exact enough burst s a need (ha ▸ h)

theorem fresh_budget (burst need : ℕ) :
    budget burst zero need = (burst+1)*need := by
  cases need <;> simp [budget,zero,Nat.add_mul,Nat.add_comm]

/-- Serving the reserved worker stops at its first result, even if it is
not absorbing. A change of earlier advice cannot make it skip that result. -/
theorem first_ready {T : Type*} (worker : Resumable T) (start : T)
    (burst : ℕ) (s : Counts) (advice : List Bool) (need : ℕ)
    (ready : worker.ready (worker.step^[need] start) = true)
    (available : budget burst s need ≤ advice.length) :
    let actual := worker.used (run burst s advice).reserved start
    actual ≤ need ∧ worker.ready (worker.step^[actual] start) = true := by
  let k := (run burst s advice).reserved
  have n : need ≤ k := enough burst s advice need available
  have atMost : worker.used k start ≤ need := by
    by_contra! less
    have wait := worker.used_waiting k start need less
    simp [ready] at wait
  refine ⟨atMost,?_⟩
  rcases Nat.lt_or_eq_of_le atMost with early | eq
  · exact worker.used_ready k start (lt_of_lt_of_le early n)
  change worker.ready (worker.step^[worker.used k start] start) = true
  rwa [eq]

theorem switch : budget 2 ⟨3,7⟩ 18 = 44 := by decide
theorem one_short :
    (run 2 ⟨3,7⟩ (List.replicate 43 true)).reserved < 18 := by
  have high := alwaysOrdinary 2 43 ⟨3,7⟩
  have exact' := spent 2 ⟨3,7⟩ (List.replicate 43 true)
  rw [List.length_replicate] at exact'
  simp only at high exact'
  omega

namespace Scan

variable {α : Type*} (passes : α → Bool)

/-- A finite scan as a resumable worker. At rest an empty first
coordinate means exhaustion. During the scan it means only "not yet". -/
abbrev Cursor (α : Type*) := Option α × List α

def step : Cursor α → Cursor α
  | (none,x::xs) => (if passes x then some x else none,xs)
  | s => s

def ready (s : Cursor α) : Bool := s.1.isSome || s.2.isEmpty

def worker : Resumable (Cursor α) := ⟨step passes, ready⟩

def answer (s : Cursor α) : Option α := s.1.or (s.2.find? passes)

theorem invariant (n : ℕ) (s : Cursor α) :
    answer passes ((step passes)^[n] s) = answer passes s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases s with ⟨_|x,_|⟨y,ys⟩⟩
    · rfl
    · cases h : passes y <;> simp [answer,step,h]
    · rfl
    · rfl

theorem done (n : ℕ) (s : Cursor α) (h : s.2.length ≤ n) :
    ready ((step passes)^[n] s) = true := by
  induction n generalizing s with
  | zero =>
    simp [ready, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases s with ⟨_|x,_|⟨y,ys⟩⟩
    · exact ih _ (Nat.zero_le _)
    · exact ih _ (Nat.le_of_succ_le_succ h)
    · exact ih _ (Nat.zero_le _)
    · simp [step, Function.iterate_fixed (show step passes (some x,y::ys) = _ from rfl),ready]

def after (xs : List α) (burst : ℕ) (s : Counts) (advice : List Bool) : Cursor α :=
  let start : Cursor α := (none,xs)
  (step passes)^[(worker passes).used (run burst s advice).reserved start] start

theorem service (xs : List α) (burst : ℕ) (s : Counts) (advice : List Bool)
    (available : budget burst s xs.length ≤ advice.length) :
    let last := after passes xs burst s advice
    ready last = true ∧ last.1 = xs.find? passes := by
  let start : Cursor α := (none,xs)
  have started : (worker passes).ready ((worker passes).step^[xs.length] start) = true :=
    done passes xs.length start le_rfl
  have success : ready (after passes xs burst s advice) = true :=
    (first_ready (worker passes) start burst s advice xs.length started available).2
  have eq : answer passes (after passes xs burst s advice) = xs.find? passes :=
    invariant passes _ start
  refine ⟨success,?_⟩
  generalize after passes xs burst s advice = state at success eq ⊢
  rcases state with ⟨_|x,_|⟨y,ys⟩⟩
  · exact eq
  · contradiction
  · exact eq
  · exact eq

end Scan

end Mettapedia.Machines.PortfolioReach.ServiceShare
