module

public import Mettapedia.Machines.IntegerGuardPartition

/-!
# Selecting one occurrence after partial observations

An immutable read view provides an ordered sequence of occurrences.
A successful probe retains the occurrence together with the bindings
needed by the continuation. An unresolved argument may still decide the
probe. Unsupported or effectful tests must decline the entire selection.

The selector stores at most one hit and the least outstanding argument.
The reference semantics retains all hits. A continuation can also see
that a later occurrence remains to be tried, even if it will fail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.EquationChoice

variable {A B : Type}

inductive Probe (A : Type) where
  | miss
  | hit (payload : A)
  | need (argument : Nat)
  | unknown

inductive State (A : Type) where
  | scan (saved : Option A) (demand : Option Nat)
  | many
  | blocked

def request (i : Nat) : Option Nat → Option Nat
  | none => some i
  | some j => some (min i j)

/-- Reading two equal payloads also rules out a single occurrence. -/
def step : State A → Probe A → State A
  | .blocked, _ => .blocked
  | .many, _ => .many
  | .scan _ _, .unknown => .blocked
  | .scan a d, .miss => .scan a d
  | .scan a d, .need i => .scan a (request i d)
  | .scan none d, .hit x => .scan (some x) d
  | .scan (some _) _, .hit _ => .many

def start : State A := .scan none none

/-- All hits in order, or no completed observation at this input. -/
def hits : List (Probe A) → Option (List A)
  | [] => some []
  | .miss :: ps => hits ps
  | .hit x :: ps => (hits ps).map (x :: ·)
  | .need _ :: _ | .unknown :: _ => none

theorem stops (ps : List (Probe A)) :
    ps.foldl step .many = .many ∧ ps.foldl step .blocked = .blocked := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih => simpa only [List.foldl_cons, step] using ih

theorem empty_iff (ps : List (Probe A)) (s : State A) :
    ps.foldl step s = .scan none none ↔ s = start ∧ hits ps = some [] := by
  induction ps generalizing s with
  | nil => simp [start, hits]
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases s with
    | scan a d =>
      cases p <;> cases a <;> cases d <;> simp [hits, step, start, request]
    | many | blocked => simp [step, start]

theorem single_iff (ps : List (Probe A)) (s : State A) (a : A) :
    ps.foldl step s = .scan (some a) none ↔
      (s = start ∧ hits ps = some [a]) ∨
      (s = .scan (some a) none ∧ hits ps = some []) := by
  induction ps generalizing s with
  | nil => simp [start, hits]
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases s with
    | scan b d =>
      cases p <;> cases b <;> cases d <;>
        simp [hits, step, start, request, Option.map_eq_some_iff, and_comm]
    | many | blocked => simp [step, start]

theorem unique_iff (ps : List (Probe A)) (a : A) :
    ps.foldl step start = .scan (some a) none ↔ hits ps = some [a] := by
  simp [single_iff, start]

def pending (bound : Nat) : Option Nat → Prop
  | none => False
  | some i => i ≤ bound

/-- Characterise the least argument by every possible upper bound.
The order in which an index visits candidates cannot change the demand. -/
theorem least_request (ps : List (Probe A)) (a b : Option A) (d e : Option Nat)
    (bound : Nat) (done : ps.foldl step (.scan a d) = .scan b e) :
    pending bound e ↔ pending bound d ∨ ∃ i ≤ bound, Probe.need i ∈ ps := by
  induction ps generalizing a d with
  | nil =>
    simp only [List.foldl_nil, State.scan.injEq] at done
    simp [done.2]
  | cons p ps ih =>
    rw [List.foldl_cons] at done
    cases p with
    | miss =>
      rw [ih _ _ done]
      simp
    | hit x =>
      cases a with
      | none =>
        rw [ih _ _ done]
        simp
      | some y =>
        rw [step, (stops ps).1] at done
        contradiction
    | unknown =>
      rw [step, (stops ps).2] at done
      contradiction
    | need j =>
      rw [ih _ _ done]
      cases d <;> simp [pending, request] <;> grind

/-- The suffix is still a retry at the instant an answer leaves a row. -/
def observe (k : A → Bool → List B) : List (Probe A) → Option (List B)
  | [] => some []
  | .miss :: ps => observe k ps
  | .hit a :: ps => (observe k ps).map (k a (!ps.isEmpty) ++ ·)
  | .need _ :: _ | .unknown :: _ => none

theorem ordered (k : A → List B) (ps : List (Probe A)) :
    observe (fun a _ => k a) ps = (hits ps).map (·.flatMap k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | hit a =>
      simp only [observe, hits, ih]
      cases hits ps <;> simp
    | miss => exact ih
    | need | unknown => rfl

theorem deliver (k : A → List B) (ps : List (Probe A)) (a : A)
    (only : ps.foldl step start = .scan (some a) none) :
    observe (fun x _ => k x) ps = some (k a) := by
  rw [ordered, (unique_iff ps a).mp only]
  simp

/-- Visible retries require a stronger condition than single success. -/
theorem visible (before after : List (Probe A)) (a : A) (k : A → Bool → List B)
    (left : hits before = some []) (right : hits after = some []) :
    observe k (before ++ .hit a :: after) = some (k a (!after.isEmpty)) := by
  have empty (xs : List (Probe A)) (h : hits xs = some []) :
      observe k xs = some [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [hits, Option.map_eq_some_iff] at h
      exact ih h
  induction before with
  | nil => simp [observe, empty after right]
  | cons x xs ih =>
    cases x <;> simp [hits, Option.map_eq_some_iff] at left
    exact ih left

theorem unobserved (a : A) (k : A → Bool → List B) (ps : List (Probe A))
    (alone : ps.foldl step start = .scan (some a) none)
    (hidden : ∀ x, k x true = k x false) :
    observe k ps = some (k a false) := by
  have agree : k = fun x _ => k x false := by
    funext x b
    cases b
    · rfl
    · exact hidden x
  exact (congrArg (fun f => observe f ps) agree).trans (deliver (fun x => k x false) ps a alone)

theorem duplicate (x : A) :
    [Probe.hit x, .miss, .hit x].foldl step start = .many := by
  simp [step, start]

theorem waiting (x : A) :
    [Probe.need 9, .hit x, .need 2].foldl step start = .scan (some x) (some 2) := by
  simp [step, start, request]

theorem pending_retry (x : A) :
    [Probe.hit x, .miss].foldl step start = .scan (some x) none ∧
    observe (fun (_ : A) b => [b]) [.hit x, .miss] ≠ some [false] := by
  simp [step, start, observe]

/-- Source tests allow either polarity. The target needs equality,
disequality and only the two increasing orders. No subtraction need
fit the integer representation in order to compare two inputs. -/
inductive Test where
  | eq | lt | le | gt | ge

inductive Comparison where
  | eq | ne | lt | le

def Test.holds (x y : Int) : Test → Bool
  | .eq => decide (x = y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)

def lower : Test → Bool → Comparison × Bool
  | .eq, true => (.eq, false)
  | .eq, false => (.ne, false)
  | .lt, true => (.lt, false)
  | .gt, false => (.le, false)
  | .lt, false => (.le, true)
  | .le, true => (.le, false)
  | .le, false => (.lt, true)
  | .gt, true => (.lt, true)
  | .ge, true => (.le, true)
  | .ge, false => (.lt, false)

def compareAt (x y : Int) (code : Comparison × Bool) : Bool :=
  let (a,b) := if code.2 then (y,x) else (x,y)
  match code.1 with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)

theorem lower_exact (test : Test) (want : Bool) (x y : Int) :
    compareAt x y (lower test want) = (test.holds x y == want) := by
  cases test <;> cases want <;>
    simp [lower, compareAt, Test.holds, gt_iff_lt, ge_iff_le,
      IntegerGuardPartition.not_less_complements_less]

def equation (test : Test) (want : Bool) (x y : Int) (a : A) : Probe A :=
  if compareAt x y (lower test want) then .hit a else .miss

theorem complementary (test : Test) (x y : Int) (a b : A) :
    [equation test true x y a, equation test false x y b].foldl step start =
      .scan (some (if test.holds x y then a else b)) none := by
  cases h : test.holds x y <;> simp [equation, lower_exact, h, start, step]

theorem overlap (a : A) :
    [equation .le true 0 0 a, equation .ge true 0 0 a].foldl step start = .many := by
  simp [equation, lower_exact, Test.holds, step, start]

end Mettapedia.Machines.Cursor.EquationChoice
