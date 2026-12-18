module

public import Mettapedia.Computability.FiniteIterationCompletion

/-!
# Synthesizing the smallest finite separating experiment

At each size try a saturating counter and a clock. For coherent
responses, a negative search at that bound excludes every other
deterministic experiment with at most as many states. It is not a
negative answer about larger finite experiments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FiniteIteration

inductive Question
  | cap (maximum : ℕ)
  | mod (period : ℕ) (positive : 0 < period)
  deriving Repr, DecidableEq

namespace Question

def machine : Question → Probe
  | .cap k => counter k
  | .mod d h => clock d h

def cost : Question → ℕ
  | .cap k => k + 1
  | .mod d _ => d

@[simp] theorem size_machine (q : Question) : size q.machine = q.cost := by
  cases q <;> simp [machine,cost]

def ask (x : Response) : Question → ℕ
  | .cap k => prefixAt x k
  | .mod d h => (phase x d h).val

theorem ask_iff (x y : Response) (q : Question) :
    ask x q = ask y q ↔ x q.machine = y q.machine := by
  cases q <;> exact Fin.ext_iff.symm

def finite (n : ℕ) : Question → ℕ
  | .cap k => min n k
  | .mod d _ => n % d

def zeroLimit : Question → ℕ
  | .cap k => k
  | .mod _ _ => 0

theorem ask_length (n : ℕ) : ask (numeral n) = finite n := by
  funext q
  cases q with
  | cap k => exact counter_value k n
  | mod d pos => exact clock_value d pos n

theorem ask_limit : ask zeroPhase.response = zeroLimit := by
  funext q
  cases q with
  | cap k => exact zeroPhase.capped k
  | mod d pos => exact congrArg Fin.val (zeroPhase.reads_phase pos)

end Question

open Question

def find (a b : Question → ℕ) : ℕ → Option Question
  | 0 => none
  | n+1 =>
    match find a b n with
    | some q => some q
    | none =>
      let tick := Question.mod (n+1) (Nat.succ_pos n)
      if a (.cap n) ≠ b (.cap n) then some (.cap n)
      else if a tick ≠ b tick then some tick else none

def Best (a b : Question → ℕ) (d : ℕ) (q : Question) : Prop :=
  q.cost ≤ d ∧ a q ≠ b q ∧ ∀ t : Question, t.cost < q.cost → a t = b t

theorem at_level {n : ℕ} (a b : Question → ℕ)
    (past : ∀ q : Question, q.cost ≤ n → a q = b q)
    (sat : a (.cap n) = b (.cap n))
    (clock : a (.mod (n+1) (Nat.succ_pos n)) = b (.mod (n+1) (Nat.succ_pos n))) :
    ∀ q : Question, q.cost ≤ n+1 → a q = b q := by
  intro q h
  by_cases le : q.cost ≤ n
  · exact past q le
  have eq : q.cost = n+1 := by omega
  cases q with
  | cap k =>
    change k+1 = n+1 at eq
    cases Nat.succ.inj eq
    exact sat
  | mod k pos =>
    change k = n+1 at eq
    subst k
    exact clock

theorem find_spec (a b : Question → ℕ) (d : ℕ) :
    match find a b d with
    | none => ∀ q : Question, q.cost ≤ d → a q = b q
    | some q => Best a b d q := by
  induction d with
  | zero =>
    rw [find]
    intro q le
    cases q <;> simp only [cost] at le <;> omega
  | succ n ih =>
    rw [find]
    cases h : find a b n with
    | some q =>
      rw [h] at ih
      exact ⟨le_trans ih.1 (Nat.le_succ n),ih.2⟩
    | none =>
      rw [h] at ih
      dsimp only at ih ⊢
      by_cases cap : a (.cap n) ≠ b (.cap n)
      · rw [ite_eq_left cap]
        exact ⟨le_rfl,cap,fun t small => ih t (Nat.le_of_lt_succ small)⟩
      rw [ite_eq_right cap]
      by_cases cycle : a (.mod (n+1) (Nat.succ_pos n)) ≠ b (.mod (n+1) (Nat.succ_pos n))
      · rw [ite_eq_left cycle]
        exact ⟨le_rfl,cycle,fun t small => ih t (Nat.le_of_lt_succ small)⟩
      rw [ite_eq_right cycle]
      exact at_level a b ih (not_ne_iff.mp cap) (not_ne_iff.mp cycle)

variable {x y : Response}

theorem enough (hx : Uniform x) (hy : Uniform y) (d : ℕ)
    (test : ∀ q : Question, q.cost ≤ d → ask x q = ask y q) :
    ∀ p : Probe, size p ≤ d → x p = y p := by
  intro p hp
  have pos := size_pos p
  let m := (atBound x d).val
  let n := (atBound y d).val
  have same : Same d m n := by
    apply (same_iff ..).mpr
    constructor
    · have h : size (counter (d-1)) ≤ d := by rw [size_counter]; omega
      have agree := (ask_iff ..).mp (test (.cap (d-1)) (by simp only [cost];omega))
      change x (counter (d-1)) = y (counter (d-1)) at agree
      rw [hx.predict _ h,hy.predict _ h] at agree
      rw [← counter_value, ← counter_value]
      exact congrArg Fin.val agree
    · intro k hk le
      have h : size (clock k hk) ≤ d := by rwa [size_clock]
      have agree := (ask_iff ..).mp (test (.mod k hk) le)
      change x (clock k hk) = y (clock k hk) at agree
      rw [hx.predict _ h,hy.predict _ h] at agree
      rw [← clock_value k hk, ← clock_value k hk]
      exact congrArg Fin.val agree
  exact (hx.predict p hp).trans ((same p hp).trans (hy.predict p hp).symm)

theorem minimal_experiment (hx : Uniform x) (hy : Uniform y) (d : ℕ) :
    match find (ask x) (ask y) d with
    | none => ∀ p : Probe, size p ≤ d → x p = y p
    | some q => size q.machine ≤ d ∧ x q.machine ≠ y q.machine ∧
        ∀ p : Probe, size p < size q.machine → x p = y p := by
  have law := find_spec (ask x) (ask y) d
  cases h : find (ask x) (ask y) d with
  | none => rw [h] at law; exact enough hx hy d law
  | some q =>
    rw [h] at law
    simp only [size_machine]
    exact ⟨law.1,fun e => law.2.1 ((ask_iff ..).mpr e),
      fun p small => enough hx hy (q.cost-1) (fun t le => law.2.2 t (by omega)) p (by omega)⟩

theorem pending_iff (hx : Uniform x) (hy : Uniform y) (d : ℕ) :
    find (ask x) (ask y) d = none ↔ ∀ p : Probe, size p ≤ d → x p = y p := by
  have law := minimal_experiment hx hy d
  cases e : find (ask x) (ask y) d with
  | none => rw [e] at law; exact ⟨fun _ => law, fun _ => rfl⟩
  | some q => rw [e] at law; exact iff_of_false (by simp) (fun h => law.2.1 (h _ law.1))

theorem hidden_then_distinct :
    find (finite 3) (finite 15) 4 = none ∧
    find (finite 3) (finite 15) 5 = some (.cap 4) ∧
    find (finite 12) zeroLimit 4 = none ∧
    find (finite 12) zeroLimit 5 = some (.mod 5 (by decide)) := by decide +kernel

end Mettapedia.Computability.FiniteIteration
