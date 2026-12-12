module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDeltaRounds

/-! # Terminal outcomes and work on a propagating set store

At each paid inspection the machine tests for a halt or a fixed point.
A growing sweep advances the store. A work cutoff exposes no outcomes,
even if the last allowed growth step installed a publication. State
counts here are for the outcomes observer.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open SetExecution (rounds consequence)

structure Scan where
  old : Option (List Atom)
  rows : List Atom

def begin_ (initial : List Atom) : Scan := ⟨none,initial.eraseDups⟩

def advance (code : List Atom) (s : Scan) : Scan :=
  ⟨some s.rows, match s.old with | none => sweep code s.rows | some old => deltaSweep code old s.rows⟩

def stage (code : List Atom) (s : Scan) (n : Nat) := (advance code)^[n] s

theorem stage_last (code : List Atom) (s : Scan) (n) : stage code s (n+1) = advance code (stage code s n) :=
  Function.iterate_succ_apply' _ _ _

private def Current (code : List Atom) (s : Scan) := ∀ old, s.old = some old → ∀ a ∈ sweep code old, a ∈ s.rows

private theorem next_exact {code s} (ok : Current code s) (a : Atom) :
    a ∈ (advance code s).rows ↔ a ∈ sweep code s.rows := by
  cases h : s.old with
  | none => simp [advance,h]
  | some old => simpa [advance,h] using delta_agrees (ok old h) a

private theorem always_current (code initial : List Atom) (n) : Current code (stage code (begin_ initial) n) := by
  induction n with
  | zero => intro old eq; cases eq
  | succ n ih =>
    rw [stage_last]
    intro old eq a made
    obtain rfl := Option.some.inj eq
    exact (next_exact ih a).mpr made

theorem stage_exact {code initial} (good : checked code = true) (ground : ∀ a ∈ initial, isGroundAtom a = true) (n) :
    snapshot (stage code (begin_ initial) n).rows = rounds (consequence (code := code)) initial.toFinset n := by
  have inv (i) : ∀ a ∈ (stage code (begin_ initial) i).rows, isGroundAtom a = true := by
    induction i with
    | zero => simpa [stage,begin_] using ground
    | succ i ih =>
      rw [stage_last]
      exact fun a h => sweep_ground good ih a ((next_exact (always_current code initial i) a).mp h)
  induction n with
  | zero => ext; simp [snapshot,stage,begin_,rounds]
  | succ n ih =>
    rw [rounds,←ih,stage_last]
    ext a; exact (next_exact (always_current code initial n) a).trans (sweep_iff good (inv n) a)

def stopped (halts : List Atom) (s next : Scan) :=
  halts.any s.rows.contains || next.rows.all s.rows.contains

def stoppedAt (code halts : List Atom) (s : Scan) (n : Nat) := stopped halts (stage code s n) (stage code s (n+1))

structure Meter where
  states : Nat
  work : Nat
  outcome : Option (List Atom)
  deriving Repr

def Meter.charge (r : Meter) : Meter := ⟨r.states+1,r.work+1,r.outcome⟩

/-! The same paid inspection is used for any deterministic positive-store round. -/
namespace Observer

def terminalAt (step : Scan → Scan) (halts : List Atom) (s : Scan) (n : Nat) :=
  stopped halts (step^[n] s) (step^[n+1] s)

def run (step : Scan → Scan) (halts : List Atom) : Nat → Scan → Meter
  | 0,_ => ⟨1,0,none⟩
  | fuel+1,s =>
    let next := step s
    if stopped halts s next then ⟨1,1,some s.rows⟩ else (run step halts fuel next).charge

/-- If the available inspections precede the first terminal snapshot,
all work is spent and the outcomes list stays empty. -/
theorem exhausted {step halts fuel s}
    (open_ : ∀ j < fuel, terminalAt step halts s j = false) :
    run step halts fuel s = ⟨fuel+1,fuel,none⟩ := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    have here := open_ 0 (Nat.zero_lt_succ _)
    change stopped halts s (step s) = false at here
    simp only [run,here,Bool.false_eq_true,ite_false]
    rw [ih (fun j within => open_ (j+1) (by omega))]
    rfl

/-- The extra unit pays for inspection of the terminal snapshot itself.
The returned store is exactly that snapshot and larger allowances have
the identical result and cost. -/
theorem finishes {step halts n s} (first : ∀ j < n, terminalAt step halts s j = false)
    (last : terminalAt step halts s n = true) (extra : Nat) :
    run step halts (n+1+extra) s = ⟨n+1,n+1,some ((step^[n] s)).rows⟩ := by
  induction n generalizing s with
  | zero =>
    change stopped halts s (step s) = true at last
    rw [show 0+1+extra = extra+1 by omega,run]
    simp [last]
  | succ n ih =>
    have here := first 0 (Nat.zero_lt_succ _)
    change stopped halts s (step s) = false at here
    rw [show n+1+1+extra = (n+1+extra)+1 by omega,run]
    simp only [here,Bool.false_eq_true,ite_false]
    rw [ih (fun j less => first (j+1) (by omega)) last]
    rfl

/-- Executable acceptance of a terminal outcome at an exact work horizon. -/
theorem outcome_iff {step halts fuel s rows} :
    (run step halts fuel s).outcome = some rows ↔ ∃ n < fuel, terminalAt step halts s n = true ∧
      (∀ j < n, terminalAt step halts s j = false) ∧ rows = ((step^[n] s)).rows := by
  constructor
  · intro yes
    by_cases hit : ∃ n, terminalAt step halts s n = true
    · let n := Nat.find hit
      have last := Nat.find_spec hit
      have first (j) (early : j < n) : terminalAt step halts s j = false := by
        cases h : terminalAt step halts s j with
        | false => rfl
        | true => exact False.elim (Nat.find_min hit early h)
      by_cases enough : n < fuel
      · have amount : n+1+(fuel-(n+1)) = fuel := by omega
        have result := finishes first last (fuel-(n+1))
        rw [amount] at result
        exact ⟨n,enough,last,first,Option.some.inj (yes.symm.trans (congrArg Meter.outcome result))⟩
      · rw [exhausted (fun j h => first j (by omega))] at yes; contradiction
    · have open_ (j) : terminalAt step halts s j = false := by
        cases h : terminalAt step halts s j with
        | false => rfl
        | true => exact False.elim (hit ⟨j,h⟩)
      rw [exhausted (fun j _ => open_ j)] at yes; contradiction
  · rintro ⟨n,enough,last,first,rfl⟩
    have result := finishes first last (fuel-(n+1))
    rw [show n+1+(fuel-(n+1)) = fuel by omega] at result
    exact congrArg Meter.outcome result

/-- The run observer lists each snapshot whose inspection was paid for.
The next snapshot may be reached by the last paid step and still not listed. -/
def paidTrace (step : Scan → Scan) (halts : List Atom) : Nat → Scan → List Scan
  | 0,_ => []
  | fuel+1,s =>
    let next := step s
    s :: if stopped halts s next then [] else paidTrace step halts fuel next

theorem paidTrace_length (step : Scan → Scan) (halts : List Atom) (fuel : Nat) (s : Scan) :
    (paidTrace step halts fuel s).length = (run step halts fuel s).work := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    by_cases stop : stopped halts s (step s) = true
    · simp [paidTrace,run,stop]
    · simp [paidTrace,run,stop,Meter.charge,ih]

theorem paidTrace_at (step : Scan → Scan) (halts : List Atom) (fuel : Nat) (s : Scan)
    {i : Nat} (paid : i < (paidTrace step halts fuel s).length) :
    (paidTrace step halts fuel s)[i]? = some ((step^[i]) s) := by
  induction fuel generalizing s i with
  | zero => simp [paidTrace] at paid
  | succ fuel ih =>
    cases i with
    | zero => simp [paidTrace]
    | succ i =>
      by_cases stop : stopped halts s (step s) = true
      · simp [paidTrace,stop] at paid
      · have tail : i < (paidTrace step halts fuel (step s)).length := by
          simpa [paidTrace,stop] using paid
        simpa [paidTrace,stop,Function.iterate_succ_apply] using ih (step s) tail

/-- The outcomes observer counts the unpaid successor at a cut. It does
not count any additional state when the last inspection was terminal. -/
theorem reached_eq_paid (step : Scan → Scan) (halts : List Atom) (fuel : Nat) (s : Scan) :
    (run step halts fuel s).states =
      (paidTrace step halts fuel s).length + if (run step halts fuel s).outcome.isSome then 0 else 1 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    by_cases stop : stopped halts s (step s) = true
    · simp [paidTrace,run,stop]
    · simp only [paidTrace,run,stop,Bool.false_eq_true,ite_false,List.length_cons,Meter.charge]
      rw [ih (step s)]
      omega

private def oneGrowth (s : Scan) : Scan :=
  if s.rows.contains (.symbol "new") then s else ⟨some s.rows,s.rows ++ [.symbol "new"]⟩

example : (run oneGrowth [] 1 (begin_ [])).states = 2 ∧
    (run oneGrowth [] 1 (begin_ [])).outcome = none ∧
    (paidTrace oneGrowth [] 1 (begin_ [])).map Scan.rows = [[]] := by decide_cbv

example : (run oneGrowth [] 2 (begin_ [])).states = 2 ∧
    (run oneGrowth [] 2 (begin_ [])).outcome = some [.symbol "new"] ∧
    (paidTrace oneGrowth [] 2 (begin_ [])).map Scan.rows = [[],[.symbol "new"]] := by decide_cbv

#print axioms paidTrace_length
#print axioms paidTrace_at
#print axioms reached_eq_paid

end Observer

def run (code halts : List Atom) (fuel : Nat) (s : Scan) := Observer.run (advance code) halts fuel s

theorem exhausted {code halts fuel s} (open_ : ∀ j < fuel, stoppedAt code halts s j = false) :
    run code halts fuel s = ⟨fuel+1,fuel,none⟩ :=
  Observer.exhausted open_

theorem finishes {code halts n s} (first : ∀ j < n, stoppedAt code halts s j = false)
    (last : stoppedAt code halts s n = true) (extra : Nat) :
    run code halts (n+1+extra) s = ⟨n+1,n+1,some (stage code s n).rows⟩ :=
  Observer.finishes first last extra

theorem outcome_iff {code halts fuel s rows} :
    (run code halts fuel s).outcome = some rows ↔ ∃ n < fuel, stoppedAt code halts s n = true ∧
      (∀ j < n, stoppedAt code halts s j = false) ∧ rows = (stage code s n).rows :=
  Observer.outcome_iff

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
