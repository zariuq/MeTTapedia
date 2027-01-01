module

public import Mettapedia.Machines.DecisionOrder

/-!
# A fair comparison between successive admission rounds

A bounded round has an ordered and an interleaved admission search,
followed by a short group of diagnostics. Give the possible mismatch
of the witness a separate interleaved turn, before increasing the
allowance again. The initial probes and final searches may differ
between clients.

The cost unit below is work offered to the extra search. Earlier
successes can only remove later turns. There is no charge here for
admission, storage, or the work of other diagnostic questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DecisionOrder

namespace Rounds

inductive Query where
  | ordered (work : Nat)
  | interleaved (work : Nat)
  | diagnose (work : Nat)
  | witness (work : Nat)
  deriving DecidableEq, Repr

open Query

def allowances (first last : Nat) : List Nat :=
  if 0 < first ∧ first < last then
    first :: allowances (min (8 * first) last) last
  else []
termination_by last - first
decreasing_by omega

def plan (extra : Bool) : List Nat → List Query
  | [] => []
  | n :: ns =>
    ordered n :: interleaved n :: diagnose (n / 32) ::
      (if extra then witness n :: plan extra ns else plan extra ns)

def schedule (extra : Bool) (start finish : List Query) (first last : Nat) :=
  start ++ plan extra (allowances first last) ++ ordered last :: finish

theorem keeps (ns : List Nat) : (plan false ns).Sublist (plan true ns) := by
  induction ns with
  | nil => exact .slnil
  | cons n ns ih => exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ih)))

theorem keeps_all (start finish : List Query) (first last : Nat) :
    (schedule false start finish first last).Sublist (schedule true start finish first last) :=
  ((keeps _).append_left _).append_right _

theorem turn {ns : List Nat} {n : Nat} : witness n ∈ plan true ns ↔ n ∈ ns := by
  induction ns with
  | nil => simp [plan]
  | cons m ms ih => simp [plan,ih]

theorem absent (ns : List Nat) (n : Nat) : witness n ∉ plan false ns := by
  induction ns <;> simp [plan, *]

/-- Every old definite observation survives if successful attempts
agree on the chosen observable. No persistence in work is needed. -/
theorem conservative {A B : Type} (ask : Query → Option A) (read : A → B)
    (compatible : ∀ ⦃x y v w⦄, ask x = some v → ask y = some w → read v = read w)
    (start finish : List Query) (first last : Nat) :
    preserves (schedule false start finish first last) (schedule true start finish first last)
      ask read := by
  let agree (x y : Query) := ∀ ⦃v w⦄, ask x = some v → ask y = some w → read v = read w
  have ok : licensed agree (schedule false start finish first last)
      (schedule true start finish first last) :=
    ⟨(keeps_all ..).subset,fun x y _ _ => .inr (.inl (compatible (x := x) (y := y)))⟩
  exact ok.preserves fun ⦃_ _ _ _⦄ edge yes other => edge yes other

/-- An added search need never win. If it does win, a previous
schedule can be inconclusive at exactly the same top allowance. -/
theorem separates (first last : Nat) (pos : 0 < first) (lt : first < last) :
    ∃ ask : Query → Option Bool,
      (schedule false [] [] first last).findSome? ask = none ∧
      (schedule true [] [] first last).findSome? ask = some false := by
  let ask (q : Query) := if q = witness first then some false else none
  refine ⟨ask,?_,?_⟩
  · rw [List.findSome?_eq_none_iff]
    intro q used
    have ne : q ≠ witness first := by
      rintro rfl
      simp [schedule,absent] at used
    simp [ask,ne]
  · have success : ((schedule true [] [] first last).findSome? ask).isSome := by
      apply List.findSome?_isSome_iff.mpr
      refine ⟨witness first,?_,by simp [ask]⟩
      have inside : first ∈ allowances first last := by
        rw [allowances,ite_eq_left ⟨pos,lt⟩]
        exact List.mem_cons_self
      simp [schedule,turn,inside]
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨q,_,yes⟩ := List.exists_of_findSome?_eq_some h
    simp [ask] at yes
    exact h.trans (congrArg some yes.2)

theorem bounded (first last : Nat) :
    ∀ n ∈ allowances first last, first ≤ n ∧ n < last := by
  rw [allowances]
  split
  · next valid =>
    rw [List.forall_mem_cons]
    refine ⟨⟨Nat.le_refl _,valid.2⟩,?_⟩
    intro n used
    have ⟨lo,hi⟩ := bounded (min (8 * first) last) last n used
    exact ⟨by omega,hi⟩
  · simp
termination_by last - first
decreasing_by omega

/-- The extra turns together cost at most eight sevenths of the last
offered allowance. The formula includes the exact saving at the start. -/
theorem amount (first last : Nat) (pos : 0 < first) (lt : first < last) :
    ∃ top ∈ allowances first last,
      (∀ n ∈ allowances first last, n ≤ top) ∧
      7 * (allowances first last).sum + first = 8 * top := by
  rw [allowances,ite_eq_left ⟨pos,lt⟩]
  by_cases next : 8 * first < last
  · rw [Nat.min_eq_left (Nat.le_of_lt next)]
    obtain ⟨top,inside,bound,exactSum⟩ := amount (8 * first) last (by omega) next
    have ⟨lower,_⟩ := bounded (8 * first) last top inside
    exact ⟨top,List.mem_cons_of_mem _ inside,List.forall_mem_cons.mpr ⟨by omega,bound⟩,
      by rw [List.sum_cons]; omega⟩
  · rw [Nat.min_eq_right (by omega),allowances,ite_eq_right (by omega)]
    exact ⟨first,List.mem_cons_self,by simp,by simp; omega⟩
termination_by last - first
decreasing_by omega

end Rounds
end Mettapedia.Machines.DecisionOrder
