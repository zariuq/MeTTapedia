module

public import Mettapedia.GSLT.Control.GivenAnswers
public import Mettapedia.GSLT.Control.UniformDecision
public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ProgressDeadlines

/-!
# Which choices in a question or a conversion can be omitted?

A search can expose existence, the list of answers, or the list together
with the reason it stopped. These observations have different thresholds
for replacing exhaustive publication by a quota. They also determine
which incoming ports have to be retained.

A lazy comparison consults its order only at two different waiting
heads. A bounded modal query on one machine detects exactly when changing
the order changes its trace, including the continuation stack.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control

namespace AuthoredEvaluation.AnswerDemand

open FairOccurrenceEnumeration
variable {A : Type*} (xs : List A) (s : Status)

/-- Looking only for a witness permits early return, even on a prefix. -/
theorem first_exists :
    (first.observe xs s).answers ≠ [] ↔ (all.observe xs s).answers ≠ [] := by
  cases xs <;> simp [observe]

theorem same_answers (k : ℕ) :
    ((take k).observe xs s).answers = (all.observe xs s).answers ↔ xs.length ≤ k := by
  rw [observe_take_answers]
  change xs.take k = xs ↔ _
  constructor
  · intro h
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  · exact List.take_of_length_le

/-- At the exact quota, even a complete stream has a different stopping
reason. The iterator that stops at the quota has not requested the tail. -/
theorem same_report (k : ℕ) :
    (take k).observe xs s = all.observe xs s ↔ xs.length < k := by
  by_cases enough : k ≤ xs.length
  · cases s <;> simp [observe,finish,enough,not_lt_of_ge enough]
  · simp [observe,enough,lt_of_not_ge enough]

/-- The criterion applies directly to the early-returning search machine. -/
theorem same_run {S : Type*} (next : S → List S) (report : S → Option A)
    (n : ℕ) (roots : List S) (k : ℕ) :
    run next report n roots (.take k) = run next report n roots .all ↔
      (prefixAnswers next report roots n).length < k := by
  rw [run_exact,run_exact,same_report]

end AuthoredEvaluation.AnswerDemand

namespace GivenAnswers

open AuthoredEvaluation AuthoredEvaluation.Named FairOccurrenceEnumeration

variable (g : Given) (Ty : Fin g.fields.length → Type*)
abbrev Port := {i // givenAt g i}

def retain (keep : Port g → Prop) (x : Inputs g Ty) :=
  fun i : {i // keep i} => x i.val

variable [DecidableEq (Inputs g Ty)]
variable (rows : List (Row g Ty)) (live : Inputs g Ty → Prop)
    (keep : Port g → Prop) {V : Type*} (observe : List (Outputs g Ty) → V)

theorem quota (x : Inputs g Ty) (s : Status) (k : ℕ) :
    ((AnswerDemand.take k).observe (answers g Ty rows x) s).answers =
      (AnswerDemand.all.observe (answers g Ty rows x) s).answers ↔
    (rowsAt g Ty rows x).length ≤ k := by
  simp only [AnswerDemand.same_answers,answers,List.length_map]

/-- A plan using only the retained input ports exists precisely when
no two allowed questions agreeing on those ports can be distinguished.
The observation can forget repetitions or expose all of them. -/
theorem retain_iff :
    (∃ p, UniformDecision.Realizes live (retain g Ty keep)
      (fun x v => v = observe (answers g Ty rows x)) p) ↔
    ∀ x y, live x → live y → (∀ i, keep i → x i = y i) →
      observe (answers g Ty rows x) = observe (answers g Ty rows y) := by
  rw [UniformDecision.exact_iff]
  constructor
  · intro valid x y hx hy eq
    exact valid x y hx hy (funext fun i => eq i.val i.property)
  · intro valid x y hx hy eq
    exact valid x y hx hy fun i h => congrFun eq ⟨i,h⟩

theorem essential (port : Port g) (x y : Inputs g Ty) (hx : live x) (hy : live y)
    (only : ∀ i, i ≠ port → x i = y i)
    (diff : observe (answers g Ty rows x) ≠ observe (answers g Ty rows y))
    {p} (valid : UniformDecision.Realizes live (retain g Ty keep)
      (fun z v => v = observe (answers g Ty rows z)) p) : keep port := by
  by_contra miss
  exact diff ((retain_iff g Ty rows live keep observe).mp ⟨p,valid⟩ x y hx hy
    fun i hi => only i fun eq => miss (eq ▸ hi))

end GivenAnswers

namespace Comparison

open Mettapedia.GSLT.Compilation.EvaluationComparison (First)
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

namespace Language

variable {T K : Type*} (L : Language T K)

def order (first : First) : Language T K := { L with yields := first.yields }

/-- Waiting on one side suffices for unfolding, but it does not give
the order any say. Two calls to the same head first compare frames. -/
def contest : Question T K → Prop
  | .ends (.stuck h _) (.stuck g _) =>
    h ≠ g ∧ ∃ i u j v, L.waiting h = some (i,u) ∧ L.waiting g = some (j,v) ∧ i ≠ j
  | _ => False

variable [DecidableEq T] [DecidableEq K]

omit [DecidableEq T] [DecidableEq K] in
private theorem apart_iff (h g : T) (fs gs : List (Frame T K)) :
    (L.order .earlier).apart h fs g gs ≠ (L.order .later).apart h fs g gs ↔
      ∃ i u j v, L.waiting h = some (i,u) ∧ L.waiting g = some (j,v) ∧ i ≠ j := by
  cases a : L.waiting h with
  | none => cases b : L.waiting g <;> simp [apart,order,a,b]
  | some p =>
    obtain ⟨i,u⟩ := p
    cases b : L.waiting g with
    | none => simp [apart,order,a,b]
    | some q =>
      obtain ⟨j,v⟩ := q
      rcases lt_trichotomy i j with lt | eq | gt
      · simp [apart,order,First.yields,a,b,lt,lt.ne,not_lt_of_ge lt.le]
      · subst j
        simp [apart,order,First.yields,a,b]
      · simp [apart,order,First.yields,a,b,gt,gt.ne',not_lt_of_ge gt.le]

theorem next_differs (q : Question T K) :
    (L.order .earlier).next q ≠ (L.order .later).next q ↔ L.contest q := by
  cases q with
  | terms | left | right | back => exact iff_of_false (fun ne => ne rfl) id
  | parts xs ys => cases xs <;> cases ys <;> exact iff_of_false (fun ne => ne rfl) id
  | frames xs ys => cases xs <;> cases ys <;> exact iff_of_false (fun ne => ne rfl) id
  | ends v w =>
    cases v <;> cases w
    · exact iff_of_false (fun ne => ne rfl) id
    · exact iff_of_false (fun ne => ne rfl) id
    · exact iff_of_false (fun ne => ne rfl) id
    · rename_i h fs g gs
      by_cases eq : h = g
      · simp [next,contest,eq]
      · simpa [next,contest,eq] using L.apart_iff h g fs gs

abbrev State (T K : Type*) :=
  Move (Question T K) (Waits T K) × List (Waits T K)

def consultsOrder (s : State T K) : Prop :=
  match s.1 with
  | .goto q | .call q _ => L.contest q
  | .answer _ => False

theorem step_differs (s : State T K) :
    (L.order .earlier).comparison.step s ≠ (L.order .later).comparison.step s ↔
    L.consultsOrder s := by
  rcases s with ⟨m,ks⟩
  cases m with
  | answer r =>
    cases ks with
    | nil => exact iff_of_false (fun ne => ne rfl) id
    | cons k ks =>
      cases k <;> cases r <;> exact iff_of_false (fun ne => ne rfl) id
  | goto q | call q =>
    simpa [Procedure.step,comparison,consultsOrder] using L.next_differs q

end Language

namespace Procedure

variable {Q N : Type*} (P R : Procedure Q N)
local notation "State" => Move Q N × List N

/-- Equality of every intermediate state through transition number n.
A procedure that halts early has no later states. -/
def SameVisits (n : ℕ) (s : State) :=
  ∀ k, k ≤ n → ∀ t, P.Runs k s t ↔ R.Runs k s t

private theorem runs_one (s t : State) : P.Runs 1 s t ↔ P.step s = some t := by
  constructor
  · intro h
    cases h with | head step rest => cases rest; exact step
  · exact fun h => .head h (.refl _)

private theorem from_step {s t : State} (h : P.step s = some t) (k : ℕ) (u : State) :
    P.Runs (k+1) s u ↔ P.Runs k t u := by
  constructor
  · intro run
    cases run with
    | head step rest =>
      cases Option.some.inj (h.symm.trans step)
      exact rest
  · exact .head h

theorem same_zero (s : State) : P.SameVisits R 0 s := by
  intro k le t
  obtain rfl := Nat.eq_zero_of_le_zero le
  constructor <;> intro run <;> cases run <;> exact .refl _

theorem same_succ (n : ℕ) (s : State) :
    P.SameVisits R (n+1) s ↔
      P.step s = R.step s ∧ ∀ t, P.step s = some t → P.SameVisits R n t := by
  constructor
  · intro h
    have same : P.step s = R.step s := by
      have one t := (P.runs_one s t).symm.trans ((h 1 (by omega) t).trans (R.runs_one s t))
      cases p : P.step s with
      | some t => exact ((one t).mp p).symm
      | none =>
        cases r : R.step s with
        | none => rfl
        | some t => exact p.symm.trans ((one t).mpr r)
    refine ⟨same,fun t step k le u => ?_⟩
    rw [← P.from_step step,← R.from_step (same ▸ step)]
    exact h _ (by omega) _
  · rintro ⟨same,rest⟩ k le u
    cases k with
    | zero => exact same_zero P R s 0 (by omega) u
    | succ k =>
      cases p : P.step s with
      | some t =>
        rw [P.from_step p,R.from_step (same.symm.trans p)]
        exact rest t p k (by omega) u
      | none =>
        constructor
        · intro run
          cases run with | head step _ => cases p.symm.trans step
        · intro run
          cases run with | head step _ => cases p.symm.trans (same.trans step)

/-- Look for the first place at which the two procedures part company.
It is enough to explore a single procedure. -/
theorem first_difference (test : State → Prop)
    (diff : ∀ t, P.step t ≠ R.step t ↔ test t) (n : ℕ) (s : State) :
    (¬ P.SameVisits R (n+1) s) ↔
      MayWithin (fun x y => P.step x = some y) test n s := by
  induction n generalizing s with
  | zero => simp [same_succ,same_zero,MayWithin,diff]
  | succ n ih =>
    rw [same_succ]
    simp only [not_and_or,not_forall,exists_prop,MayWithin,diff,ih]

theorem same_answer (n : ℕ) (s : State) (h : P.SameVisits R n s) :
    P.run (n+1) s = R.run (n+1) s := by
  induction n generalizing s with
  | zero => rcases s with ⟨m,ks⟩; cases m <;> cases ks <;> simp [run]
  | succ n ih =>
    obtain ⟨same,rest⟩ := (P.same_succ R n s).mp h
    have tail : (P.step s).bind (P.run (n+1)) = (R.step s).bind (R.run (n+1)) := by
      rw [← same]
      cases p : P.step s with
      | none => rfl
      | some t => exact ih t (rest _ p)
    rcases s with ⟨m,ks⟩
    cases m <;> cases ks <;> first | exact tail | rfl

end Procedure

namespace Language

variable {T K : Type*} [DecidableEq T] [DecidableEq K] (L : Language T K)
variable (S : NativeStructure (State T K))
    (moves : ∀ s t, S.step s .any t ↔ (L.order .earlier).comparison.step s = some t)

include moves in
theorem order_visible (n : ℕ) (s : State T K) :
    S.sat (fun _ => {x | L.consultsOrder x}) (.mayBy .any (.var (0 : Fin 1)) n) s ↔
      ¬ (L.order .earlier).comparison.SameVisits (L.order .later).comparison (n+1) s := by
  rw [S.sat_mayBy,Procedure.first_difference _ _ L.consultsOrder L.step_differs]
  have edges : (fun x y => S.step x .any y) =
      fun x y => (L.order .earlier).comparison.step x = some y :=
    funext fun x => funext fun y => propext (moves x y)
  rw [edges]
  rfl

include moves in
theorem ignore_order (n : ℕ) (a b : T)
    (quiet : ¬ S.sat (fun _ => {x | L.consultsOrder x}) (.mayBy .any (.var (0 : Fin 1)) n)
      (.goto (.terms a b),[])) :
    (L.order .earlier).answer (n+2) a b = (L.order .later).answer (n+2) a b := by
  have same := not_not.mp (quiet ∘ (L.order_visible S moves n _).mpr)
  exact Procedure.same_answer _ _ _ _ same

end Language
end Comparison

end Mettapedia.GSLT.Control
