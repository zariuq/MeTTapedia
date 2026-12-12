module

public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
import all Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Work allowances for ordered answer queries

The breadth allowance counts source contraction frontiers. Opening a
frontier can also require a finite amount of native work. A cut at that
frontier keeps the answers already published in their original order.
The work allowance is available separately for each frontier.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.AnswerDemand
open Mettapedia.GSLT.Control.FairOccurrenceEnumeration (prefixAnswers Status)
open private prefix_extends from Mettapedia.GSLT.Control.EvaluationAnswerDemand
open Mettapedia.GSLT.Control.AuthoredEvaluation.AnswerDemand (consume)

variable {S A : Type}

/-- The first work allowance that closes a frontier, when such an allowance
exists. This model assumes fixed provider data. A frontier can lack a
finite threshold if its physical table keeps growing. -/
abbrev Work (S : Type) := List S → Option Nat

def covered (cost : Work S) (frontier : List S) (work : Nat) : Bool :=
  (cost frontier).any (· ≤ work)

def affordable (next : S → List S) (cost : Work S) (work : Nat) : Nat → List S → Nat
  | 0,_ => 0
  | n+1,[] => n+1
  | n+1,a::as =>
    if covered cost (a::as) work then affordable next cost work n ((a::as).flatMap next) + 1
    else 0

def runWithWork (next : S → List S) (report : S → Option A) (cost : Work S) (work : Nat) :
    Nat → List S → AnswerDemand → AnswerResult A
  | 0,frontier,q => run next report 0 frontier q
  | n+1,[],q => run next report (n+1) [] q
  | n+1,a::as,q =>
    if covered cost (a::as) work then
      if q = .take 0 then ⟨[],.satisfied⟩ else
        consume q ((a::as).filterMap report) (fun remaining =>
          runWithWork next report cost work n ((a::as).flatMap next) remaining)
    else run next report 0 (a::as) q

theorem runWithWork_exact (next : S → List S) (report : S → Option A) (cost : Work S) (work n : Nat)
    (roots : List S) (q : AnswerDemand) :
    runWithWork next report cost work n roots q = run next report (affordable next cost work n roots) roots q := by
  induction n generalizing roots q with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil => rfl
    | cons a as =>
      simp only [runWithWork,affordable]
      split
      · rw [run]
        split
        · rfl
        · congr 1; funext remaining; exact ih _ _
      · rfl

theorem affordable_le (next : S → List S) (cost : Work S) (work n : Nat) (roots : List S) :
    affordable next cost work n roots ≤ n := by
  induction n generalizing roots with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases roots with
    | nil => exact Nat.le_refl _
    | cons a as =>
      simp only [affordable]
      split
      · exact Nat.succ_le_succ (ih _)
      · exact Nat.zero_le _

theorem affordable_mono (next : S → List S) (cost : Work S) {work more : Nat} (allowance : work ≤ more)
    (n : Nat) (roots : List S) : affordable next cost work n roots ≤ affordable next cost more n roots := by
  induction n generalizing roots with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil => exact Nat.le_refl _
    | cons a as =>
      simp only [affordable]
      by_cases ok : covered cost (a::as) work = true
      · obtain ⟨k,read,valid⟩ := Option.any_eq_true .. |>.mp ok
        have moreOk : covered cost (a::as) more = true :=
          Option.any_eq_true .. |>.mpr ⟨k,read,decide_eq_true (Nat.le_trans (of_decide_eq_true valid) allowance)⟩
        simp only [ok,moreOk,↓reduceIte,Nat.succ_le_succ_iff]
        exact ih _
      · simp [ok]

private theorem take_answers (k : Nat) (xs : List A) (s : Status) :
    ((take k).observe xs s).answers = xs.take k := by
  by_cases enough : k ≤ xs.length
  · simp [observe,enough]
  · simp [observe,enough,List.take_of_length_le (by omega : xs.length ≤ k)]

/-- Increasing the physical allowance may expose later answers but cannot
change the order of the already published prefix for the same provider. -/
theorem answers_work_prefix (next : S → List S) (report : S → Option A) (cost : Work S) {work more : Nat}
    (allowance : work ≤ more) (n : Nat) (roots : List S) (q : AnswerDemand) :
    (runWithWork next report cost work n roots q).answers <+:
      (runWithWork next report cost more n roots q).answers := by
  rw [runWithWork_exact,runWithWork_exact,run_exact,run_exact]
  let a := affordable next cost work n roots
  let b := affordable next cost more n roots
  have monotone : a ≤ b := affordable_mono next cost allowance n roots
  have longer : a + (b-a) = b := by omega
  have pref : prefixAnswers next report roots a <+: prefixAnswers next report roots b := by
    obtain ⟨tail,rest⟩ := prefix_extends next report roots a (b-a)
    exact ⟨tail,longer ▸ rest.symm⟩
  cases q with
  | all => exact pref
  | take k => simpa only [take_answers] using pref.take k

/-- A finite collection of required inspections has a single sufficient
allowance. This is a maximum over frontiers, since the same allowance is
available on each call. There is no charge for an empty frontier. -/
def required (next : S → List S) (cost : Work S) : Nat → List S → Option Nat
  | 0,_ | _,[] => some 0
  | n+1,a::as => do
    let here ← cost (a::as)
    let rest ← required next cost n ((a::as).flatMap next)
    return max here rest

theorem meets_required (next : S → List S) (cost : Work S) (n : Nat) (roots : List S) (work : Nat) :
    affordable next cost work n roots = n ↔ ∃ k, required next cost n roots = some k ∧ k ≤ work := by
  induction n generalizing roots with
  | zero => simp [affordable,required]
  | succ n ih =>
    cases roots with
    | nil => simp [affordable,required]
    | cons a as =>
      cases h : cost (a::as) with
      | none => simp [affordable,required,covered,h]
      | some here =>
        by_cases allowed : here ≤ work
        · simp only [affordable,covered,h,Option.any_some,decide_eq_true allowed,↓reduceIte,Nat.succ.injEq,ih,
            required]
          cases required next cost n ((a :: as).flatMap next) <;>
            simp [allowed,pure]
        · simp only [affordable,covered,h,Option.any_some,decide_eq_false_iff_not.mpr allowed,Bool.false_eq_true,
            ↓reduceIte,Nat.zero_ne_add_one,false_iff,required]
          cases required next cost n ((a :: as).flatMap next) <;>
            simp [allowed,pure,Nat.max_le]

theorem run_full_work (next : S → List S) (report : S → Option A) (cost : Work S) (n : Nat) (roots : List S)
    (q : AnswerDemand) {requiredWork work : Nat} (finite : required next cost n roots = some requiredWork)
    (allowance : requiredWork ≤ work) :
    runWithWork next report cost work n roots q = run next report n roots q := by
  rw [runWithWork_exact,(meets_required next cost n roots work).mpr ⟨requiredWork,finite,allowance⟩]

/-- Every fair source answer can be published with finite breadth and
work allowances when every finite source prefix has a closing work bound.
The reverse implication needs no totality of the physical observer. -/
theorem eventual_answer (next : S → List S) (report : S → Option A) (cost : Work S) (roots : List S) (a : A)
    (finite : ∀ n, (required next cost n roots).isSome) :
    (∃ n work, a ∈ (runWithWork next report cost work n roots .all).answers) ↔
      ∃ n, a ∈ (run next report n roots .all).answers := by
  constructor
  · rintro ⟨n,w,seen⟩
    exact ⟨affordable next cost w n roots,runWithWork_exact next report cost w n roots .all ▸ seen⟩
  · rintro ⟨n,seen⟩
    obtain ⟨k,bound⟩ := Option.isSome_iff_exists.mp (finite n)
    exact ⟨n,k,(run_full_work next report cost n roots .all bound le_rfl).symm ▸ seen⟩

end Mettapedia.GSLT.Control.AuthoredEvaluation.AnswerDemand
