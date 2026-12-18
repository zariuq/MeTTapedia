module

public import Mettapedia.Languages.MeTTa.Relay.EquationObservation
meta import Mettapedia.Languages.MeTTa.Relay.EquationObservation
public import Mettapedia.Machines.Specialization.PreparationCost

/-!
# Choosing whether to prepare a binary natural method

Count entries of the source equations under strict evaluation. A call
first evaluates its argument, even if the earlier function ignores it.
Compare this with the depth required by the scan. These are explicit
units of the model, not estimates of elapsed time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationDemand

open EquationRecursion EquationMethod EquationObservation
open Mettapedia.Machines.Specialization.PreparationCost
open Mettapedia.GSLT.Memo.ReuseEconomics

variable {b : Bool}

def sites {b : Bool} : Body b → ℕ
  | .zero | .argument | .previous => 0
  | .succ u => sites u
  | .call u => sites u + 1

/-- At each call accumulate both the cost of the argument and the
cost of applying the predecessor to the resulting value. -/
def visit {b : Bool} (k : ℕ) (f : ℕ → ℕ × ℕ) (x : ℕ) : Body b → ℕ × ℕ
  | .zero => (0,0)
  | .argument => (x,0)
  | .previous => (k,0)
  | .succ u => let a := visit k f x u; (a.1+1,a.2)
  | .call u =>
    let a := visit k f x u
    let r := f a.1
    (r.1,a.2 + r.2)

variable (z : Body false) (s : Body true)

def direct : ℕ → ℕ → ℕ × ℕ
  | 0, x => let a := visit 0 (fun y => (y,0)) x z; (a.1,a.2+1)
  | k+1, x => let a := visit k (direct k) x s; (a.1,a.2+1)

def entries : ℕ → ℕ
  | 0 => 1
  | k+1 => sites s * entries k + 1

theorem visit_exact (u : Body b) (k x w : ℕ) (f : ℕ → ℕ × ℕ) (g : ℕ → ℕ)
    (ih : ∀ a, f a = (g a,w)) :
    visit k f x u = (u.read k g x,sites u * w) := by
  induction u <;> simp_all [visit,sites,Body.read,Nat.add_mul]

theorem direct_exact (n x : ℕ) :
    direct z s n x = (eval z s n x,entries s n) := by
  induction n generalizing x with
  | zero =>
    simp [direct,entries,eval,visit_exact z 0 x 0 (fun y => (y,0)) id (fun _ => rfl)]
  | succ k ih => simp [direct,entries,eval,visit_exact _ _ _ _ _ _ ih]

theorem key_and_sites_iff (u : Body false) (v : Body true) :
    (key z s = key u v ∧ sites s = sites v) ↔
      ∀ n x, direct z s n x = direct u v n x := by
  simp only [direct_exact,Prod.mk.injEq,key_iff]
  constructor
  · rintro ⟨answers,r⟩ n x
    refine ⟨answers n x,?_⟩
    induction n with
    | zero => rfl
    | succ k ih => rw [entries,entries,ih,r]
  · intro h
    exact ⟨fun n x => (h n x).1, by simpa [entries] using (h 1 0).2⟩

theorem same_numbers_different_work (n x : ℕ) :
    direct .argument .argument n x = (x,1) ∧
    direct .argument (.call (.call .argument)) n x = (x,2^(n+1)-1) := by
  rw [direct_exact,direct_exact,of_key
    (z := .argument) (s := .call (.call .argument))
    (u := .argument) (v := .argument) (by decide)]
  have count : entries (.call (.call .argument)) n + 1 = 2^(n+1) := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [entries,pow_succ _ (k+1),← ih]
      simp only [sites]
      omega
  rw [← count, Nat.add_sub_cancel]
  cases n <;> simp [eval,Body.read,entries,sites]

def quoteCalls (s : Body true) (n : ℕ) : Request := (entries s n, n+2)

inductive Route where
  | source | prepare | scan
  deriving DecidableEq

/-- While unprepared, carry forgone savings. Once prepared, retain the
option of using the source on requests where the loop is dearer. -/
def choose (price : ℕ) (credit : Option ℕ) (q : Request) : Route × Option ℕ × ℕ :=
  match credit with
  | none => if q.1 ≤ q.2 then (.source,none,q.1) else (.scan,none,q.2)
  | some d =>
    if d + (q.1 - q.2) ≤ price then (.source,some (d + (q.1 - q.2)),q.1)
    else (.prepare,none,price+q.2)

open IntegerMethod

def request (x n : ℕ) : Route → Option Value
  | .source => some (.num (direct z s n x).1)
  | .prepare | .scan => execute z s x (n+2) .entry [.num n]

theorem request_exact (x n : ℕ) (r : Route) :
    request z s x n r = some (.num (eval z s n x)) := by
  cases r with
  | source => simp [request,direct_exact]
  | prepare | scan =>
    simpa [request] using node_answer z s x n 0

def run (x price : ℕ) : Option ℕ → List ℕ → List (Option Value) × ℕ
  | _, [] => ([],0)
  | credit, n::ns =>
    let (route, next, amount) := choose price credit (quoteCalls s n)
    let rest := run x price next ns
    (request z s x n route :: rest.1, amount + rest.2)

theorem run_exact (x price : ℕ) (credit : Option ℕ) (ns : List ℕ) :
    (run z s x price credit ns).1 = ns.map (fun n => some (.num (eval z s n x))) := by
  induction ns generalizing credit with
  | nil => rfl
  | cons n ns ih => simp [run,request_exact,ih]

theorem run_ready (x price : ℕ) (ns : List ℕ) :
    (run z s x price none ns).2 = ready (ns.map (quoteCalls s)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [run,choose,List.map_cons]
    split <;> simp only [ih,ready,List.map_cons,List.sum_cons] <;> omega

theorem run_price (x price d : ℕ) (ns : List ℕ) (valid : d ≤ price) :
    (run z s x price (some d) ns).2 = serve price d (ns.map (quoteCalls s)) := by
  induction ns generalizing d with
  | nil => rfl
  | cons n ns ih =>
    simp only [run,choose,List.map_cons,serve]
    split
    · rename_i h
      rw [ih _ h]
    · rw [run_ready]
      omega

def interval (s : Body true) (price : ℕ) (ns : List ℕ) : Interval :=
  ⟨0,price,ns.map (quoteCalls s)⟩

theorem bound_cost (x price : ℕ) (ns : List ℕ) :
    (run z s x price (some 0) ns).2 ≤
      2 * min (interval s price ns).plain (interval s price ns).retain := by
  rw [run_price z s x price 0 ns (Nat.zero_le _)]
  simpa only [adaptive,interval,Nat.zero_add] using competitive (interval s price ns)

def capped (r price : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => min price acc
  | n+1, acc =>
    if price ≤ acc then price else capped r price n (r*acc+1)

/-- The next choice cannot use a saving above the entire setup cost.
Stop growing the geometric sum as soon as the choice is forced. -/
theorem capped_exact (r price : ℕ) (pos : 1 ≤ r) (n acc : ℕ) :
    capped r price n acc = min price (Nat.rec acc (fun _ v => r*v+1) n) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [capped]
    have shift_acc : Nat.rec (motive := fun _ => ℕ) acc (fun _ v => r*v+1) (n+1) =
        Nat.rec (r*acc+1) (fun _ v => r*v+1) n := by
      clear ih
      induction n with
      | zero => rfl
      | succ k h => exact congrArg (fun v => r*v+1) h
    rw [shift_acc]
    split
    · rename_i h
      have up (v : ℕ) : v ≤ r*v := by simpa using Nat.mul_le_mul_right v pos
      have first := up acc
      symm
      apply min_eq_left
      clear ih shift_acc
      induction n with
      | zero => exact show price ≤ r*acc+1 by omega
      | succ k ih => exact le_trans ih (le_trans (up _) (Nat.le_succ _))
    · exact ih _

def quoteBounded (s : Body true) (price n : ℕ) : Request :=
  let work := match sites s with
    | 0 => 1
    | 1 => n + 1
    | r+2 => capped (r+2) (price+n+3) n 1
  (work,n+2)

theorem quote_exact (price n : ℕ) :
    (quoteBounded s price n).1 = min (price+n+3) (entries s n) := by
  unfold quoteBounded
  cases h : sites s with
  | zero =>
    cases n <;> simp [entries,h]
  | succ r =>
    cases r with
    | zero =>
      have one : entries s n = n+1 := by
        induction n with
        | zero => rfl
        | succ k ih => simp [entries,ih,h]
      simp only [one]
      omega
    | succ r =>
      have count : entries s n = Nat.rec (motive := fun _ => ℕ) 1
          (fun _ v => (r+2)*v+1) n := by
        induction n with
        | zero => rfl
        | succ k ih => rw [entries,h,ih]
      exact (capped_exact _ _ (by omega) n 1).trans (congrArg (min _) count.symm)

theorem same_choice (price n : ℕ) (credit : Option ℕ) :
    choose price credit (quoteBounded s price n) = choose price credit (quoteCalls s n) := by
  have pair : quoteBounded s price n = (min (price+n+3) (entries s n), n+2) :=
    Prod.ext (quote_exact s price n) rfl
  rw [pair]
  unfold quoteCalls
  by_cases small : entries s n ≤ price+n+3
  · rw [min_eq_right small]
  rw [min_eq_left (le_of_not_ge small)]
  cases credit <;> simp only [choose] <;> split <;> split <;> first | rfl | omega

namespace Controls

def twice : Body true := .call (.call .argument)

#guard quoteBounded twice 6 1000000 == (1000009,1000002)
#guard run (.succ .argument) twice 3 6 (some 0) [2,2,2,0,5] ==
  ([some (.num 7),some (.num 7),some (.num 7),some (.num 4),some (.num 35)],32)

end Controls

end Mettapedia.Languages.MeTTa.Relay.EquationDemand
