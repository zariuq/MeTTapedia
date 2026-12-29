module

public import Mettapedia.Machines.Cursor.ProjectedBags

/-!
# Bounded observations of a join

A question asking for exactly k solutions may reject at solution
k+1. A weighted leaf need not be expanded, and a product that does
not fit in one machine word can still settle the question. A proof
of uniqueness requires an actual end of the search.

The evaluator below passes each branch the remaining allowance.
Its answer is compared with the list of simultaneous assignments
to the original unprojected occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.BoundedIntersection

open FactorIntersection
open Mettapedia.GSLT.Dynamics.RelationalCardinality

variable {X A R : Type}

/-- Entries above the allowance have the same meaning for this
particular observation. A later zero factor must still be read. -/
def multiply (limit : Nat) : Nat → List Nat → Nat
  | acc, [] => min limit acc
  | acc, n :: more => multiply limit (min limit (acc*n)) more

theorem clip_product (limit a b : Nat) : min limit (min limit a * b) = min limit (a*b) := by
  by_cases small : a ≤ limit
  · rw [min_eq_right small]
  rw [min_eq_left (le_of_not_ge small)]
  cases b with
  | zero => simp
  | succ b =>
    have h : limit ≤ limit * (b+1) := by rw [Nat.mul_succ]; omega
    have g : limit ≤ a * (b+1) := by rw [Nat.mul_succ]; omega
    rw [min_eq_left h,min_eq_left g]

theorem multiply_exact (limit acc : Nat) (ns : List Nat) :
    multiply limit acc ns = min limit (acc*ns.prod) := by
  induction ns generalizing acc with
  | nil => simp [multiply]
  | cons n ns ih =>
    rw [multiply,ih,clip_product,List.prod_cons,Nat.mul_assoc]

/-- Every factor not yet read must be known to be inhabited before a
partial product alone can prove saturation. -/
theorem product_stop (limit acc : Nat) (enough : limit ≤ acc)
    (ns : List Nat) (inhabited : ∀ n ∈ ns, n ≠ 0) : multiply limit acc ns = limit := by
  have pos : 0 < ns.prod := List.prod_pos (fun n mem => Nat.pos_of_ne_zero (inhabited n mem))
  rw [multiply_exact,min_eq_left (le_trans enough (Nat.le_mul_of_pos_right _ pos))]

/-- If either a product or the subsequent addition cannot be represented,
all representable thresholds have been reached. -/
theorem overflow {width limit sum acc : Nat} {ns : List Nat}
    (fits : limit < 2 ^ width) (large : 2 ^ width ≤ sum + acc)
    (inhabited : ∀ n ∈ ns, n ≠ 0) :
    min limit (sum + acc * ns.prod) = limit := by
  have pos : 0 < ns.prod := List.prod_pos (fun n mem => Nat.pos_of_ne_zero (inhabited n mem))
  exact min_eq_left (le_trans (le_trans fits.le large) (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _))

/-- The subquery at x receives the residual bound, rather than a bound on
the number of different x's. -/
def visit (probe : X → Nat → Nat) : List X → Nat → Nat
  | [], _ => 0
  | x :: xs, limit =>
    if limit = 0 then 0 else
      let n := probe x limit
      if n = limit then limit else n + visit probe xs (limit-n)

theorem visit_exact (size : X → Nat) (probe : X → Nat → Nat)
    (valid : ∀ x n, probe x n = min n (size x)) (xs : List X) (limit : Nat) :
    visit probe xs limit = min limit (xs.map size).sum := by
  induction xs generalizing limit with
  | nil => simp [visit]
  | cons x xs ih =>
    rw [visit,List.map_cons,List.sum_cons,valid]
    simp only [ih]
    split_ifs <;> omega

/-- Production may stop without reading the suffix only on the high
side of the equality test. -/
theorem suffix_irrelevant (size : X → Nat) (probe : X → Nat → Nat)
    (valid : ∀ x n, probe x n = min n (size x)) (xs tail : List X) (limit : Nat)
    (enough : visit probe xs limit = limit) :
    visit probe (xs ++ tail) limit = limit := by
  rw [visit_exact size probe valid] at enough ⊢
  rw [List.map_append,List.sum_append]
  omega

variable [DecidableEq A]

/-- A branch per common key. Each leaf keeps one copy of each surviving
physical occurrence, including repeated identical rows. -/
noncomputable def probe : List (Key R A) → List (List R) → Nat → Nat
  | [], rows, limit => multiply limit 1 (rows.map List.length)
  | c :: cs, rows, limit =>
    visit (fun v => probe cs (rows.map (List.filter (permits c v)))) (domain c rows).toList limit

theorem probe_exact (cs : List (Key R A)) (rows : List (List R)) (limit : Nat) :
    probe cs rows limit = min limit (FactorIntersection.count cs rows) := by
  induction cs generalizing rows limit with
  | nil => simp [probe,multiply_exact,count,leafMultiplicity]
  | cons c cs ih =>
    let size := fun v => count cs (rows.map (List.filter (permits c v)))
    rw [probe,visit_exact size _ (fun v n => ih _ n),count]
    rw [← List.sum_toFinset size (domain c rows).nodup_toList,Finset.toList_toFinset]

theorem detects (cs : List (Key R A)) (rows : List (List R))
    (supplied : ∀ c ∈ cs, Supplied c rows) (k : Nat) :
    probe cs rows (k+1) = k ↔ (occurrenceProduct rows).countP (compatible cs) = k := by
  rw [probe_exact,count_exact _ _ supplied]
  omega

open ProjectedBags
variable {K B I : Type} [DecidableEq K] [DecidableEq B]

theorem original (bags : List (Bag K A I)) (code : A → Option B)
    (covered : Covered bags code) (faithful : Separates code) (k : Nat) :
    probe (columns bags code) ((bags.map expand).map (List.filter passes)) (k+1) = k ↔
      (solutions bags).length = k := by
  rw [probe_exact,← exact_count bags code covered faithful,compute]
  omega

theorem unique (bags : List (Bag K A I)) (code : A → Option B)
    (covered : Covered bags code) (faithful : Separates code) :
    probe (columns bags code) ((bags.map expand).map (List.filter passes)) 2 = 1 ↔
      ∃ choice, solutions bags = [choice] :=
  (original bags code covered faithful 1).trans List.length_eq_one_iff

namespace Controls

theorem duplicate_and_wildcard :
    visit (fun w k => min k w) [1,2] 2 = 2 ∧
    visit (fun w k => min k w) [2,0] 2 = 2 ∧
    visit (fun w k => min k w) [0,1] 2 = 1 := by decide

theorem zero_tail : multiply 2 3 [2,0] = 0 := by decide

theorem premature :
    visit (fun w k => min k w) [1] 1 = visit (fun w k => min k w) [1,1] 1 ∧
    visit (fun w k => min k w) [1] 2 ≠ visit (fun w k => min k w) [1,1] 2 := by decide

end Controls

end Mettapedia.Machines.Cursor.BoundedIntersection
