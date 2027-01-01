module

public import Mettapedia.GSLT.Compilation.BottomUp.Staging

/-!
# An exact, local test for a bounded expansion tree

Keep every static call site, including repeated calls to the same key.
A budget is a bag of keys. One pass takes the roots and all the children
that the bag would open. If that still fits, *every* finite expansion fits.
Conversely bounded visits produce a finite budget. The increasing breadth
traversal computes the least one, in at most its length many rounds.

With one copy of each definition as the budget the total emitted size is
bounded by the size of the original bodies at the same formal operands,
independently of expansion depth. For a bound independent of those
operands see `Staging.installed_uniform` in `UniformStaging`. The graph includes retained entry points as roots, even if they are
also used internally. No code sharing gives permission to reuse a result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging

universe u v
variable {Q : Type u} {V : Type v}

def weight (price : Q → Nat) (keys : List Q) := (keys.map price).sum

theorem weight_mono {l r : List Q} (h : l.Subperm r) (price : Q → Nat) :
    weight price l ≤ weight price r := by
  obtain ⟨mid,order,sub⟩ := List.subperm_iff.mp h
  unfold weight
  rw [← (order.map price).sum_eq]
  clear order h
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

theorem weighted_children (f : Q → List Q) (p : Q → Nat) (xs : List Q) :
    weight (fun x => weight p (f x)) xs = weight p (xs.flatMap f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [weight,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append] at *; rw [ih]

variable (edges : Q → List Q) (roots : List Q)

def visits : Nat → List Q
  | 0 => roots
  | n+1 => roots ++ (visits n).flatMap edges

/-- Top-down and bottom-up counts agree, including at a depth cut. -/
theorem breadth (n : Nat) :
    visits edges roots (n+1) = roots ++ visits edges (roots.flatMap edges) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [visits,ih,List.flatMap_append,visits]

theorem grows (n : Nat) :
    (visits edges roots n).Sublist (visits edges roots (n+1)) := by
  induction n with
  | zero => exact List.sublist_append_left ..
  | succ n ih => exact (ih.flatMap edges).append_left roots

/-- Keys can occur with arbitrary allowance, including zero.
The choice of this allowance is a size policy, not operational semantics. -/
def Budget (bank : List Q) := (roots ++ bank.flatMap edges).Subperm bank

theorem per_key [DecidableEq Q] (bank : List Q) :
    Budget edges roots bank ↔ ∀ q, roots.count q + (bank.flatMap edges).count q ≤ bank.count q := by
  simp only [Budget,List.subperm_iff_count,List.count_append]

theorem Budget.bounds {edges : Q → List Q} {roots bank : List Q}
    (h : Budget edges roots bank) (n : Nat) :
    (visits edges roots n).Subperm bank := by
  induction n with
  | zero => exact (List.sublist_append_left _ _).subperm.trans h
  | succ n ih =>
    obtain ⟨mid,perm,sub⟩ := List.subperm_iff.mp ih
    refine List.Subperm.trans ?_ h
    exact List.subperm_iff.mpr ⟨roots ++ mid.flatMap edges,
      (List.Perm.flatMap_right edges perm).append_left roots,
      (sub.flatMap edges).append_left roots⟩

/-- A fixed point found by iterating from the roots is least among all
allowances. This includes graphs with unreachable cyclic components. -/
theorem fixed_iff :
    (∃ limit, ∀ n, (visits edges roots n).length ≤ limit) ↔
    ∃ bank, Budget edges roots bank ∧ ∀ other, Budget edges roots other → bank.Subperm other := by
  constructor
  · rintro ⟨bound,h⟩
    have stationary : ∃ n, (visits edges roots (n+1)).length = (visits edges roots n).length := by
      by_contra no
      have growth (n : Nat) : n ≤ (visits edges roots n).length := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have grow := (grows edges roots n).length_le
          have ne : (visits edges roots (n+1)).length ≠ (visits edges roots n).length :=
            fun e => no ⟨n,e⟩
          omega
      exact Nat.not_succ_le_self bound ((growth _).trans (h _))
    obtain ⟨n,e⟩ := stationary
    have same := (grows edges roots n).eq_of_length e.symm
    refine ⟨visits edges roots n,?_,fun _ ok => ok.bounds n⟩
    rw [visits] at same
    unfold Budget
    rw [← same]
  · rintro ⟨bank,ok,_⟩
    exact ⟨bank.length,fun n => (ok.bounds n).length_le⟩

variable (P : AnswerSearch.Equations Q V) (openEdge : Q → Q → Bool) (probe : Probe V)

def bodyCost (q : Q) := size probe (P q)

/-- Construction visits each opened body once per path. This measure
counts its original nodes, including slots replaced by another body. -/
def work (n : Nat) :=
  weight (bodyCost P probe) (visits (next P openEdge probe) roots n)

theorem work_step (n : Nat) :
    work roots P openEdge probe (n+1) = weight (bodyCost P probe) roots +
      work (roots.flatMap (next P openEdge probe)) P openEdge probe n := by
  simp only [work,breadth,weight,List.map_append,List.sum_append]

/-- At each opening exactly one call node disappears. This is an equation
for the whole output, not merely a bound on the number of reached heads. -/
theorem emitted (n : Nat) :
    weight (bodyCost (expand P openEdge n) probe) roots +
      (visits (next P openEdge probe) roots n).length =
      work roots P openEdge probe n + roots.length := by
  induction n generalizing roots with
  | zero => rfl
  | succ n ih =>
    let es := next P openEdge probe
    have original (i : Q) : bodyCost P probe i = localSize P openEdge probe i + (es i).length := by
      have h := separate probe (P i) (openEdge i) (fun _ => 1)
      have ones (l : List Q) : (l.map fun _ => 1 : List Nat).sum = l.length := by
        induction l with
        | nil => rfl
        | cons _ xs hx => simp only [List.map_cons,List.sum_cons,List.length_cons,hx,Nat.add_comm]
      simp only [ite_self,ones] at h
      exact h
    have total (xs : List Q) :
        weight (bodyCost (expand P openEdge (n+1)) probe) xs + (xs.flatMap es).length =
          weight (bodyCost P probe) xs + weight (bodyCost (expand P openEdge n) probe)
            (xs.flatMap es) := by
      induction xs with
      | nil => rfl
      | cons x xs h =>
        have step : bodyCost (expand P openEdge (n+1)) probe x =
            localSize P openEdge probe x + weight (bodyCost (expand P openEdge n) probe) (es x) :=
          recurrence P openEdge probe n x
        have eq := original x
        simp only [weight,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
          List.sum_append,List.length_append] at *
        omega
    rw [breadth, List.length_append,work_step]
    have a := total roots
    have b := ih (roots.flatMap es)
    change weight (bodyCost (expand P openEdge (n+1)) probe) roots +
        (roots.length + (visits es (roots.flatMap es) n).length) =
      weight (bodyCost P probe) roots + work (roots.flatMap es) P openEdge probe n + roots.length
    unfold es at *
    omega

theorem linear {bank : List Q} (fit : Budget (next P openEdge probe) roots bank) (n : Nat) :
    weight (bodyCost (expand P openEdge n) probe) roots ≤ work roots P openEdge probe n ∧
    work roots P openEdge probe n ≤ weight (bodyCost P probe) bank := by
  have roots_le : roots.length ≤ (visits (next P openEdge probe) roots n).length := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => rw [visits, List.length_append]; omega
  have eq := emitted roots P openEdge probe n
  exact ⟨by omega,weight_mono (fit.bounds n) _⟩

end Mettapedia.GSLT.Compilation.BottomUp.Staging
