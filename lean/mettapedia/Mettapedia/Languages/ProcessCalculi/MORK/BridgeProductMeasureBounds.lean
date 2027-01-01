module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure

/-!
# Input cost and bounded arithmetic for composed product counts

The structural summary charges one unit per visited node. A chain of
binary branching factors has linearly many input nodes and exponentially
many occurrences. No multiplication is needed when a factor has no
attachment points. In that case even an unrepresentable suffix cannot
make the requested count overflow.

The arithmetic below uses nonnegative counts, a separate overflow tag
and a subtraction and division test before multiplying. The bound is
on represented answers, with a separate obligation that input summaries
and the limit fit the arithmetic used for those quantities. A fold
which computes the count including the root and subtracts it afterwards
must also fit the larger intermediate count and the number of ends.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie
open ProductCursor (edges Edges)
open ZipperPolling (forest nodes)

mutual
  theorem scan_work (t : FTrie Unit) : (scan t).work = nodes t := by
    match t with
    | .empty => rfl
    | .node _ [] => rfl
    | .node _ (h::ts) =>
      change 1 + (scanChildren (h::ts)).work = 1 + forest (h::ts)
      rw [scan_edges_work]

  theorem scan_edges_work (cs : Edges) : (scanChildren cs).work = forest cs := by
    match cs with
    | [] => rfl
    | (_,t)::ts =>
      change (scan t).work + (scanChildren ts).work = nodes t + forest ts
      rw [scan_work,scan_edges_work]
end

theorem below_work (t : FTrie Unit) : (below t).work = nodes t := by
  change 1 + (scanChildren (edges t)).work = _
  rw [scan_edges_work]
  cases t <;> rfl

theorem chain_work (ts : List (FTrie Unit)) : (chain ts).work = (ts.map nodes).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [chain,Summary.thenDo,below_work,ih,List.map_cons,List.sum_cons]

namespace Bounded

def fit (max n : Nat) : Option Nat := if n ≤ max then some n else none

/-- Only the success branch performs the multiplication. The zero
coefficient branch can discard an overflowing continuation. -/
def addCopies (max v e : Nat) (later : Option Nat) : Option Nat :=
  if v > max then none
  else if e = 0 then some v
  else later.bind fun n =>
    if (max - v) / e < n then none else some (v + n * e)

theorem sound (max v e n : Nat) :
    addCopies max v e (fit max n) = fit max (v + e * n) := by
  by_cases large : v > max
  · have too : ¬v + e*n ≤ max := by omega
    simp [addCopies,large,fit,too]
  by_cases zero : e = 0
  · simp [addCopies,fit,zero,show v ≤ max by omega]
  have pos := Nat.pos_of_ne_zero zero
  have fits : v + e*n ≤ max ↔ n ≤ (max - v) / e := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm n]
    omega
  by_cases ok : v + e*n ≤ max
  · have small : n ≤ max := le_trans (Nat.le_mul_of_pos_left n pos) (by omega)
    simp [addCopies,large,zero,fit,small,ok,not_lt.mpr (fits.mp ok),Nat.mul_comm n e]
  · have too := lt_of_not_ge (mt fits.mpr ok)
    by_cases small : n ≤ max <;> simp [addCopies,large,zero,fit,small,ok,too]

/-- At zero ends this stops without traversing the remaining factors. -/
def run (max : Nat) : List (FTrie Unit) → Option Nat
  | [] => some 0
  | t::ts =>
    let s := below t
    if s.ends = 0 then fit max s.values
    else addCopies max s.values s.ends (run max ts)

theorem exact_chain (max : Nat) (ts : List (FTrie Unit)) :
    run max ts = fit max (chain ts).values := by
  induction ts with
  | nil => simp [run,fit,chain]
  | cons t ts ih =>
    simp only [run,chain,Summary.thenDo,Summary.apply,ih,sound]
    split
    · rename_i h
      rw [h,Nat.zero_mul,Nat.add_zero]
    · rfl

def atFocus (max : Nat) (pc : ProductCursor) : Option Nat :=
  addCopies max (if pc.isVal then 1 else 0) 1 (run max (pc.active::pc.rest))

theorem exact_focus (max : Nat) (pc : ProductCursor) :
    atFocus max pc = fit max (ProductCursor.snapshot pc).entries.length := by
  rw [atFocus,exact_chain,sound,Nat.one_mul,← count_exact]
  rfl

theorem overflow_iff (max : Nat) (pc : ProductCursor) :
    atFocus max pc = none ↔ max < (ProductCursor.snapshot pc).entries.length := by
  rw [exact_focus,fit]
  split <;> simp_all

/-- A strict right fold instead requires *every* suffix to fit. -/
def strict (max : Nat) : List (FTrie Unit) → Option Nat
  | [] => some 0
  | t::ts => (strict max ts).bind fun n =>
    addCopies max (below t).values (below t).ends (some n)

theorem strict_iff (max : Nat) (ts : List (FTrie Unit)) (k : Nat) :
    strict max ts = some k ↔
      k = (chain ts).values ∧ ∀ us, us <:+ ts → (chain us).values ≤ max := by
  induction ts generalizing k with
  | nil => simp [strict,chain,eq_comm]
  | cons t ts ih =>
    have step : (chain (t::ts)).values =
        (below t).values + (below t).ends * (chain ts).values := rfl
    constructor
    · intro ok
      rw [strict] at ok
      obtain ⟨n,h,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,safe⟩ := (ih n).mp h
      have fits : fit max (chain ts).values = some (chain ts).values :=
        ite_eq_left (safe ts (List.suffix_refl _))
      rw [← fits,sound,← step,fit] at rest
      split at rest
      · rename_i le
        refine ⟨(Option.some.inj rest).symm,fun us within => ?_⟩
        rcases List.suffix_cons_iff.mp within with rfl|sub
        · exact le
        · exact safe _ sub
      · cases rest
    · rintro ⟨rfl,safe⟩
      have tail : ∀ us, us <:+ ts → (chain us).values ≤ max :=
        fun us sub => safe us (sub.trans (List.suffix_cons _ _))
      have fits : fit max (chain ts).values = some (chain ts).values :=
        ite_eq_left (tail _ (List.suffix_refl _))
      rw [strict,(ih _).mpr ⟨rfl,tail⟩,Option.bind_some,← fits,sound,← step]
      exact ite_eq_left (safe _ (List.suffix_refl _))

end Bounded

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure
