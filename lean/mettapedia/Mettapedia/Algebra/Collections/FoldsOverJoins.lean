module

public import Mettapedia.Algebra.Collections.Collectors
public import Mettapedia.GSLT.Dynamics.JoinAggregation

/-!
# What all answers of a join come to, from the two tables alone

The answers to `r(X, Y), s(Y, Z)` over facts are the join of two tables. There may be as many as the
product of their lengths. Somebody who wants to know how many there are, their sum or the greatest of
them need not go through them. It is enough to go once through each table.

`GSLT.Dynamics.JoinAggregation` proves this for sums in semirings, where the weight of an answer is a
product of weights of facts. Here **the values lie in any commutative monoid** (`foldJoin_eq`): the value
of an answer is put together from a value of each of its two facts. A fact takes part once for each
partner that it has in the other table, so its value counts as many times. One pass over the second
table notes for each key how many facts have it, and what their values come to (`partners`). One pass
over the first table then puts all together (`foldJoin`).

## What is proved

* `foldJoin_eq`: what the two passes give is what all answers of the join come to.
* `foldJoin_keys`: the same as a sum over the keys: only the counts and the values of the groups matter.
* `foldJoin_idempotent`: if a value put to itself is itself, as with the greatest of numbers, it only
  matters whether a fact has a partner.
* `summed_join`, `counted_join`, `greatest_join`: this is the result of the collectors that sum, count and
  take the greatest, run over the answers in the order of the nested loops.

## What is assumed

The operation is commutative and associative, on all values that occur. Sums of rounded numbers are
not, and neither is "the first of the greatest" (`Collector.Controls`).

## Controls

* `Controls.one_key`: if all facts have one key, there are as many answers as the product of the lengths,
  and the passes go through as many facts as their sum.
* `Controls.no_partner`: a fact that has no partner gives no answer. Who evaluates it all the same may
  find an error in it that the search never comes to.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.Collections.FoldsOverJoins

open Mettapedia.GSLT.Dynamics.JoinAggregation

variable {X Y Z M : Type*} [DecidableEq Y] [AddCommMonoid M]

/-! ## Two passes -/

/-- **One pass over a table**: for each key how many facts have it, and what their values come to. -/
def partners (S : List (Y × Z)) (w : Y × Z → M) : Y → ℕ × M :=
  groupTable Prod.fst (fun s => (1, w s)) S

/-- **What all answers of the join come to, from one pass over each table.** `u` and `w` are the values
of the facts. -/
def foldJoin (R : List (X × Y)) (S : List (Y × Z)) (u : X × Y → M) (w : Y × Z → M) : M :=
  let table := partners S w
  R.foldl (fun m r => m + ((table r.2).1 • u r + (table r.2).2)) 0

section Tables

variable (S : List (Y × Z)) (w : Y × Z → M) (y : Y)

theorem partners_eq : partners S w y =
    (((S.filter fun s => s.1 = y).length), ((S.filter fun s => s.1 = y).map w).sum) := by
  rw [partners, groupTable_apply, groupSum]
  induction S.filter fun s => s.1 = y with
  | nil => rfl
  | cons s l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_comm]
      rfl

theorem partners_fst : (partners S w y).1 = S.countP fun s => s.1 = y := by
  rw [partners_eq, List.countP_eq_length_filter]

theorem partners_snd : (partners S w y).2 = groupSum Prod.fst w S y := by
  rw [partners_eq]
  rfl

end Tables

variable (R : List (X × Y)) (S : List (Y × Z)) (u : X × Y → M) (w : Y × Z → M)

theorem foldJoin_sum : foldJoin R S u w =
    (R.map fun r => (partners S w r.2).1 • u r + (partners S w r.2).2).sum := by
  rw [foldJoin, List.sum_eq_foldl, List.foldl_map]

/-- **The two passes give what all answers of the join come to.** -/
theorem foldJoin_eq : foldJoin R S u w =
    ((join R S).map fun t => u (t.1, t.2.1) + w (t.2.1, t.2.2)).sum := by
  rw [foldJoin_sum, join, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [partners_eq, List.map_map]
  have each : ∀ s ∈ S.filter fun s => s.1 = r.2,
      ((fun t : X × Y × Z => u (t.1, t.2.1) + w (t.2.1, t.2.2)) ∘ fun s => (r.1, r.2, s.2)) s =
        u r + w s := by
    intro s member
    have same : s.1 = r.2 := of_decide_eq_true (List.mem_filter.mp member).2
    simp only [Function.comp_apply, ← same, Prod.mk.eta]
    rw [same]
  rw [List.map_congr_left each]
  induction S.filter fun s => s.1 = r.2 with
  | nil => simp
  | cons s l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, succ_nsmul']
      exact add_add_add_comm _ _ _ _

/-- **Key by key**: the value of a fact counts once for each partner. -/
theorem foldJoin_keys : foldJoin R S u w = ∑ y ∈ (R.map Prod.snd).toFinset,
    ((S.countP fun s => s.1 = y) • groupSum Prod.snd u R y +
      (R.countP fun r => r.2 = y) • groupSum Prod.fst w S y) := by
  rw [foldJoin_sum, sum_map_eq_sum_groupSum Prod.snd _ fun r member away =>
    absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, member, rfl⟩)) away]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← partners_fst S w y, ← partners_snd S w y, groupSum, groupSum,
    List.countP_eq_length_filter]
  have each : ∀ r ∈ R.filter fun r => r.2 = y, (partners S w r.2).1 • u r + (partners S w r.2).2 =
      (partners S w y).1 • u r + (partners S w y).2 := by
    intro r member
    have same : r.2 = y := of_decide_eq_true (List.mem_filter.mp member).2
    rw [same]
  rw [List.map_congr_left each]
  generalize partners S w y = p
  induction R.filter fun r => r.2 = y with
  | nil => simp
  | cons r l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, succ_nsmul', nsmul_add]
      exact add_add_add_comm _ _ _ _

/-- **If a value put to itself is itself**, it matters only whether there is a partner. -/
theorem foldJoin_idempotent (same : ∀ m : M, m + m = m) : foldJoin R S u w =
    (R.map fun r => if (partners S w r.2).1 = 0 then 0 else u r + (partners S w r.2).2).sum := by
  have times : ∀ (n : ℕ) (m : M), (n + 1) • m = m := by
    intro n m
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ih, same]
  rw [foldJoin_sum]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  by_cases none_ : (partners S w r.2).1 = 0
  · have empty : S.filter (fun s => s.1 = r.2) = [] := by
      rw [partners_eq] at none_
      exact List.length_eq_zero_iff.mp none_
    rw [ite_eq_left none_, partners_eq, empty]
    simp
  · rw [ite_eq_right none_]
    obtain ⟨n, more⟩ := Nat.exists_eq_succ_of_ne_zero none_
    rw [more, times]

/-! ## The collectors -/

section Collectors

variable {X Y Z M ε : Type} [DecidableEq Y] [AddCommMonoid M] {R : List (X × Y)}
  {S : List (Y × Z)} {u : X × Y → M} {w : Y × Z → M}

/-- **A sum over all answers of a join** in the order of the nested loops, computed from the tables. -/
theorem summed_join {number : X × Y × Z → Except ε M} {add : M → M → Except ε M}
    (fine : ∀ t ∈ join R S, number t = .ok (u (t.1, t.2.1) + w (t.2.1, t.2.2)))
    (adds : ∀ a b : M, add a b = .ok (a + b)) :
    (Collector.summed number add 0).result (join R S) = .ok (some (foldJoin R S u w)) := by
  rw [Collector.result_summed_monoid fine adds, foldJoin_eq]

/-- **The number of answers of a join.** Each fact of the first table counts as often as it has partners. -/
theorem counted_join : (Collector.counted (ε := ε)).result (join R S) =
    .ok (some (foldJoin R S (fun _ => 0) fun _ => 1)) := by
  rw [Collector.result_counted, foldJoin_eq]
  simp

end Collectors

/-! ## The greatest answer -/

section Greatest

variable {X Y Z K ε : Type} [DecidableEq Y] [LinearOrder K] {R : List (X × Y)} {S : List (Y × Z)}
  {u : X × Y → WithBot K} {w : Y × Z → WithBot K}

variable (K) in
/-- **The greater of two values, where there may be none**: a commutative monoid. -/
abbrev greaterOf : AddCommMonoid (WithBot K) where
  add := max
  add_assoc := max_assoc
  zero := ⊥
  zero_add := max_bot_left
  add_zero := max_bot_right
  add_comm := max_comm
  nsmul := @nsmulRec _ ⟨⊥⟩ ⟨max⟩

/-- **The greatest of all answers of a join, computed from the tables.** The value of an answer is the
greater one of what its two facts say; a fact that says nothing has the value `⊥`. Without answers there
is no greatest, and this is `⊥`, too. (Which answer is the first with this value, the tables do not
say: see `Collector.Controls.witness_sees_order`.) -/
theorem greatest_join {number : X × Y × Z → Except ε K} {value : X × Y × Z → K}
    (fine : ∀ t ∈ join R S, number t = .ok (value t))
    (facts : ∀ t ∈ join R S, (value t : WithBot K) = max (u (t.1, t.2.1)) (w (t.2.1, t.2.2))) :
    (Collector.reduced number fun a b => .ok (max a b)).result (join R S) =
      .ok (@foldJoin X Y Z (WithBot K) _ (greaterOf K) R S u w) := by
  let _ : AddCommMonoid (WithBot K) := greaterOf K
  rw [foldJoin_eq]
  generalize join R S = answers at fine facts
  have all : ∀ (l : List (X × Y × Z)) (a : K),
      (∀ t ∈ l, (value t : WithBot K) = max (u (t.1, t.2.1)) (w (t.2.1, t.2.2))) →
        (((l.map value).foldl max a : K) : WithBot K) =
          max (a : WithBot K) (l.map fun t => u (t.1, t.2.1) + w (t.2.1, t.2.2)).sum := by
    intro l
    induction l with
    | nil => exact fun a _ => (max_bot_right (a : WithBot K)).symm
    | cons t l ih =>
        intro a here
        rw [List.map_cons, List.foldl_cons, ih _ fun t' member =>
          here t' (List.mem_cons_of_mem _ member), List.map_cons, List.sum_cons]
        change _ = max (a : WithBot K) (max (max (u (t.1, t.2.1)) (w (t.2.1, t.2.2))) _)
        rw [← here t (List.mem_cons_self ..), WithBot.coe_max, max_assoc]
  cases answers with
  | nil => rfl
  | cons t l =>
      rw [Collector.result_reduced (plus := max) fine fun _ _ => rfl]
      refine congrArg Except.ok ?_
      refine (all l (value t) fun t' member => facts t' (List.mem_cons_of_mem _ member)).trans ?_
      rw [List.map_cons, List.sum_cons, facts t (List.mem_cons_self ..)]
      rfl

end Greatest

/-! ## Controls -/

namespace Controls

/-- `n` facts, all with the key 0. -/
def left (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i, 0)

/-- `n` facts, all with the key 0. -/
def right (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (0, i)

/-- **If all facts have one key**, there are as many answers as the product of the lengths. The two passes
go through `n + m` facts. -/
theorem one_key (n m : ℕ) : (join (left n) (right m)).length = n * m := by
  have all : (right m).filter (fun s => s.1 = 0) = right m :=
    List.filter_eq_self.mpr fun s member => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
      simp
  have each : ∀ l : List ℕ, (join (l.map fun i => (i, 0)) (right m)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp [join]
    | cons i l ih =>
        simp only [join, List.map_cons, List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons] at ih ⊢
        rw [ih, all, right, List.length_map, List.length_range]
        ring
  simpa [left] using each (List.range n)

/-- The numbers of a table in which one fact has none. -/
def table : List (ℕ × Option ℕ) := [(1, some 5), (2, none)]

/-- The number of an answer. -/
def numberOf (t : ℕ × ℕ × Option ℕ) : Except String ℕ := t.2.2.elim (.error "no number") .ok

/-- **A fact without a partner gives no answer.** The sum over the join is 5. Who puts together the values
of all facts first finds an error that the search never comes to. So an error in a fact is an error only
if the fact has a partner. -/
theorem no_partner :
    (Collector.summed numberOf (fun a b => .ok (a + b)) 0).result (join [(0, 1)] table) =
        .ok (some 5) ∧
      (Collector.summed (fun s : ℕ × Option ℕ => numberOf (0, s)) (fun a b => .ok (a + b)) 0).result
        table = .error "no number" := ⟨rfl, rfl⟩

end Controls

end Mettapedia.Algebra.Collections.FoldsOverJoins

/-! ## Axioms -/

section Axioms

open Mettapedia.Algebra.Collections.FoldsOverJoins

#print axioms foldJoin_eq
#print axioms foldJoin_keys
#print axioms foldJoin_idempotent
#print axioms summed_join
#print axioms counted_join
#print axioms greatest_join
#print axioms Controls.one_key
#print axioms Controls.no_partner

end Axioms
