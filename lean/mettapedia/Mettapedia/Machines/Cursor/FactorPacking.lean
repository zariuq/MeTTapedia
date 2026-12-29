module

public import Mettapedia.Machines.Cursor.FactorIntersection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Keeping one copy per occurrence without an occurrence column

A representation may forget any part of a row outside the retained
columns. The map need not be injective. The resulting factor must hold
a permutation of the mapped list, so equal keys can be sorted in either
order but cannot be coalesced. A factor read by no coordinate contributes
only its length, even when it occurs between other factors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FactorIntersection

open Mettapedia.GSLT.Dynamics.RelationalCardinality

variable {R S A : Type}

/-- Retaining fewer columns can identify rows. It cannot identify their
occurrences. -/
def Packed (f : R → S) (input : List (List R)) (output : List (List S)) :=
  List.Forall₂ (fun xs ys => (xs.map f).Perm ys) input output

variable {f : R → S} {input : List (List R)} {output : List (List S)}

theorem Packed.weight (ok : Packed f input output) :
    leafMultiplicity input = leafMultiplicity output := by
  induction ok with
  | nil => rfl
  | cons perm _ ih =>
    rw [leafMultiplicity,List.map_cons,List.prod_cons,
        leafMultiplicity,List.map_cons,List.prod_cons,← perm.length_eq,List.length_map]
    exact congrArg (_ * ·) ih

theorem Packed.narrow (ok : Packed f input output) (p : S → Bool) :
    Packed f (input.map (List.filter (p ∘ f))) (output.map (List.filter p)) := by
  induction ok with
  | nil => exact List.Forall₂.nil
  | cons perm _ ih =>
    exact List.Forall₂.cons (by simpa only [List.filter_map] using perm.filter p) ih

theorem Packed.exists_iff (ok : Packed f input output) (p : S → Prop) :
    (∃ x ∈ input.flatten, p (f x)) ↔ ∃ y ∈ output.flatten, p y := by
  induction ok with
  | nil => simp
  | @cons a b xs ys perm _ ih =>
    have step : (∃ x ∈ a, p (f x)) ↔ ∃ y ∈ b, p y := by
      simp [← perm.mem_iff]
    simp only [List.flatten_cons,List.mem_append,or_and_right,exists_or,ih,step]

theorem Packed.every_iff (ok : Packed f input output) (p : S → Prop) :
    (∀ leg ∈ input, ∃ x ∈ leg, p (f x)) ↔ ∀ leg ∈ output, ∃ y ∈ leg, p y := by
  induction ok with
  | nil => simp
  | @cons a b xs ys perm _ ih =>
    have step : (∃ x ∈ a, p (f x)) ↔ ∃ y ∈ b, p y := by
      simp [← perm.mem_iff]
    simp only [List.forall_mem_cons,ih,step]

variable [DecidableEq A]

theorem mem_domain (c : Key R A) (rows : List (List R)) (v : A) :
    v ∈ domain c rows ↔ (∃ x ∈ rows.flatten, c x = some v) ∧
      ∀ leg ∈ rows, ∃ y ∈ leg, permits c v y := by
  simp only [domain,Finset.mem_filter,List.mem_toFinset,List.mem_filterMap,List.all_eq_true,List.any_eq_true]

theorem Packed.same_domain (ok : Packed f input output) (c : Key S A) :
    domain (c ∘ f) input = domain c output := by
  ext v
  rw [mem_domain,mem_domain]
  exact and_congr (ok.exists_iff fun y => c y = some v)
    (ok.every_iff fun y => permits c v y)

theorem Packed.count_eq (ok : Packed f input output) (cs : List (Key S A)) :
    count (cs.map (· ∘ f)) input = count cs output := by
  induction cs generalizing input output with
  | nil => exact ok.weight
  | cons c cs ih =>
    rw [List.map_cons,count,count,ok.same_domain]
    exact Finset.sum_congr rfl fun v _ => ih (ok.narrow (permits c v))

theorem domain_insert {leg : List R} {c : Key R A} (before after : List (List R))
    (omitted : ∀ r ∈ leg, c r = none) (populated : leg ≠ []) :
    domain c (before ++ leg :: after) = domain c (before ++ after) := by
  ext v
  have never : ¬∃ r ∈ leg, c r = some v := by
    rintro ⟨r,h,ok⟩
    rw [omitted r h] at ok
    contradiction
  have available : ∃ r ∈ leg, permits c v r := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ populated
    exact ⟨a,ha,by simp [permits,omitted a ha]⟩
  rw [mem_domain,mem_domain]
  apply and_congr
  · simp only [List.flatten_append,List.flatten_cons,List.mem_append,or_and_right,
      exists_or,never,false_or]
  · simp only [List.forall_mem_append,List.forall_mem_cons,available,true_and]

theorem empty_leg (cs : List (Key R A)) (before after : List (List R)) :
    count cs (before ++ [] :: after) = 0 := by
  cases cs with
  | nil => simp [count,leafMultiplicity]
  | cons c cs =>
    have empty : domain c (before ++ [] :: after) = ∅ := by
      ext v
      simp only [mem_domain,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
        false_and,exists_false,and_false,Finset.notMem_empty]
    rw [count,empty,Finset.sum_empty]

theorem scalar (cs : List (Key R A)) (before after : List (List R)) (leg : List R)
    (omitted : ∀ c ∈ cs, ∀ r ∈ leg, c r = none) :
    count cs (before ++ leg :: after) = leg.length * count cs (before ++ after) := by
  by_cases empty : leg = []
  · subst leg
    rw [empty_leg]; simp
  induction cs generalizing before after with
  | nil => simp [count,leafMultiplicity,Nat.mul_left_comm]
  | cons c cs ih =>
    have missing := omitted c (by simp)
    rw [count,count,domain_insert _ _ missing empty,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have unchanged : leg.filter (permits c v) = leg :=
      List.filter_eq_self.mpr fun x hx => by simp [permits,missing x hx]
    rw [List.map_append,List.map_cons,unchanged,List.map_append]
    exact ih _ _ (fun d hd => omitted d (List.mem_cons_of_mem _ hd))

namespace PackingControls

/-- The order and ticket numbers change together. Two occurrences of
seven must still be represented twice. -/
theorem forget_ticket :
    Packed Prod.snd [[(11,7),(12,9),(13,7)]] [[9,7,7]] := by
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  exact List.Perm.swap _ _ _

theorem copies_matter :
    count [some] [[9,7,7],[7,7]] = 4 ∧
    count [some] [[9,7],[7]] = 1 := by decide

theorem missing_coordinate :
    count [id] [[some 3,some 3],[none,none,none],[some 3,some 7]] = 6 := by decide

end PackingControls

end Mettapedia.Machines.Cursor.FactorIntersection
