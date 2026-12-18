module

public import Mettapedia.GSLT.Core.RankedGivenClause

/-!
# An executable reference for tied priority queues

The key order on occurrences need not be antisymmetric. Merge sort
and structural insertion sort agree even on the order of tied jobs.
This lets finite traces reduce in the kernel without replacing the
efficient executable sort or identifying different occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Timed

open Mettapedia.GSLT.Core.WeightedOccurrenceControl

variable {N B : Type*} [LinearOrder B] (f : N → B)

def place (a : N) : List N → List N
  | [] => [a]
  | b::t => if f a ≤ f b then a::b::t else b :: place a t

def arrange : List N → List N
  | [] => []
  | a::t => place f a (arrange t)

private theorem insert_between (a : N) (l r : List N)
    (left : ∀ b ∈ l, ¬ f a ≤ f b) (right : ∀ b ∈ r, f a ≤ f b) :
    place f a (l ++ r) = l ++ a :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [place,right b List.mem_cons_self]
  | cons b l ih =>
    simp only [List.cons_append,place,ite_eq_right (left b List.mem_cons_self)]
    exact congrArg (b :: ·) (ih (fun c m => left c (List.mem_cons_of_mem _ m)))

theorem stable_by_key (l : List N) :
    l.mergeSort (fun a b => decide (f a ≤ f b)) =
      arrange f l := by
  let le := fun a b => decide (f a ≤ f b)
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total ..
  induction l with
  | nil => simp [arrange]
  | cons a t ih =>
    obtain ⟨l,r,whole,tail,before⟩ := List.mergeSort_cons trans total a t
    have sorted := List.pairwise_mergeSort trans total (a::t)
    rw [whole] at sorted
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    rw [arrange,← ih,tail,whole]
    symm
    apply insert_between
    · simpa only [le,Bool.not_eq_true',decide_eq_false_iff_not] using before
    simpa only [le,decide_eq_true_eq] using after

def structuralPriority : QueueDiscipline N where
  integrate old fresh := arrange f (old ++ fresh)
  integrate_complete _ _ := by rw [← stable_by_key]; exact List.mergeSort_perm ..

theorem sorted_eq : sorted f = structuralPriority f := by
  unfold sorted structuralPriority
  congr 1
  funext old new
  exact stable_by_key f _

end Mettapedia.GSLT.Core.GivenClauseLoop.Timed
