module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup

/-!
# When a stack may stand for computations that are kept

A goal that was handed over is resumed once for each of its answers, and in the order of a stack: the one that
answered last is asked first, and what has been passed is gone. A computation that a program keeps as a value
is something else. It may be resumed several times, in any order, and what it holds may be revised.

They are not the same. This module says exactly when the stack may serve in place of the kept computations:

* **`stack_serves_iff`**: a program that uses only computations which it has kept is served by the stack
  exactly if it uses them in the order of a stack (`InStackOrder`): each is resumed at most once, and when an
  older one is resumed or revised, no newer one is used afterwards.
* `Controls`: a program of that kind, and three others: one that resumes a computation twice, one that resumes
  an older one and then a newer one, and one that revises an older one and then uses a newer one. The stack
  refuses each of them; it does not give a wrong one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

variable {Y : Type*}

/-- What a program does with the computations that it keeps. They are numbered in the order in which they were
kept. -/
inductive Use (Y : Type*) where
  /-- Keep a computation. -/
  | keep (y : Y)
  /-- Resume the one with this number, from where it was kept. -/
  | resume (i : ℕ)
  /-- Revise it. -/
  | revise (i : ℕ) (y : Y)

/-- **They are kept**: what each resumption gets. -/
def fromStore : List Y → List (Use Y) → List (Option Y)
  | _, [] => []
  | kept, .keep y :: uses => fromStore (kept ++ [y]) uses
  | kept, .resume i :: uses => kept[i]? :: fromStore kept uses
  | kept, .revise i y :: uses => fromStore (kept.set i y) uses

/-- Go back on the stack to the one with this number. What is newer is passed, and gone. -/
def goBackTo (i : ℕ) (stack : List (ℕ × Y)) : List (ℕ × Y) := stack.dropWhile fun p => i < p.1

/-- **They are on a stack**, the newest first, each with its number. `n` have been kept so far. -/
def fromStack : ℕ → List (ℕ × Y) → List (Use Y) → List (Option Y)
  | _, _, [] => []
  | n, stack, .keep y :: uses => fromStack (n + 1) ((n, y) :: stack) uses
  | n, stack, .resume i :: uses =>
      match goBackTo i stack with
      | (j, y) :: older =>
          if j = i then some y :: fromStack n older uses else none :: fromStack n ((j, y) :: older) uses
      | [] => none :: fromStack n [] uses
  | n, stack, .revise i y :: uses =>
      match goBackTo i stack with
      | (j, y') :: older => fromStack n ((j, if j = i then y else y') :: older) uses
      | [] => fromStack n [] uses

/-- **The program uses them in the order of a stack.** `n` have been kept so far, and `there` are those that may
still be used. -/
def InStackOrder : ℕ → List ℕ → List (Use Y) → Prop
  | _, _, [] => True
  | n, there, .keep _ :: uses => InStackOrder (n + 1) (n :: there) uses
  | n, there, .resume i :: uses => i ∈ there ∧ InStackOrder n (there.filter (· < i)) uses
  | n, there, .revise i _ :: uses => InStackOrder n (there.filter (· ≤ i)) uses

/-- The stack and the store hold the same for those that are still there. -/
structure Holds (n : ℕ) (stack : List (ℕ × Y)) (kept : List Y) : Prop where
  count : kept.length = n
  newest_first : (stack.map Prod.fst).Pairwise (· > ·)
  same : ∀ p ∈ stack, kept[p.1]? = some p.2

theorem goBackTo_eq (i : ℕ) {stack : List (ℕ × Y)} (sorted : (stack.map Prod.fst).Pairwise (· > ·)) :
    goBackTo i stack = stack.filter fun p => p.1 ≤ i := by
  induction stack with
  | nil => rfl
  | cons p stack ih =>
      obtain ⟨below, rest⟩ := List.pairwise_cons.mp sorted
      by_cases newer : i < p.1
      · rw [goBackTo, List.dropWhile_cons_of_pos (by simpa using newer),
          List.filter_cons_of_neg (by simpa using newer)]
        exact ih rest
      · have here : p.1 ≤ i := by omega
        rw [goBackTo, List.dropWhile_cons_of_neg (by simpa using here),
          List.filter_cons_of_pos (by simpa using here)]
        refine congrArg (p :: ·) (List.filter_eq_self.mpr fun q inside => ?_).symm
        have := below q.1 (List.mem_map_of_mem inside)
        simp only [decide_eq_true_eq]
        omega

theorem Holds.goBack {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y} (holds : Holds n stack kept) (i : ℕ) :
    Holds n (goBackTo i stack) kept := by
  rw [goBackTo_eq i holds.newest_first]
  exact ⟨holds.count, holds.newest_first.sublist ((List.filter_sublist (l := stack)).map _),
    fun p inside => holds.same p (List.mem_of_mem_filter inside)⟩

theorem Holds.less {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y} (holds : Holds n stack kept)
    {p : ℕ × Y} (inside : p ∈ stack) : p.1 < n :=
  holds.count ▸ (List.getElem?_eq_some_iff.mp (holds.same p inside)).1

/-- What is on the stack after going back, if the one with the number `i` is there. -/
theorem goBackTo_of_mem {i : ℕ} {stack : List (ℕ × Y)} (sorted : (stack.map Prod.fst).Pairwise (· > ·))
    (there : i ∈ stack.map Prod.fst) :
    ∃ y, goBackTo i stack = (i, y) :: stack.filter fun p => p.1 < i := by
  induction stack with
  | nil => cases there
  | cons p stack ih =>
      obtain ⟨below, rest⟩ := List.pairwise_cons.mp sorted
      rcases List.mem_cons.mp there with rfl | there
      · refine ⟨p.2, ?_⟩
        rw [goBackTo, List.dropWhile_cons_of_neg (by simp), List.filter_cons_of_neg (by simp)]
        refine congrArg (p :: ·) (List.filter_eq_self.mpr fun q inside => ?_).symm
        simpa using below q.1 (List.mem_map_of_mem inside)
      · have less := below i there
        obtain ⟨y, back⟩ := ih rest there
        refine ⟨y, ?_⟩
        rw [goBackTo, List.dropWhile_cons_of_pos (by simpa using less),
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
        exact back

theorem Holds.keep {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y} (holds : Holds n stack kept) (y : Y) :
    Holds (n + 1) ((n, y) :: stack) (kept ++ [y]) where
  count := by simp [holds.count]
  newest_first := List.pairwise_cons.mpr ⟨fun i inside => by
    obtain ⟨p, there, rfl⟩ := List.mem_map.mp inside
    exact holds.less there, holds.newest_first⟩
  same p inside := by
    rcases List.mem_cons.mp inside with rfl | inside
    · simp [← holds.count]
    · rw [List.getElem?_append_left (holds.count ▸ holds.less inside)]
      exact holds.same p inside

theorem Holds.fewer {n : ℕ} {stack stack' : List (ℕ × Y)} {kept : List Y} (holds : Holds n stack kept)
    (less : List.Sublist stack' stack) : Holds n stack' kept :=
  ⟨holds.count, holds.newest_first.sublist (less.map _), fun p inside => holds.same p (less.subset inside)⟩

/-- The stack after a revision. -/
def revised (i : ℕ) (y : Y) (stack : List (ℕ × Y)) : List (ℕ × Y) :=
  match goBackTo i stack with
  | (j, y') :: older => (j, if j = i then y else y') :: older
  | [] => []

theorem fromStack_revise (n i : ℕ) (y : Y) (stack : List (ℕ × Y)) (uses : List (Use Y)) :
    fromStack n stack (.revise i y :: uses) = fromStack n (revised i y stack) uses := by
  simp only [fromStack, revised]
  cases goBackTo i stack <;> rfl

theorem Holds.revise {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y} (holds : Holds n stack kept) (i : ℕ)
    (y : Y) : Holds n (revised i y stack) (kept.set i y) ∧
      (revised i y stack).map Prod.fst = (stack.map Prod.fst).filter (· ≤ i) := by
  have back := holds.goBack i
  have numbers : (goBackTo i stack).map Prod.fst = (stack.map Prod.fst).filter (· ≤ i) := by
    rw [goBackTo_eq i holds.newest_first, List.filter_map]
    rfl
  have small : ∀ p ∈ goBackTo i stack, p.1 ≤ i := fun p inside => by
    rw [goBackTo_eq i holds.newest_first] at inside
    simpa using List.of_mem_filter inside
  rw [← numbers]
  unfold revised
  generalize goBackTo i stack = l at back small
  cases l with
  | nil => exact ⟨⟨by simp [holds.count], List.Pairwise.nil, fun _ inside => nomatch inside⟩, rfl⟩
  | cons p older =>
      obtain ⟨j, y'⟩ := p
      obtain ⟨below, -⟩ := List.pairwise_cons.mp back.newest_first
      refine ⟨⟨by simp [holds.count], back.newest_first, fun p inside => ?_⟩, rfl⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · have here := back.same (j, y') (List.mem_cons_self ..)
        by_cases same : j = i
        · subst same
          have inBounds := back.less (List.mem_cons_self ..)
          simp [List.getElem?_set_self (holds.count ▸ inBounds)]
        · simpa [same, List.getElem?_set_ne (Ne.symm same)] using here
      · have less := below p.1 (List.mem_map_of_mem inside)
        have le := small _ (List.mem_cons_self ..)
        dsimp only at less le
        rw [List.getElem?_set_ne (by omega)]
        exact back.same p (List.mem_cons_of_mem _ inside)

/-- **The stack serves in place of the kept computations exactly if they are used in the order of a stack.** -/
theorem stack_serves {uses : List (Use Y)} {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y}
    (holds : Holds n stack kept) (known : ∀ y ∈ fromStore kept uses, y ≠ none) :
    fromStack n stack uses = fromStore kept uses ↔ InStackOrder n (stack.map Prod.fst) uses := by
  induction uses generalizing n stack kept with
  | nil => simp [fromStack, fromStore, InStackOrder]
  | cons use uses ih =>
      cases use with
      | keep y => exact ih (holds.keep y) known
      | revise i y =>
          obtain ⟨holds', numbers⟩ := holds.revise i y
          rw [fromStack_revise]
          change _ ↔ InStackOrder n ((stack.map Prod.fst).filter (· ≤ i)) uses
          rw [← numbers]
          exact ih holds' known
      | resume i =>
          have there : kept[i]? ≠ none := known _ (List.mem_cons_self ..)
          have rest : ∀ y ∈ fromStore kept uses, y ≠ none := fun y inside =>
            known y (List.mem_cons_of_mem _ inside)
          by_cases inside : i ∈ stack.map Prod.fst
          · obtain ⟨y, back⟩ := goBackTo_of_mem holds.newest_first inside
            have here := (holds.goBack i).same (i, y) (back ▸ List.mem_cons_self ..)
            have older := holds.fewer (List.filter_sublist (l := stack) (p := fun p => p.1 < i))
            have numbers : (stack.filter fun p => p.1 < i).map Prod.fst =
                (stack.map Prod.fst).filter (· < i) := by
              rw [List.filter_map]
              rfl
            simp only [fromStack, back, ite_true, fromStore, InStackOrder, inside, true_and]
            rw [here, ← numbers]
            exact ⟨fun same => (ih older rest).mp (List.cons.inj same).2,
              fun order => congrArg _ ((ih older rest).mpr order)⟩
          · refine iff_of_false (fun same => there ?_) fun order => inside order.1
            simp only [fromStack, fromStore] at same
            cases back : goBackTo i stack with
            | nil =>
                rw [back] at same
                exact (List.cons.inj same).1.symm
            | cons p older =>
                rw [back] at same
                have other : p.1 ≠ i := by
                  rintro rfl
                  refine inside (List.mem_map_of_mem (a := p) ?_)
                  have : p ∈ goBackTo p.1 stack := back ▸ List.mem_cons_self ..
                  exact (List.dropWhile_sublist _).subset this
                simp only [other, ite_false] at same
                exact (List.cons.inj same).1.symm

/-- **The exact condition**, for a program that uses only computations which it has kept. -/
theorem stack_serves_iff (uses : List (Use Y)) (known : ∀ y ∈ fromStore [] uses, y ≠ none) :
    fromStack 0 [] uses = fromStore [] uses ↔ InStackOrder 0 [] uses :=
  stack_serves ⟨rfl, List.Pairwise.nil, fun _ inside => nomatch inside⟩ known

/-- **The stack never gives a wrong one.** Whatever the program does, a resumption gets what was kept under
this number, or nothing. For this the number has to be looked at: the one on top need not be the one that was
meant. -/
theorem stack_refuses (uses : List (Use Y)) {n : ℕ} {stack : List (ℕ × Y)} {kept : List Y}
    (holds : Holds n stack kept) :
    List.Forall₂ (fun got meant => got = none ∨ got = meant) (fromStack n stack uses)
      (fromStore kept uses) := by
  induction uses generalizing n stack kept with
  | nil => exact .nil
  | cons use uses ih =>
      cases use with
      | keep y => exact ih (holds.keep y)
      | revise i y => rw [fromStack_revise]; exact ih (holds.revise i y).1
      | resume i =>
          have back := holds.goBack i
          simp only [fromStack, fromStore]
          generalize goBackTo i stack = l at back
          cases l with
          | nil => exact .cons (.inl rfl) (ih back)
          | cons p older =>
              dsimp only
              split
              · next same =>
                  exact .cons (.inr (same ▸ (back.same p (List.mem_cons_self ..)).symm))
                    (ih (back.fewer (List.sublist_cons_self ..)))
              · exact .cons (.inl rfl) (ih back)

namespace KeptComputations.Controls

/-- Two are kept, the newer one is resumed, another one is kept and resumed, and then the oldest one. The
stack serves. -/
theorem in_order :
    let uses := [Use.keep 10, .keep 11, .resume 1, .keep 12, .resume 2, .resume 0]
    fromStore [] uses = [some 11, some 12, some 10] ∧ fromStack 0 [] uses = fromStore [] uses := by
  decide

/-- One is resumed twice, as a program does that tries two ways to go on from the same point. -/
theorem resumed_twice :
    let uses := [Use.keep 10, .resume 0, .resume 0]
    fromStore [] uses = [some 10, some 10] ∧ fromStack 0 [] uses = [some 10, none] := by
  decide

/-- The older one is resumed first, and then the newer one, as in a fair search. -/
theorem out_of_order :
    let uses := [Use.keep 10, .keep 11, .resume 0, .resume 1]
    fromStore [] uses = [some 10, some 11] ∧ fromStack 0 [] uses = [some 10, none] := by
  decide

/-- The older one is revised, and then the newer one is resumed. -/
theorem revised_behind :
    let uses := [Use.keep 10, .keep 11, .revise 0 20, .resume 1, .resume 0]
    fromStore [] uses = [some 11, some 20] ∧ fromStack 0 [] uses = [none, some 20] := by
  decide

end KeptComputations.Controls

end Mettapedia.Machines.MixedExecution
