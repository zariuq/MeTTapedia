module

public import Mettapedia.Validation.Lean.PeTTa.End

/-!
# Scopes as finite partial maps

A free variable has a level and an identity in the term table. A
scope lists its entries in descending level order. Two scopes may
be combined exactly when they agree at every common level.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


namespace Scope

structure Free where
  level : Nat
  id : Nat
  deriving DecidableEq

abbrev Context := List Free

def Ordered (s : Context) := s.Pairwise (fun a b => b.level < a.level)
def Compatible (s t : Context) :=
  ∀ x ∈ s, ∀ y ∈ t, x.level = y.level → x.id = y.id

def join : Context → Context → Option Context
  | [], t => some t
  | s, [] => some s
  | a :: s, b :: t =>
    if a.level < b.level then (join (a :: s) t).map (b :: ·)
    else if b.level < a.level then (join s (b :: t)).map (a :: ·)
    else if a.id = b.id then (join s t).map (a :: ·)
    else none
termination_by s t => s.length + t.length

variable {s t u : Context} {a b : Free}

@[simp] theorem ordered_cons : Ordered (a :: s) ↔
    (∀ x ∈ s, x.level < a.level) ∧ Ordered s := List.pairwise_cons

theorem Ordered.agree (ok : Ordered s) : Compatible s s := by
  induction s with
  | nil => simp [Compatible]
  | cons a s ih =>
    obtain ⟨less,tail⟩ := ordered_cons.mp ok
    intro x left y right same
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (Nat.ne_of_lt (less _ r) same.symm).elim
    · exact (Nat.ne_of_lt (less _ l) same).elim
    · exact ih tail _ l _ r same

theorem join_self (s : Context) : join s s = some s := by
  induction s with
  | nil => rw [join]
  | cons => rw [join]; simp_all

structure Union (s t u : Context) : Prop where
  ordered : Ordered u
  mem : ∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ t

theorem Ordered.below (h : Ordered (a :: s)) (lt : a.level < b.level) :
    ∀ x ∈ a :: s, x.level < b.level := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact lt
  · exact Nat.lt_trans ((ordered_cons.mp h).1 _ earlier) lt

theorem join_union (left : Ordered s) (right : Ordered t) (result : join s t = some u) :
    Union s t u := by
  induction s,t using join.induct generalizing u with
  | case1 => rw [join] at result; cases result; exact ⟨right,by simp⟩
  | case2 s nonempty =>
    cases s with
    | nil => contradiction
    | cons => rw [join] at result; cases result; exact ⟨left,by simp⟩; exact nonempty
  | case3 a s b t lt ih =>
    rw [join, ite_eq_left lt] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    obtain ⟨lower,next⟩ := ordered_cons.mp right
    obtain ⟨ordered,mem⟩ := ih left next recurs
    refine ⟨ordered_cons.mpr ⟨?_,ordered⟩,fun x => ?_⟩
    · intro x found
      exact ((mem x).mp found).elim (left.below lt x) (lower x)
    · simp only [List.mem_cons,mem]; tauto
  | case4 a s b t nlt lt ih =>
    rw [join, ite_eq_right nlt, ite_eq_left lt] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    obtain ⟨lower,next⟩ := ordered_cons.mp left
    obtain ⟨ordered,mem⟩ := ih next right recurs
    refine ⟨ordered_cons.mpr ⟨?_,ordered⟩,fun x => ?_⟩
    · intro x found
      exact ((mem x).mp found).elim (lower x) (right.below lt x)
    · simp only [List.mem_cons,mem]; tauto
  | case5 a s b t nlt ngt same ih =>
    rw [join, ite_eq_right nlt, ite_eq_right ngt, ite_eq_left same] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    have eq : a = b := by cases a; cases b; simp_all; omega
    subst b
    obtain ⟨lo,ls⟩ := ordered_cons.mp left
    obtain ⟨ro,rs⟩ := ordered_cons.mp right
    obtain ⟨ordered,mem⟩ := ih ls rs recurs
    refine ⟨ordered_cons.mpr ⟨?_,ordered⟩,fun x => ?_⟩
    · intro x found
      exact ((mem x).mp found).elim (lo x) (ro x)
    · simp only [List.mem_cons,mem]; tauto
  | case6 a s b t nlt ngt diff =>
    rw [join, ite_eq_right nlt, ite_eq_right ngt, ite_eq_right diff] at result
    contradiction

theorem Compatible.exists_join (ok : Compatible s t) : ∃ u, join s t = some u := by
  induction s,t using join.induct with
  | case1 => rw [join]; exact ⟨_,rfl⟩
  | case2 s nonempty => cases s with
    | nil => contradiction
    | cons => rw [join]; exact ⟨_,rfl⟩; exact nonempty
  | case3 a s b t lt ih =>
    obtain ⟨_,eq⟩ := ih fun x hx y hy => ok x hx y (List.mem_cons_of_mem _ hy)
    rw [join,ite_eq_left lt,eq]; exact ⟨_,rfl⟩
  | case4 a s b t nlt lt ih =>
    obtain ⟨_,eq⟩ := ih fun x hx y hy => ok x (List.mem_cons_of_mem _ hx) y hy
    rw [join,ite_eq_right nlt,ite_eq_left lt,eq]; exact ⟨_,rfl⟩
  | case5 a s b t nlt ngt same ih =>
    obtain ⟨_,eq⟩ := ih fun x hx y hy =>
      ok x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [join,ite_eq_right nlt,ite_eq_right ngt,ite_eq_left same,eq]; exact ⟨_,rfl⟩
  | case6 a s b t nlt ngt diff =>
    exact (diff (ok a List.mem_cons_self b List.mem_cons_self (by omega))).elim

theorem join_iff (left : Ordered s) (right : Ordered t) :
    (∃ u, join s t = some u) ↔ Compatible s t := by
  refine ⟨?_,Compatible.exists_join⟩
  rintro ⟨u,h⟩
  obtain ⟨ou,mem⟩ := join_union left right h
  exact fun x hx y hy => ou.agree x ((mem x).mpr (.inl hx)) y ((mem y).mpr (.inr hy))

theorem Ordered.unique (left : Ordered s) (right : Ordered t)
    (same : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons a t => exact absurd ((same a).mpr List.mem_cons_self) (by simp)
  | cons a s ih =>
    cases t with
    | nil => exact absurd ((same a).mp List.mem_cons_self) (by simp)
    | cons b t =>
      obtain ⟨ls,os⟩ := ordered_cons.mp left
      obtain ⟨lt,ot⟩ := ordered_cons.mp right
      have eq : a = b := by
        by_contra diff
        have ha := (List.mem_cons.mp ((same a).mp List.mem_cons_self)).resolve_left diff
        have hb := (List.mem_cons.mp ((same b).mpr List.mem_cons_self)).resolve_left (Ne.symm diff)
        exact (Nat.lt_asymm (lt a ha) (ls b hb))
      subst b
      congr 1
      apply ih os ot
      intro x
      by_cases hx : x = a
      · subst x
        exact iff_of_false (fun h => (Nat.lt_irrefl _ (ls a h))) (fun h => (Nat.lt_irrefl _ (lt a h)))
      · simpa [hx] using same x

theorem within_iff (left : Ordered s) (right : Ordered t) :
    join s t = some t ↔ s ⊆ t := by
  constructor
  · intro j x mem
    exact ((join_union left right j).mem x).mpr (.inl mem)
  · intro h
    obtain ⟨u,eq⟩ := Compatible.exists_join (s := s) (t := t) fun x hx => right.agree x (h hx)
    have joined := join_union left right eq
    have same := joined.ordered.unique right fun x =>
      (joined.mem x).trans ⟨fun m => m.elim (fun a => h a) id,Or.inr⟩
    exact same ▸ eq

end Scope

end Mettapedia.Validation.Lean.PeTTa
