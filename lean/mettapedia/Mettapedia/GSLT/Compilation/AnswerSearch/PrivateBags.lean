module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Relation

/-!
# One firing at a time or all independent firings in a private bag

An obligation already contains its continuation, including any binding
environment. It opens to a fixed bag of obligations and replies. Each
copy fires separately. The arguments below use no finiteness hypothesis
on the entire computation.

The first observer may take any delivered reply and abandon its scope.
The collection observer must wait for all obligations. These are bag
observations with nondeterministic delivery. They do not license a
change in the first answer of an ordered stream.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags

open Multiset

variable {J A : Type}

abbrev Bag (J A : Type) := Multiset (Sum J A)
abbrev Task (J A : Type) := J → Bag J A

def pack (xs : Multiset A) : Bag J A := xs.map Sum.inr

def quiet (s : Bag J A) := ∀ j, Sum.inl j ∉ s

variable (f : Task J A)

inductive One : Bag J A → Bag J A → Prop
  | openJob (j : J) (rest : Bag J A) : One (Sum.inl j ::ₘ rest) (f j + rest)

abbrev Steps := Relation.ReflTransGen (One f)

def every (s : Bag J A) : Bag J A :=
  s.bind fun item => match item with
    | .inl j => f j
    | .inr a => {.inr a}

def rounds : Nat → Bag J A → Bag J A
  | 0, s => s
  | n+1, s => rounds n (every f s)

theorem rounds_add (n : Nat) (s t : Bag J A) :
    rounds f n (s+t) = rounds f n s + rounds f n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [rounds,rounds,rounds,show every f (s+t) = every f s + every f t from add_bind _ _ _,ih]

theorem fixed {s : Bag J A} (done : quiet s) : every f s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [every]
  | cons item rest ih =>
    have h := ih (fun j mem => done j (mem_cons_of_mem mem))
    cases item with
    | inl j => exact (done j (mem_cons_self ..)).elim
    | inr a =>
      unfold every at h ⊢
      rw [cons_bind,h]
      exact singleton_add _ _

theorem advance (n : Nat) (s : Bag J A) :
    rounds f (n+1) s = every f (rounds f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (every f s)

theorem freezes {s : Bag J A} {n : Nat} (done : quiet (rounds f n s)) (k : Nat) :
    rounds f (n+k) s = rounds f n s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,advance,ih,fixed _ done]

theorem One.frame {s t : Bag J A} (step : One f s t) (u : Bag J A) :
    One f (s+u) (t+u) := by
  cases step
  rw [cons_add,add_assoc]
  exact .openJob _ _

theorem frame {s t : Bag J A} (steps : Steps f s t) (u : Bag J A) :
    Steps f (s+u) (t+u) := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.frame f u)

theorem one_round (s : Bag J A) : Steps f s (every f s) := by
  induction s using Multiset.induction_on with
  | empty => simp only [every,zero_bind]; exact .refl
  | cons item rest ih =>
    have tail (u : Bag J A) : Steps f (u+rest) (u+every f rest) := by
      simpa only [add_comm _ u] using frame f ih u
    rw [every,cons_bind]
    cases item with
    | inl j => exact .head (.openJob j rest) (tail (f j))
    | inr a =>
      rw [← singleton_add]
      exact tail _

theorem serial (n : Nat) (s : Bag J A) : Steps f s (rounds f n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih => exact (one_round f s).trans (ih _)

theorem retains {a : A} {s : Bag J A} (mem : Sum.inr a ∈ s) :
    Sum.inr a ∈ every f s := by
  apply mem_bind.mpr
  exact ⟨_,mem,mem_singleton_self _⟩

theorem One.before {s t : Bag J A} {n : Nat} (step : One f s t) :
    (∀ a, Sum.inr a ∈ rounds f n t → Sum.inr a ∈ rounds f (n+1) s) ∧
    (quiet (rounds f n t) → rounds f (n+1) s = rounds f n t) := by
  cases step with
  | openJob j rest =>
    have eq : rounds f (n+1) (Sum.inl j ::ₘ rest) =
        rounds f n (f j) + every f (rounds f n rest) := by
      rw [rounds,every,cons_bind,rounds_add,← advance]
      rfl
    rw [eq,rounds_add]
    constructor
    · intro a h
      rw [mem_add] at h ⊢
      exact h.imp_right (retains f)
    · intro h
      have stable : quiet (rounds f n rest) := fun j mem =>
        h j (mem_add.mpr (.inr mem))
      rw [fixed _ stable]

/-- Every finite run that exposes a reply has a parallel witness.
There can still be an infinite run beside it. -/
theorem first_iff (s : Bag J A) (a : A) :
    (∃ t, Steps f s t ∧ Sum.inr a ∈ t) ↔
      ∃ n, Sum.inr a ∈ rounds f n s := by
  refine ⟨?_,fun ⟨n,h⟩ => ⟨_,serial f n s,h⟩⟩
  rintro ⟨t,path,hit⟩
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,hit⟩
  | head step _ ih =>
    obtain ⟨n,here⟩ := ih
    exact ⟨n+1,(step.before f).1 a here⟩

theorem collect_iff (s t : Bag J A) (done : quiet t) :
    Steps f s t ↔ ∃ n, rounds f n s = t := by
  refine ⟨?_,fun ⟨n,eq⟩ => eq ▸ serial f n s⟩
  intro path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,rfl⟩
  | head step _ ih =>
    obtain ⟨n,eq⟩ := ih
    exact ⟨n+1,((step.before f).2 (eq.symm ▸ done)).trans eq⟩

theorem unique {s t u : Bag J A} (left : Steps f s t) (right : Steps f s u)
    (last : quiet t) (other : quiet u) : t = u := by
  obtain ⟨n,rfl⟩ := (collect_iff f s t last).mp left
  obtain ⟨m,rfl⟩ := (collect_iff f s u other).mp right
  exact (freezes f last m).symm.trans (by rw [Nat.add_comm,freezes _ other])

end Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags
