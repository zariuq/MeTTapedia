module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags
public import Mettapedia.Machines.Cursor.ScopeCommits

/-!
# Closing an answer scope

A reply continuation is a function. Invoking it replaces the entire
scope. Collection supplies one bag only after the work is exhausted,
including the case of no answers. On a completed search, possible
first replies are exactly the support of that bag. An infinite search
may also deliver a first reply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags

open Multiset

variable {J A R : Type} (f : Task J A)

def Delivers (s : Bag J A) (a : A) :=
  ∃ t, Steps f s t ∧ Sum.inr a ∈ t

def Finishes (s : Bag J A) (b : Multiset A) :=
  Steps f s (pack b)

theorem packed (b : Multiset A) : quiet (pack (J := J) b) := by
  intro j
  simp [pack]

theorem Finishes.exactly {s : Bag J A} {b : Multiset A} (done : Finishes f s b) :
    ∃ n, rounds f n s = pack b :=
  (collect_iff f _ _ (packed _)).mp done

theorem Finishes.unique {s : Bag J A} {b c : Multiset A}
    (left : Finishes f s b) (right : Finishes f s c) : b = c := by
  have eq := PrivateBags.unique f left right (packed b) (packed c)
  exact Multiset.map_injective (f := @Sum.inr J A) Sum.inr_injective eq

theorem keeps_reply {s : Bag J A} {a : A} (h : Sum.inr a ∈ s) (n : Nat) :
    Sum.inr a ∈ rounds f n s := by
  induction n with
  | zero => exact h
  | succ k ih => rw [advance]; exact retains f ih

theorem later {s : Bag J A} (m n : Nat) :
    rounds f (m+n) s = rounds f n (rounds f m s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,advance,ih,advance]

theorem delivered_iff {s : Bag J A} {b : Multiset A} (done : Finishes f s b) (a : A) :
    Delivers f s a ↔ a ∈ b := by
  have present : Sum.inr a ∈ pack (J := J) b ↔ a ∈ b := by simp [pack]
  refine ⟨?_,fun mem => ⟨_,done,present.mpr mem⟩⟩
  intro h
  obtain ⟨m,hit⟩ := (first_iff f s a).mp h
  obtain ⟨n,eq⟩ := Finishes.exactly f done
  have final : quiet (rounds f n s) := eq.symm ▸ packed b
  have keep := keeps_reply f hit n
  rw [← later,Nat.add_comm,freezes _ final,eq] at keep
  exact present.mp keep

/-- Only the result of the continuation crosses the boundary. -/
inductive Close (s : Bag J A) : (A → R) → R → Prop
  | select {k : A → R} {bag a} : Steps f s bag → Sum.inr a ∈ bag → Close s k (k a)

inductive Gather (s : Bag J A) : (Multiset A → R) → R → Prop
  | endOf {k : Multiset A → R} {b} : Steps f s (pack b) → Gather s k (k b)

theorem closes {s : Bag J A} {b : Multiset A} (done : Finishes f s b)
    (k : A → R) (r : R) : Close f s k r ↔ ∃ a ∈ b, k a = r := by
  constructor
  · rintro ⟨path,hit⟩
    exact ⟨_,(delivered_iff f done _).mp ⟨_,path,hit⟩,rfl⟩
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨t,path,hit⟩ := (delivered_iff f done a).mpr mem
    exact .select path hit

theorem gathers {s : Bag J A} {b : Multiset A} (done : Finishes f s b)
    (k : Multiset A → R) (r : R) : Gather f s k r ↔ r = k b := by
  constructor
  · rintro ⟨step⟩
    exact congrArg k (Finishes.unique f step done)
  · rintro rfl
    exact .endOf done

end Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags
