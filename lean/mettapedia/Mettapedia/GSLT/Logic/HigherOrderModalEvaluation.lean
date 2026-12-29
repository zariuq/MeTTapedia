module

public import Mettapedia.GSLT.Logic.HigherOrderModalAdequacy

/-!
# Executing observations on a finite listing of replies

The enumerator can return the same reply more than once. Tests of
different ports run on the same reply. Both the enumerator and the
atom decision are ordinary functions independent of their laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal

open HigherOrderBisimulation

universe uI uX uV uA

variable {I : Type uI} {X : I → Type uX} {V : Vocabulary.{uI,uV} I} {i j : I}

structure Reader (V : Vocabulary.{uI,uV} I) (X : I → Type uX) (Atom : I → Type uA) where
  atom : {i : I} → Atom i → X i → Bool
  list : {i j : I} → (k : V.Skeleton i j) → X i → List (Reply X k)

variable {Atom : I → Type uA}

def Reader.eval (r : Reader V X Atom) : {i : I} → Formula V Atom i → X i → Bool
  | _,.top,_ => true
  | _,.atom a,x => r.atom a x
  | _,.neg f,x => !(r.eval f x)
  | _,.conj f g,x => r.eval f x && r.eval g x
  | _,.event k pos test,x =>
    (r.list k x).any fun a =>
      (List.finRange _).all fun p => r.eval (test p) (a (pos p))

variable {M : System.{uI,uX,uV,uA} V X} {r : Reader V X M.Atom}

structure Correct (M : System.{uI,uX,uV,uA} V X) (r : Reader V X M.Atom) : Prop where
  atomic : ∀ {i} (a : M.Atom i) (x : X i), r.atom a x ↔ M.observes a x
  listed : ∀ {i j} (k : V.Skeleton i j) (x : X i) (a : Reply X k),
    a ∈ r.list k x ↔ responds M k x a

theorem Correct.finite (h : Correct M r) : FiniteReplies M := by
  intro i j x k
  exact (r.list k x).finite_toSet.subset fun a ha => (h.listed _ _ a).mpr ha

theorem Correct.eval_iff (h : Correct M r) (q : Formula V M.Atom i) (x : X i) :
    r.eval q x ↔ Holds M q x := by
  induction q with
  | top => exact iff_true_intro rfl
  | atom a => exact h.atomic a x
  | neg f ih =>
    rw [Reader.eval,Holds,← ih]
    cases r.eval f x <;> simp
  | conj f g ih jh => rw [Reader.eval,Holds,Bool.and_eq_true,ih,jh]
  | event k pos test ih =>
    simp only [Reader.eval,List.any_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
      h.listed,ih,Holds]

theorem Correct.adequate (h : Correct M r) (x y : X i) :
    (∀ q : Formula V M.Atom i, r.eval q x = r.eval q y) ↔ M.Bisimilar i x y := by
  rw [← HigherOrderModal.adequate M (FiniteReplies.cover M (Correct.finite h))]
  apply forall_congr'
  intro q
  rw [← h.eval_iff,← h.eval_iff]
  cases r.eval q x <;> cases r.eval q y <;> simp

end Mettapedia.GSLT.HigherOrderModal
