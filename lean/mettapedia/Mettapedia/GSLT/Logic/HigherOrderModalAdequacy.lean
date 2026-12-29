module

public import Mettapedia.GSLT.Logic.HigherOrderModalTests
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite simultaneous observations characterize higher-order bisimilarity

For each competing reply that cannot match a given firing, keep just
one distinguishing question at one position. Finitely many such tests
on the same firing rule out all replies. A finite cover by actual
replies up to behavior suffices, even for an infinite payload interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal

open HigherOrderBisimulation

universe uI uX uV uA

variable {I : Type uI} {X : I → Type uX} {V : Vocabulary.{uI,uV} I} {i j : I}

variable (M : System.{uI,uX,uV,uA} V X)

def FiniteCover : Prop :=
  ∀ {i j : I} (x : X i) (k : V.Skeleton i j),
    ∃ (n : ℕ) (reps : Fin n → Reply X k),
      (∀ r, responds M k x (reps r)) ∧ ∀ a, responds M k x a →
        ∃ r, agree M.Bisimilar a (reps r)

def FiniteReplies : Prop :=
  ∀ {i j : I} (x : X i) (k : V.Skeleton i j), {a | responds M k x a}.Finite

theorem FiniteReplies.cover (h : FiniteReplies M) : FiniteCover M := by
  intro i j x k
  let replies := {a | responds M k x a}
  let _ : Fintype replies := (h x k).fintype
  let e := Fintype.equivFin replies
  refine ⟨_,fun r => (e.symm r).val,fun r => (e.symm r).property,?_⟩
  intro a ha
  refine ⟨e ⟨a,ha⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact fun p => M.bisimilar_refl _ (a p)

theorem separator {x y : X i} (h : ¬ Equivalent M i x y) :
    ∃ q, Holds M q x ∧ ¬ Holds M q y := by
  obtain ⟨q,bad⟩ := not_forall.mp h
  by_cases yes : Holds M q x
  · exact ⟨q,yes,fun hy => bad (iff_of_true yes hy)⟩
  · exact ⟨.neg q,yes,fun hy => bad (iff_of_false yes hy)⟩

theorem tests_match (cover : FiniteCover M) {x y : X i}
    (eq : Equivalent M i x y) (k : V.Skeleton i j) (a : Reply X k)
    (step : responds M k x a) :
    ∃ b, responds M k y b ∧ agree (Equivalent M) a b := by
  classical
  by_contra no
  obtain ⟨n,reps,actual,all⟩ := cover y k
  have separate (r : Fin n) : ∃ (p : Port k) (q : Formula V M.Atom (atPort k p)),
      Holds M q (a p) ∧ ¬ Holds M q (reps r p) := by
    have h : ¬ agree (Equivalent M) a (reps r) := fun ok => no ⟨_,actual r,ok⟩
    obtain ⟨p,atPosition⟩ := not_forall.mp h
    exact ⟨p,separator M atPosition⟩
  choose pos tests accepts rejects using separate
  let question := Formula.event k pos tests
  have onLeft : Holds M question x := ⟨a,step,accepts⟩
  obtain ⟨b,fire,passes⟩ := (eq question).mp onLeft
  obtain ⟨r,represents⟩ := all b fire
  exact rejects r ((invariant M _ (represents (pos r))).mp (passes r))

theorem sufficient (cover : FiniteCover M) : Equivalent M ≤ M.Bisimilar := by
  apply coinduction M (Equivalent M)
  · exact fun h q => (h q).symm
  · exact fun h a => h (.atom a)
  · exact fun h k a => tests_match M cover h k a

theorem adequate (cover : FiniteCover M) (x y : X i) :
    Equivalent M i x y ↔ M.Bisimilar i x y :=
  ⟨sufficient M cover i x y,necessary M i x y⟩

/-- A concrete finite question exists even when the failure comes
from a payload or from its correlation with the successor. -/
theorem distinguishable (cover : FiniteCover M) (x y : X i) :
    (∃ q, Holds M q x ∧ ¬ Holds M q y) ↔ ¬ M.Bisimilar i x y := by
  constructor
  · rintro ⟨q,h,no⟩ bis
    exact no ((invariant M q bis).mp h)
  · exact fun h => separator M (fun eq => h ((adequate M cover x y).mp eq))

end Mettapedia.GSLT.HigherOrderModal
