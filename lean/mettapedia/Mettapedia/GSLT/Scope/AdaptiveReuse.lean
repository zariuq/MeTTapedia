module

public import Mettapedia.GSLT.Scope.WeightedReadout

/-!
# Selection laws for adaptive clients

A client may finish without drawing, or pay a coefficient and ask for
a provider, with continuation depending on its identity. Use the existing
free resumption algebra. Only the final semiring valuation is observed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.AdaptiveReuse
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra (pure)
universe u v
abbrev Client (I : Type u) (R : Type v) := Computation R (fun _ => I) R

variable {I : Type u} {R : Type v} [Semiring R] (s : Finset I) (w : I → R)

def fixed (i : I) : Client I R → R := fold id (fun r k => r * k i)

def eager (p : Client I R) := ∑ i ∈ s, w i * fixed i p

def name : Client I R → R := fold id (fun r k => r * ∑ i ∈ s, w i * k i)

/-- Draw on the first request only, after its cost. -/
def need (p : Client I R) : R :=
  match p with
  | WType.mk (.inl a) _ => a
  | WType.mk (.inr r) k => r * ∑ i ∈ s, w i * fixed i (k i)

/-- No draw tests the unit. One draw followed by a point payoff
tests commuting the selection past any preceding coefficient. -/
theorem short_tests (finish : eager s w (pure 1) = 1)
    (one : ∀ (r : R) (f : I → R),
      eager s w (perform r fun i => pure (f i)) = r * ∑ i ∈ s, w i * f i) :
    (∑ i ∈ s, w i) = 1 ∧ ∀ i ∈ s, ∀ r, w i * r = r * w i := by
  classical
  constructor
  · have e : (∑ i ∈ s, w i * 1) = 1 := finish
    simpa using e
  · intro i hi r
    have e : (∑ j ∈ s, w j * (r * (if j = i then 1 else 0))) =
        r * ∑ j ∈ s, w j * (if j = i then 1 else 0) :=
      one r (fun j => if j = i then 1 else 0)
    simpa [mul_ite, hi] using e

theorem eager_need :
    (∀ p, eager s w p = need s w p) ↔
      (∑ i ∈ s, w i) = 1 ∧ ∀ i ∈ s, ∀ r, w i * r = r * w i := by
  constructor
  · exact fun h => short_tests s w (h _) (fun r f => h _)
  · rintro ⟨unit,central⟩ ⟨(a|r),k⟩
    · change (∑ i ∈ s, w i * a) = a
      rw [← Finset.sum_mul, unit, one_mul]
    · change (∑ i ∈ s, w i * (r * fixed i (k i))) =
        r * ∑ i ∈ s, w i * fixed i (k i)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc, ← mul_assoc, central i hi]

def Stable : Prop :=
  (∀ i ∈ s, ∀ r : R, w i * r * w i = w i * r) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ r : R, w i * r * w j = 0

theorem after_draw (h : Stable s w) (i : I) (hi : i ∈ s) (p : Client I R) :
    w i * name s w p = w i * fixed i p := by
  induction p with
  | mk node k ih =>
    cases node with
    | inl a => rfl
    | inr r =>
      change w i * (r * ∑ j ∈ s, w j * name s w (k j)) = w i * (r * fixed i (k i))
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
      · rw [ih i, ← mul_assoc, h.1 i hi r, mul_assoc]
      · intro j hj ne
        rw [← mul_assoc, h.2 i hi j hj ne.symm, zero_mul]

theorem need_name : (∀ p, need s w p = name s w p) ↔ Stable s w := by
  classical
  constructor
  · intro h
    have test (i j : I) (hi : i ∈ s) (hj : j ∈ s) (r : R) :
        (if i = j then w i * r else 0) = w i * r * w j := by
      let f (a b : I) : R := if a = i then if b = j then 1 else 0 else 0
      have e : 1 * (∑ a ∈ s, w a * (r * f a a)) =
          1 * ∑ a ∈ s, w a * (r * ∑ b ∈ s, w b * f a b) :=
        h (perform 1 fun a => perform r fun b => pure (f a b))
      simpa [f, hi, hj, mul_ite, mul_assoc] using e
    exact ⟨fun i hi r => by simpa using (test i i hi hi r).symm,
      fun i hi j hj ne r => by simpa [ne] using (test i j hi hj r).symm⟩
  · rintro h ⟨(a|r),k⟩
    · rfl
    · change r * (∑ i ∈ s, w i * fixed i (k i)) = r * ∑ i ∈ s, w i * name s w (k i)
      exact congrArg (r * ·) (Finset.sum_congr rfl fun i hi => (after_draw s w h i hi (k i)).symm)

theorem eager_name : (∀ p, eager s w p = name s w p) ↔
    (∀ p, eager s w p = need s w p) ∧ (∀ p, need s w p = name s w p) := by
  refine ⟨fun h => ?_, fun h p => (h.1 p).trans (h.2 p)⟩
  have en := (eager_need s w).mpr (short_tests s w (h _) (fun r f => h _))
  exact ⟨en, fun p => (en p).symm.trans (h p)⟩

theorem central_iff (central : ∀ i ∈ s, ∀ r, w i * r = r * w i) :
    (∀ p, need s w p = name s w p) ↔
    (∀ pay : I → I → R, (∑ i ∈ s, w i * pay i i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * pay i j) := by
  rw [need_name, WeightedReadout.reuse_iff]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa using h.1 i hi 1,
      fun i hi j hj ne => by simpa using h.2 i hi j hj ne 1⟩
  · rintro ⟨diag,cross⟩
    constructor
    · intro i hi r
      rw [central i hi r, mul_assoc, diag i hi]
    · intro i hi j hj ne r
      rw [central i hi r, mul_assoc, cross i hi j hj ne, mul_zero]

/-- A fresh observation and the residual observation under each
previously chosen provider, with an arbitrary intervening coefficient.
The residual does not ask to recover a value annihilated by its weight. -/
abbrev Profile (s : Finset I) (R : Type v) := R × (s → R → R)

def profile (p : Client I R) : Profile s R :=
  (need s w p, fun i c => w i * c * fixed i.val p)

def resume (r : R) (k : I → Profile s R) : Profile s R :=
  (r * ∑ i : s, (k i).2 i 1, fun i c => (k i).2 i (c * r))

theorem profile_fold :
    profile s w = fold (fun a => (a, fun i : s => fun c => w i * c * a)) (resume s) := by
  funext p
  apply fold_unique
  · intro a; rfl
  · intro r k
    apply Prod.ext
    · change r * (∑ i ∈ s, w i * fixed i (k i)) =
        r * ∑ i : s, w i * 1 * fixed i.val (k i)
      simp only [mul_one]
      rw [Finset.sum_coe_sort s (fun i => w i * fixed i (k i))]
    · funext i c
      change w i * c * (r * fixed i.val (k i)) = w i * (c * r) * fixed i.val (k i)
      simp only [mul_assoc]

open scoped Classical in
noncomputable def test (i : I) (c : R) (p : Client I R) : Client I R :=
  perform 1 fun j => if j = i then perform c (fun _ => p) else pure 0

theorem test_reads (i : s) (c : R) (p : Client I R) :
    need s w (test i.val c p) = (profile s w p).2 i c := by
  classical
  unfold test
  change 1 * (∑ j ∈ s, w j * fixed j (if j = i.val then perform c (fun _ => p)
    else pure 0)) = _
  rw [one_mul, Finset.sum_eq_single_of_mem i.val i.property, ite_eq_left rfl]
  · exact (mul_assoc _ _ _).symm
  · intro j _ ne
    rw [ite_eq_right ne]
    exact mul_zero _

theorem least {V : Type*} (ret : R → V) (action : R → (I → V) → V)
    (sound : ∀ p q : Client I R, fold ret action p = fold ret action q →
      need s w p = need s w q) (p q : Client I R)
    (same : fold ret action p = fold ret action q) :
    profile s w p = profile s w q := by
  refine Prod.ext (sound p q same) ?_
  funext i c
  rw [← test_reads, ← test_reads]
  apply sound
  unfold test
  rw [fold_perform, fold_perform]
  apply congrArg
  funext j
  split
  · simp only [fold_perform, same]
  · rfl

/-- Exactly when is a fresh scalar outcome itself sufficient under
all enclosing computations? No cancellation or division is assumed. -/
theorem scalar_iff :
    (∀ p q, need s w p = need s w q → profile s w p = profile s w q) ↔
    (∀ p, need s w p = name s w p) := by
  constructor
  · intro scalar p
    induction p with
    | mk node k ih =>
      cases node with
      | inl a => rfl
      | inr r =>
        change r * (∑ i ∈ s, w i * fixed i (k i)) = r * ∑ i ∈ s, w i * name s w (k i)
        apply congrArg
        apply Finset.sum_congr rfl
        intro i hi
        have eq := scalar (k i) (pure (name s w (k i))) (ih i)
        have read := congrArg (fun z : Profile s R => z.2 ⟨i,hi⟩ 1) eq
        change w i * 1 * fixed i (k i) = w i * 1 * name s w (k i) at read
        simpa using read
  · intro eq p q h
    apply least s w id (fun r k => r * ∑ i ∈ s, w i * k i)
    · exact fun a b same => (eq a).trans (same.trans (eq b).symm)
    · exact (eq p).symm.trans (h.trans (eq q))

namespace Controls

abbrev Op := AddMonoid.End (Nat × Nat)

def weight : Bool → Op
  | false => ⟨⟨fun x => (x.1,0),rfl⟩, fun _ _ => rfl⟩
  | true => ⟨⟨fun x => (0,x.2),rfl⟩, fun _ _ => rfl⟩

def swap : Op := ⟨⟨fun x => (x.2,x.1),rfl⟩, fun _ _ => rfl⟩

/-- Coordinate projections sum to the identity and pass every
two-draw terminal test. Swapping the coordinates between uses
recovers a mixed term that those tests cannot see. -/
theorem intervention :
    (∑ i ∈ ({false,true} : Finset Bool), weight i) = 1 ∧
    (∀ pay : Bool → Bool → Op, (∑ i ∈ ({false,true} : Finset Bool), weight i * pay i i) =
      ∑ i ∈ ({false,true} : Finset Bool), ∑ j ∈ ({false,true} : Finset Bool),
      weight i * weight j * pay i j) ∧
    ¬ ∀ p, need {false,true} weight p = name {false,true} weight p := by
  refine ⟨?_, (WeightedReadout.reuse_iff _ _).mpr ?_, fun h => ?_⟩
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change (x + 0, 0 + y) = (x,y)
    rw [add_zero, zero_add]
  · constructor
    · intro i _
      cases i <;> ext x <;> rfl
    · intro i _ j _ ne
      cases i <;> cases j <;> first | contradiction | ext x <;> rfl
  · have mixed := ((need_name _ _).mp h).2 false (by simp) true (by simp) (by decide) swap
    have e : (1,0) = ((0,0) : Nat × Nat) := congrArg (fun f : Op => f (0,1)) mixed
    contradiction

def hit (b : Bool) : Client Bool Nat :=
  perform 1 fun i => pure (if b = i then 1 else 0)

def underFirst (p : Client Bool Nat) : Client Bool Nat :=
  perform 1 fun i => if i then pure 0 else p

/-- Two tests each count one success in isolation. Under a first
selection of false, only one can count a success. -/
theorem equal_alone :
    let run := need {false,true} (fun _ => (1 : Nat))
    run (hit false) = run (hit true) ∧
    run (underFirst (hit false)) = 1 ∧ run (underFirst (hit true)) = 0 := by
  intro run
  have two (k : Bool → Client Bool Nat) :
      run (perform 1 k) = fixed false (k false) + fixed true (k true) := by
    change 1 * (∑ i ∈ ({false,true} : Finset Bool), 1 * fixed i (k i)) = _
    simp
  simp only [underFirst, hit, two]
  decide +kernel

end Controls

end Mettapedia.GSLT.Scope.AdaptiveReuse
