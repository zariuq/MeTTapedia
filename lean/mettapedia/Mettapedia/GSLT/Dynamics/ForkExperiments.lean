module

public import Mettapedia.GSLT.Dynamics.ExperimentalTransport

/-!
# Which distinctions survive copying?

Adapt the probabilistic testing criterion (van Breugel et al.; Deng
and Monin) to finite action-dependent joint state/observation rows.
Cloning means sharing the initial state and drawing independently
thereafter. It is an experiment on a model, not an operation on an
arbitrary runtime continuation.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ForkExperiments
open ExperimentalTransport Mettapedia.InformationTheory

variable {S A O : Type} [Fintype S] [Fintype O] (W : World A S O)

def probe (a : A) (o : O) (f : S → ℝ) (s : S) :=
  ∑ t, (W a s).val (t,o) * f t

inductive Test : (S → ℝ) → Prop
  | stop : Test (fun _ => 1)
  | ask (a : A) (o : O) {f} : Test f → Test (probe W a o f)
  | fork {f g} : Test f → Test g → Test (fun s => f s * g s)

def indist : Setoid S where
  r x y := ∀ f, Test W f → f x = f y
  iseqv := ⟨fun _ _ _ => rfl, fun h f p => (h f p).symm,
    fun h j f p => (h f p).trans (j f p)⟩

abbrev key : S → Quotient (indist W) := Quotient.mk _

open Classical in
def mask (x t : S) := if key W t = key W x then (1:ℝ) else 0
/-- A signed discrepancy invisible to all tests has zero mass on
each test class. Remove one unwanted point at a time by multiplying
with a separating test minus its value there. -/
theorem annihilator (x : S) (w : S → ℝ)
    (blind : ∀ f, Test W f → ∑ t, w t * f t = 0) :
    ∑ t, w t * mask W x t = 0 := by
  classical
  suffices reduce : ∀ (bad : Finset S) (u : S → ℝ),
      (∀ t, t ∉ bad → key W t ≠ key W x → u t = 0) →
      (∀ f, Test W f → ∑ t, u t * f t = 0) →
        ∑ t, u t * mask W x t = 0 from
    reduce Finset.univ w (by simp) blind
  intro bad
  induction bad using Finset.induction_on with
  | empty =>
    intro u support zero
    refine Eq.trans ?_ (zero _ .stop)
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : key W t = key W x
    · simp [mask,h]
    · simp [support t (by simp) h]
  | @insert i bad _ ih =>
    intro u support zero
    by_cases h : key W i = key W x
    · exact ih u (fun t outside ne =>
        support t (by simp [outside, show t ≠ i by rintro rfl; contradiction]) ne) zero
    have sep : ¬ ∀ f, Test W f → f i = f x := fun e => h (Quotient.sound e)
    push Not at sep
    obtain ⟨f,tf,diff⟩ := sep
    let v := fun t => u t * (f t - f i)
    have smaller : ∀ t, t ∉ bad → key W t ≠ key W x → v t = 0 := by
      intro t out ne
      by_cases e : t = i
      · simp [v,e]
      · simp [v,support t (by simp [out,e]) ne]
    have vanish : ∀ g, Test W g → ∑ t, v t * g t = 0 := by
      intro g tg
      calc
        _ = (∑ t, u t * (f t * g t)) - f i * (∑ t, u t * g t) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          unfold v
          ring
        _ = 0 := by rw [zero _ (.fork tf tg), zero _ tg]; ring
    have sum : (∑ t, u t * mask W x t) * (f x - f i) = 0 := by
      refine Eq.trans ?_ (ih v smaller vanish)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases e : key W t = key W x
      · have fe : f t = f x := Quotient.exact e f tf
        simp [mask, e, v, fe]
      · simp [mask,e]
    exact (mul_eq_zero.mp sum).resolve_right (sub_ne_zero.mpr diff.symm)

open Classical

theorem row (a : A) (s t : S) (e : key W s = key W t) (o : O) (x : S) :
    probe W a o (mask W x) s = probe W a o (mask W x) t := by
  let w := fun u => (W a s).val (u,o) - (W a t).val (u,o)
  have blind (f) (tf : Test W f) : ∑ u, w u * f u = 0 := by
    simp only [w, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Quotient.exact e _ (.ask a o tf))
  have vanish := annihilator W x w blind
  simp only [w, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at vanish
  exact vanish

theorem joint (a : A) (s t : S) (e : key W s = key W t) :
    Prob.coarsen (W a s) (project (key W)) = Prob.coarsen (W a t) (project (key W)) := by
  apply Subtype.ext
  funext z
  obtain ⟨x,o⟩ := z
  induction x using Quotient.inductionOn with
  | _ x =>
    change (Prob.coarsen _ _).val (key W x,o) = (Prob.coarsen _ _).val (key W x,o)
    simpa [FiniteRV.pushforward_eq_sum_ite, Fintype.sum_prod_type,
      probe, mask, project, mul_ite, ite_and] using row W a s t e o x

/-- The state representative is used to construct the kernel, not
to define which states are equivalent. -/
def compressed : World A (Quotient (indist W)) O :=
  fun a c => Prob.coarsen (W a c.out) (project (key W))

theorem exact : Compatible (key W) W (compressed W) :=
  fun a s => joint W a s _ (Quotient.out_eq (key W s)).symm

section Other

variable {C : Type} [Fintype C] (V : World A C O) (q : S → C)

theorem ask_transport (ok : Compatible q W V) (a : A) (o : O) (f : C → ℝ) (s : S) :
    probe W a o (f ∘ q) s = probe V a o f (q s) := by
  let pay (z : C × O) := if z.2 = o then f z.1 else 0
  have eq := Prob.coarsen_expectation (W a s) (project q) pay
  rw [ok] at eq
  simpa [pay, Fintype.sum_prod_type, project, mul_ite, probe] using eq.symm

theorem transfer (ok : Compatible q W V) (f : S → ℝ) (test : Test W f) :
    ∃ g, Test V g ∧ f = g ∘ q := by
  induction test with
  | stop => exact ⟨_, .stop, rfl⟩
  | ask a o _ ih =>
    obtain ⟨g,t,rfl⟩ := ih
    exact ⟨_, .ask a o t, funext (ask_transport W V q ok a o g)⟩
  | fork _ _ ih jh =>
    obtain ⟨g,t,rfl⟩ := ih
    obtain ⟨h,u,rfl⟩ := jh
    exact ⟨_, .fork t u, rfl⟩

/-- Coarsest among exact joint-step representations. No requirement
of surjectivity on arbitrary states of the competing representation. -/
theorem least (ok : Compatible q W V) (s t : S) (same : q s = q t) :
    key W s = key W t := by
  apply Quotient.sound
  intro f tf
  obtain ⟨g,_,rfl⟩ := transfer W V q ok f tf
  exact congrArg g same

end Other

section Linear

open ResumptionAlgebra

def word : List (A × O) → S → ℝ
  | [] => fun _ => 1
  | (a,o)::rest => probe W a o (word rest)

variable [DecidableEq S] {X : Type} [Fintype X] [DecidableEq X]

/-- Action selection may depend on every reply so far. A client gets
one continuation per realized answer, not two copies of the world. -/
def value (p : Client A O X) (pay : X → ℝ) (s : S) :=
  ∑ z, (play W p s).val z * pay z.2

theorem linear_span (p : Client A O X) (pay : X → ℝ) :
    ∀ w : S → ℝ, (∀ l, ∑ s, w s * word W l s = 0) →
      ∑ s, w s * value W p pay s = 0 := by
  induction p with
  | mk node rest ih =>
    cases node with
    | inl x =>
      intro w blind
      have e (s : S) : value W (WType.mk (.inl x) rest) pay s = pay x :=
        Prob.expectation_dirac (s,x) (fun z => pay z.2)
      have zero := blind []
      simp only [word,mul_one] at zero
      simp only [e, ← Finset.sum_mul,zero,zero_mul]
    | inr a =>
      intro w blind
      have step (s : S) :
          value W (WType.mk (.inr a) rest) pay s =
            ∑ o, probe W a o (value W (rest o) pay) s := by
        unfold value
        change (∑ z, (Prob.bind (W a s) (fun t => play W (rest t.2) t.1)).val z *
          pay z.2) = _
        rw [Prob.expectation_bind (W a s) (fun t => play W (rest t.2) t.1)
            (fun z : S × X => pay z.2), Fintype.sum_prod_type,
            Finset.sum_comm]
        rfl
      simp_rw [step, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro o _
      have move (f : S → ℝ) :
          (∑ s, w s * probe W a o f s) =
          ∑ t, (∑ s, w s * (W a s).val (t,o)) * f t := by
        simp only [probe, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [move]
      apply ih o
      intro l
      rw [← move]
      exact blind ((a,o)::l)

theorem no_adaptive_gain (s t : S) (same : ∀ l, word W l s = word W l t)
    (p : Client A O X) (pay : X → ℝ) : value W p pay s = value W p pay t := by
  have diff (f : S → ℝ) :
      (∑ z, ((Prob.dirac s).val z - (Prob.dirac t).val z) * f z) = f s - f t := by
    simp only [sub_mul, Finset.sum_sub_distrib, Prob.expectation_dirac]
  rw [← sub_eq_zero, ← diff]
  apply linear_span
  intro l
  rw [diff, same, sub_self]

end Linear

end Mettapedia.GSLT.Dynamics.ForkExperiments
