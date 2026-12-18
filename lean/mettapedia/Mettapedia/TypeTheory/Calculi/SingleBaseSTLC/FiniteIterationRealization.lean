module

public import Mettapedia.Computability.FiniteIterationCompletion
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.ObserverRealization
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.ProofByReflection

/-!
# Definability of finite observations by typed Church programs

The logical relation of the intrinsic simply typed calculus forces
one length, determined by evaluation at natural successor. Each
finite panel alone has strictly weaker demands. No characterization
of intensional beta conversion by finite tests is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.Iteration

open IntrinsicSTT ProofByReflection
open Mettapedia.Computability.FiniteIteration

universe u

abbrev Program := Term [] numeralType

def eval (p : Program) (S : Type u) (f : S → S) (x : S) : S :=
  p.denote (emptyEnvironment S) f x

def length (p : Program) : ℕ := eval p ℕ Nat.succ 0

def tested (p : Program) : Response :=
  fun world => eval p world.State world.tick world.start

theorem fundamental (p : Program) (S : Type u) (f : S → S) (x : S) :
    eval p S f x = f^[length p] x := by
  let R : ℕ → S → Prop := fun k y => y = f^[k] x
  have environments : Environment.Lifts R (emptyEnvironment ℕ) (emptyEnvironment S) :=
    fun v => nomatch v
  have step : (Ty.arr .atom .atom).Lifts R Nat.succ f := by
    intro k y related
    change y = f^[k] x at related
    change f y = f^[Nat.succ k] x
    exact (congrArg f related).trans (Function.iterate_succ_apply' f k x).symm
  exact p.preserves environments Nat.succ f step (0 : ℕ) x rfl

theorem eval_numeral (n : ℕ) (S : Type u) (f : S → S) (x : S) :
    eval (ProofByReflection.numeral n) S f x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg f ih

theorem on_finite (p : Program) : tested p = Mettapedia.Computability.FiniteIteration.numeral (length p) :=
  funext fun _ => fundamental p _ _ _

theorem exact_length (n : ℕ) : tested (ProofByReflection.numeral n) = Mettapedia.Computability.FiniteIteration.numeral n :=
  funext fun _ => eval_numeral n _ _ _

theorem uniform (p : Program) : Uniform (tested p) := by
  rw [on_finite]
  exact numeral_uniform _

theorem test_bound (p q : Program) (d : ℕ) :
    (∀ T, size T ≤ d → tested p T = tested q T) ↔
      key d (length p) = key d (length q) := by
  rw [on_finite,on_finite,tight]
  rfl

/-- Synthesis at a finite budget keeps an actual term and a proved
bound on how many repetitions it requests. -/
def approximate (x : Response) (d : ℕ) : Program :=
  ProofByReflection.numeral (atBound x d).val

theorem length_numeral (n : ℕ) : length (ProofByReflection.numeral n) = n :=
  numeral_injective ((on_finite _).symm.trans (exact_length n))

theorem approximation {x : Response} (hx : Uniform x) (d : ℕ) :
    (∀ p : Probe, size p ≤ d → tested (approximate x d) p = x p) ∧
    ∀ q : Program, (∀ p : Probe, size p ≤ d → tested q p = x p) →
      length (approximate x d) ≤ length q := by
  constructor
  · intro p le
    unfold approximate
    rw [exact_length]
    exact (hx.predict p le).symm
  · intro q good
    rw [approximate,length_numeral]
    apply hx.least_length d
    rw [on_finite] at good
    exact fun p le => (good p le).symm

theorem definable_iff {x : Response} :
    (∃ p : Program, tested p = x) ↔ Uniform x ∧ ∃ k, prefixAt x k < k := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨uniform p, (uniform p).definable_iff.mp
      ⟨_,on_finite p,fun _ e => numeral_injective (e.symm.trans (on_finite p))⟩⟩
  · rintro ⟨h,k,seen⟩
    exact ⟨_,(exact_length _).trans (h.recognize seen).symm⟩

/-- Allow arbitrary actions on arbitrary small sets, including the
successor action on the naturals. -/
abbrev General := ∀ S : Type, (S → S) → S → S

def Transportable (f : General) : Prop :=
  ∀ (S T : Type) (a : S → S) (b : T → T) (g : S → T),
    Function.Semiconj g a b → Function.Semiconj g (f S a) (f T b)

def restrict (f : General) : Response := fun p => f p.State p.tick p.start

theorem transportable_iff (f : General) :
    Transportable f ↔ ∃ p : Program, ∀ S : Type, f S = eval p S := by
  constructor
  · intro h
    let n := f ℕ Nat.succ 0
    refine ⟨ProofByReflection.numeral n,fun S => ?_⟩
    funext a x
    have step : Function.Semiconj (fun k : ℕ => a^[k] x) Nat.succ a :=
      fun k => Function.iterate_succ_apply' a k x
    rw [eval_numeral]
    exact (h ℕ S Nat.succ a _ step 0).symm
  · rintro ⟨p,h⟩ S T a b g eq x
    rw [h S,h T,fundamental,fundamental]
    exact eq.iterate_right _ x

theorem extension_iff (x : Response) :
    (∃ f, Transportable f ∧ restrict f = x) ↔ ∃ p, tested p = x := by
  constructor
  · rintro ⟨f,ok,rfl⟩
    obtain ⟨p,e⟩ := (transportable_iff f).mp ok
    exact ⟨p,funext fun world => by rw [tested,restrict,e]⟩
  · rintro ⟨p,rfl⟩
    exact ⟨eval p,(transportable_iff _).mpr ⟨p,fun _ => rfl⟩,rfl⟩

theorem coherent_not_definable :
    (∀ d, ∃ p : Program, ∀ T, size T ≤ d → tested p T = zeroPhase.response T) ∧
    ¬ ∃ p : Program, tested p = zeroPhase.response := by
  refine ⟨fun d => ⟨_,(approximation zeroPhase.limit.uniform d).1⟩,?_⟩
  rintro ⟨p,h⟩
  exact zeroPhase.not_finite _ (h.symm.trans (on_finite p))

def Parametric (x : Response) : Prop :=
  ∀ p q : Probe, ∀ R : p.State → q.State → Prop, R p.start q.start →
    (∀ a b, R a b → R (p.tick a) (q.tick b)) → R (x p) (x q)

theorem parametric_iff (x : Response) : Parametric x ↔ Uniform x := by
  constructor
  · intro test p q f starts step
    exact test p q (fun a b => f a = b) starts
      (fun a b h => (step a).trans (congrArg q.tick h))
  · intro ok p q R seed closed
    obtain ⟨n,hp,hq⟩ := ok.pair p q
    rw [hp,hq]
    clear hp hq
    induction n with
    | zero => exact seed
    | succ n ih => rw [run_succ,run_succ]; exact closed _ _ ih

theorem finite_relations_insufficient :
    Parametric zeroPhase.response ∧
      ¬ ∃ f, Transportable f ∧ restrict f = zeroPhase.response :=
  ⟨(parametric_iff _).mpr zeroPhase.limit.uniform,fun h =>
    coherent_not_definable.2 ((extension_iff _).mp h)⟩

def identity : Program := .lam (.var .zero)

theorem intensional_boundary :
    tested identity = tested (ProofByReflection.numeral 1) ∧
    ¬ BetaConv identity (ProofByReflection.numeral 1) := by
  constructor
  · funext p; rfl
  · exact (conversionDecision [] numeralType).refute
      (code := ⟨10,identity,ProofByReflection.numeral 1⟩) (by decide)

end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.Iteration
