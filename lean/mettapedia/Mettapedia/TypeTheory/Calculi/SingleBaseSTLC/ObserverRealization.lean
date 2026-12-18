module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.Presentation
public import Mettapedia.Logic.Metaphysics.ObservableReports

/-!
# Higher-order clients of an observation interface

Use the same intrinsically scoped terms twice: once with numerical values
and a report stream, once with residual dialogues and no particular world.
Arrows may take or return observers. The interface below is an environment
of four free variables, not an extension of the term grammar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT

variable {U V : Type*} {Γ Δ : List Ty} {A B : Ty}

/-- The arrow clause tests an implementation on all related inputs,
including ones which were not submitted as source terms. -/
def Ty.Lifts (R : U → V → Prop) :
    (A : Ty) → A.denote U → A.denote V → Prop
  | .atom => R
  | .arr A B => fun f g => ∀ x y, A.Lifts R x y → B.Lifts R (f x) (g y)

def Environment.Lifts (R : U → V → Prop) (ρ : Environment U Γ) (σ : Environment V Γ) :=
  ∀ {A}, ∀ v : Var Γ A, A.Lifts R (ρ.lookup v) (σ.lookup v)

variable {R : U → V → Prop} {ρ : Environment U Γ} {σ : Environment V Γ}

theorem Environment.Lifts.extend (h : Environment.Lifts R ρ σ)
    {x : A.denote U} {y : A.denote V} (hxy : A.Lifts R x y) :
    Environment.Lifts R (Environment.extend x ρ) (Environment.extend y σ) := by
  intro _ v
  cases v with
  | zero => exact hxy
  | succ v => exact h v

/-- Fundamental lemma for an arbitrary change of base relation. -/
theorem Term.preserves (t : Term Γ A) (h : Environment.Lifts R ρ σ) :
    A.Lifts R (t.denote ρ) (t.denote σ) := by
  induction t with
  | var v => exact h v
  | lam body ih =>
    intro x y hxy
    exact ih (h.extend hxy)
  | app f a ihf iha => exact ihf h _ _ (iha h)

theorem Environment.Lifts.substitute (h : Environment.Lifts R ρ σ)
    (θ : Substitution Δ Γ) :
    Environment.Lifts R (substitutionEnvironment θ ρ) (substitutionEnvironment θ σ) :=
  fun v => (θ v).preserves h

namespace Observer

open Mettapedia.Logic.Metaphysics.Ultrainfinite

abbrev Interface : List Ty :=
  [.atom, .arr .atom .atom, .arr .atom .atom,
   .arr .atom (.arr .atom (.arr .atom .atom))]

def environment (zero : U) (succ read : U → U) (branch : U → U → U → U) :
    Environment U Interface :=
  .extend (A := .atom) zero
    (.extend (A := .arr .atom .atom) succ
      (.extend (A := .arr .atom .atom) read
        (.extend (A := .arr .atom (.arr .atom (.arr .atom .atom))) branch
          (⟨fun v => nomatch v⟩ : Environment U []))))

def values (x : ℕ → Bool) : Environment ℕ Interface :=
  environment 0 Nat.succ (fun i => (x i).toNat) (fun n a b => if n = 0 then a else b)

def dialogues : Environment (DecisionTree ℕ) Interface :=
  environment (.answer 0) (fun d => d.bind fun i => .answer i.succ)
    (fun d => d.bind fun i => .query i (.answer 0) (.answer 1))
    (fun d a b => d.bind fun i => if i = 0 then a else b)

def Realizes (x : ℕ → Bool) (d : DecisionTree ℕ) (n : ℕ) : Prop := d.run x = n

theorem environment_lifts {a : U} {b : V} {s r : U → U} {s' r' : V → V}
    {c : U → U → U → U} {c' : V → V → V → V}
    (zero : R a b)
    (succ : ∀ x y, R x y → R (s x) (s' y))
    (read : ∀ x y, R x y → R (r x) (r' y))
    (branch : ∀ i j, R i j → ∀ x y, R x y → ∀ v w, R v w → R (c i x v) (c' j y w)) :
    Environment.Lifts R (environment a s r c) (environment b s' r' c') := by
  intro _ v
  rcases v with _ | (_ | (_ | (_ | v)))
  · exact zero
  · exact succ
  · exact read
  · exact branch
  · cases v

theorem primitives (x : ℕ → Bool) : Environment.Lifts (Realizes x) dialogues (values x) := by
  apply environment_lifts
  · rfl
  · intro d n h
    change d.run x = n at h
    simp [Realizes, h, DecisionTree.run]
  · intro d n h
    change d.run x = n at h
    cases hn : x n <;> simp [Realizes, h, DecisionTree.run, hn]
  · intro d n h l a hl r b hr
    simp only [Realizes, DecisionTree.run_bind] at *
    rw [h]
    split <;> assumption

theorem adequacy (t : Term Interface A) (x : ℕ → Bool) :
    A.Lifts (Realizes x) (t.denote dialogues) (t.denote (values x)) :=
  t.preserves (primitives x)

def compile (t : Term Interface .atom) : DecisionTree ℕ := t.denote dialogues

theorem run_compile (t : Term Interface .atom) (x : ℕ → Bool) :
    (compile t).run x = t.denote (values x) := adequacy t x

/-- Reification needs no general recursion in the source language. -/
def numeral : ℕ → Term Interface .atom
  | 0 => .var .zero
  | n+1 => .app (.var (.succ .zero)) (numeral n)

def probe (index : Term Interface .atom) : Term Interface .atom :=
  .app (.var (.succ (.succ .zero))) index

def ifZero (test yes no : Term Interface .atom) : Term Interface .atom :=
  .app (.app (.app (.var (.succ (.succ (.succ .zero)))) test) yes) no

def reify : DecisionTree ℕ → Term Interface .atom
  | .answer n => numeral n
  | .query i l r => ifZero (probe (numeral i)) (reify l) (reify r)

theorem compile_numeral (n : ℕ) : compile (numeral n) = .answer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (compile (numeral n)).bind _ = _
    rw [ih]
    rfl

theorem compile_probe (i : ℕ) :
    compile (probe (numeral i)) = .query i (.answer 0) (.answer 1) := by
  change (compile (numeral i)).bind _ = _
  rw [compile_numeral]
  rfl

/-- A section of compilation on *intensional* trees: order, repeated
questions and unused branches are all preserved. -/
theorem compile_reify (t : DecisionTree ℕ) : compile (reify t) = t := by
  induction t with
  | answer n => exact compile_numeral n
  | query i l r hl hr =>
    change (compile (probe (numeral i))).bind
      (fun j => if j = 0 then compile (reify l) else compile (reify r)) = _
    rw [compile_probe, hl, hr]
    rfl

/-- The ground fragment has exactly the discrete, continuous, report-invariant
meanings, even when the reports are redundant or correlated. -/
theorem definable_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : X → ℕ → Bool} (hm : Continuous m) (f : X → ℕ) :
    (∃ t : Term Interface .atom, ∀ x, t.denote (values (m x)) = f x) ↔
      Continuous f ∧ (∀ x y, m x = m y → f x = f y) := by
  rw [← Reports.realizable_iff hm]
  constructor
  · rintro ⟨t, h⟩
    exact ⟨compile t, fun x => (run_compile t (m x)).trans (h x)⟩
  · rintro ⟨d, h⟩
    exact ⟨reify d, fun x => by rw [← run_compile, compile_reify, h]⟩

end Observer
end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT
