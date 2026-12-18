module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FiniteIterationRealization

/-!
# The exceptional fibre of a closed pure iterator

Normal terms at this type are long numerals or the identity on the
function space. The latter is not beta-convertible to the long one.
This distinguishes a beta reading from every extensional test while
locating exactly the information lost.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IterationNormalForms

open IntrinsicSTT Normalization ConversionDecision ProofByReflection
open Iteration (Program)

abbrev Endo := Ty.arr .atom .atom

theorem no_closed_neutral {A : Ty} {t : Term [] A} (h : Neutral t) : False := by
  cases h with
  | var i => cases i
  | app left _ => exact no_closed_neutral left
termination_by sizeOf t

/-- No neutral function can be returned by an application in a
context that supplies only ground values and unary ground operations. -/
theorem neutral_function {Γ : List Ty} {A B : Ty} {t : Term Γ (.arr A B)}
    (ctx : ∀ {C D : Ty}, Var Γ (.arr C D) → C = .atom ∧ D = .atom)
    (h : Neutral t) : (A = .atom ∧ B = .atom) ∧ ∃ x, t = .var x := by
  cases h with
  | var i => exact ⟨ctx i,i,rfl⟩
  | app left _ =>
    have bad := (neutral_function ctx left).1.2
    contradiction
termination_by sizeOf t

theorem at_base {t : Term [.atom,Endo] .atom} (h : Normal t) :
    ∃ n, t = iterateApplication n := by
  induction t using WellFounded.induction (measure (fun t : Term [.atom,Endo] .atom => sizeOf t)).wf with
  | h t ih =>
    cases h with | neutral a =>
      cases a with
      | var i =>
        cases i with
        | zero => exact ⟨0,rfl⟩
        | succ i => cases i with | succ j => cases j
      | app f x =>
        obtain ⟨⟨rfl,_⟩,i,rfl⟩ := neutral_function (by
          intro C D v
          cases v with
          | succ v =>
            cases v with
            | zero => exact ⟨rfl,rfl⟩
            | succ j => cases j) f
        cases i with
        | succ i =>
          cases i with
          | zero =>
            obtain ⟨n,rfl⟩ := ih _ (by change sizeOf _ < sizeOf (Term.app _ _); simp) x
            exact ⟨n+1,rfl⟩
          | succ j => cases j

def form : Option ℕ → Program
  | none => Iteration.identity
  | some n => numeral n

theorem canonical {t : Program} (h : Normal t) : ∃ k, t = form k := by
  cases h with
  | neutral a => exact (no_closed_neutral a).elim
  | lam body =>
    cases body with
    | neutral f =>
      obtain ⟨_,i,rfl⟩ := neutral_function (by
        intro C D v
        cases v with
        | zero => exact ⟨rfl,rfl⟩
        | succ j => cases j) f
      cases i with
      | zero => exact ⟨none,rfl⟩
      | succ j => cases j
    | lam x =>
      obtain ⟨n,rfl⟩ := at_base x
      exact ⟨some n,rfl⟩

/-- A missing index records a genuine normal form: the function
identity, whose extensional iteration count is one. -/
def classify (p : Program) : Option ℕ :=
  if decideConversion p Iteration.identity then none else some (Iteration.length p)

theorem beta_length {p q : Program} (h : BetaConv p q) :
    Iteration.length p = Iteration.length q :=
  congrFun (congrFun (h.denote (emptyEnvironment ℕ)) Nat.succ) (0 : ℕ)

theorem form_length (k : Option ℕ) :
    Iteration.length (form k) = k.getD 1 := by
  cases k with
  | none => rfl
  | some n => exact Iteration.length_numeral n

theorem separates (n : ℕ) : ¬ BetaConv Iteration.identity (numeral n) := by
  intro eq
  have one : 1 = n := (beta_length eq).trans (Iteration.length_numeral n)
  subst n
  exact Iteration.intensional_boundary.2 eq

theorem classify_form {p : Program} {k : Option ℕ} (h : BetaConv p (form k)) :
    classify p = k := by
  unfold classify
  cases k with
  | none => rw [ite_eq_left ((decideConversion_correct p Iteration.identity).mpr h)]
  | some n =>
    have diff : ¬ BetaConv p Iteration.identity :=
      fun short => separates n (.trans _ _ _ (.symm _ _ short) h)
    rw [ite_eq_right (mt (decideConversion_correct _ _).mp diff),beta_length h,form_length]
    rfl

theorem reconstruct (p : Program) : BetaConv p (form (classify p)) := by
  obtain ⟨k,eq⟩ := canonical (normalize_normal p)
  have path : BetaConv p (form k) := eq ▸ normalize_convert p
  rw [classify_form path]
  exact path

theorem right_inverse (k : Option ℕ) : classify (form k) = k :=
  classify_form (.refl _)

theorem count (p : Program) : Iteration.length p = (classify p).getD 1 :=
  (beta_length (reconstruct p)).trans (form_length _)

theorem exact_iff (p q : Program) : BetaConv p q ↔ classify p = classify q := by
  refine ⟨fun h => classify_form (.trans _ _ _ h (reconstruct q)),fun h => ?_⟩
  have path := reconstruct p
  rw [h] at path
  exact .trans _ _ _ path (.symm _ _ (reconstruct q))

def short (p : Program) := (classify p).isNone

theorem extra_bit (p q : Program) :
    BetaConv p q ↔ Iteration.length p = Iteration.length q ∧ short p = short q := by
  rw [exact_iff,count p,count q,short,short]
  cases classify p <;> cases classify q <;> simp

theorem outside_one (p q : Program) (h : Iteration.length p ≠ 1) :
    BetaConv p q ↔ Iteration.length p = Iteration.length q := by
  rw [exact_iff,count p,count q]
  rw [count p] at h
  cases a : classify p <;> cases b : classify q <;> simp_all

theorem at_one (p : Program) :
    Iteration.length p = 1 ↔
      BetaConv p Iteration.identity ∨ BetaConv p (numeral 1) := by
  change _ ↔ BetaConv p (form none) ∨ BetaConv p (form (some 1))
  rw [count p,exact_iff,exact_iff,right_inverse,right_inverse]
  cases classify p <;> simp

theorem detour : classify twoPlusTwo = some 4 := classify_form two_plus_two

theorem control :
    Iteration.length Iteration.identity = Iteration.length (numeral 1) ∧
      short Iteration.identity ≠ short (numeral 1) := by
  refine ⟨(Iteration.length_numeral 1).symm,fun eq => ?_⟩
  exact Iteration.intensional_boundary.2
    ((extra_bit ..).mpr ⟨(Iteration.length_numeral 1).symm,eq⟩)

end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IterationNormalForms
