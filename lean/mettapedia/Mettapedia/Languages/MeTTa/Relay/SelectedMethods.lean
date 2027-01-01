module

public import Mettapedia.TypeTheory.IndexedPolynomialInduction

/-!
# Dependent elimination at a restricted index

Specify methods only at the selected indices of an indexed polynomial.
Every recursive position keeps its actual child index. A hypothesis at
that position can be used if the child satisfies the restriction.

The implementation below transports this algebra to an ordinary total
motive by case analysis on the index. The displayed value at an excluded
index is immaterial. The equivalence applies to the entire dependent
family of methods and to their values after recursive evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.SelectedMethods

open Mettapedia.TypeTheory IndexedPolynomial

universe b i s p v
variable {B : Type b} {I : B → Type i} {P : IndexedPolynomial.{b,i,s,p} B I}

/- For constructor patterns the decision is on the outer constructor
only. No comparison of the (possibly functional) fields is needed. -/
variable (select : ∀ b, I b → Prop)
  (C : ∀ b (i : I b), Fix P b i → select b i → Type v)

abbrev Question (b : B) (i : I b) (t : Fix P b i) :=
  ∀ h : select b i, C b i t h

/-- The selected constructor methods receive only conditional access
to the results at their recursive arguments. -/
abbrev Methods := Algebra.Displayed (Algebra.initial P) (Question select C)

variable [dec : ∀ b, DecidablePred (select b)]

def Target (b : B) (i : I b) (t : Fix P b i) : Type v :=
  if h : select b i then C b i t h else PUnit

def expose {b : B} {i : I b} (t : Fix P b i) :
    Target select C b i t ≃ Question select C b i t := by
  by_cases h : select b i
  · rw [Target, dite_eq_left h]
    exact ⟨fun answer _ => answer, fun f => f h, fun _ => rfl, fun _ => rfl⟩
  · rw [Target, dite_eq_right h]
    exact ⟨fun _ bad => (h bad).elim, fun _ => .unit, fun _ => rfl,
      fun _ => funext fun bad => (h bad).elim⟩

theorem excluded {b : B} {i : I b} (t : Fix P b i) (apart : ¬select b i) :
    Subsingleton (Target select C b i t) := by
  rw [Target, dite_eq_right apart]
  infer_instance

abbrev Total := Algebra.Displayed (Algebra.initial P) (Target select C)

def compile (m : Methods select C) : Total select C where
  act b i shape children ih :=
    (expose select C ((Algebra.initial P).act b i ⟨shape, children⟩)).symm
      (m.act b i shape children (fun r => expose select C (children r) (ih r)))

def read (n : Total select C) : Methods select C where
  act b i shape children ih :=
    expose select C ((Algebra.initial P).act b i ⟨shape, children⟩)
      (n.act b i shape children (fun r => (expose select C (children r)).symm (ih r)))

theorem read_compile (m : Methods select C) : read select C (compile select C m) = m := by
  cases m with
  | mk act =>
    unfold read compile
    congr 1
    funext b i shape children ih
    simp

theorem compile_read (n : Total select C) : compile select C (read select C n) = n := by
  cases n with
  | mk act =>
    unfold read compile
    congr 1
    funext b i shape children ih
    simp

def methodEquiv : Methods select C ≃ Total select C :=
  ⟨compile select C, read select C, read_compile select C, compile_read select C⟩

/-- Both evaluations recurse on the same polynomial. One calls the
local methods with conditional hypotheses, the other first constructs
the ordinary motive and computes its constructor methods. -/
theorem evaluation (m : Methods select C) (b : B) (i : I b) (t : Fix P b i) :
    expose select C t ((compile select C m).initialSection.toFun b i t) =
      m.initialSection.toFun b i t := by
  induction t with
  | @roll i shape children ih =>
    rw [Algebra.Displayed.initialSection_roll, Algebra.Displayed.initialSection_roll]
    exact (Equiv.apply_symm_apply
      (expose select C ((Algebra.initial P).act b i ⟨shape, children⟩)) _).trans
      (congrArg (m.act b i shape children) (funext ih))

theorem at_selected (m : Methods select C) (b : B) (i : I b) (t : Fix P b i)
    (h : select b i) :
    expose select C t ((compile select C m).initialSection.toFun b i t) h =
      m.initialSection.toFun b i t h :=
  congrFun (evaluation select C m b i t) h

omit dec in
/-- An edit may change a method on hypothetical inputs. It preserves
all answers exactly when it preserves each application on the child
answers actually reached by the original section. -/
theorem revision (m n : Methods select C) :
    (∀ b i t, m.initialSection.toFun b i t = n.initialSection.toFun b i t) ↔
      ∀ b i (s : P.Shape b i) (xs : ∀ r, Fix P b (P.next s r)),
        m.act b i s xs (fun r => m.initialSection.toFun b _ (xs r)) =
        n.act b i s xs (fun r => m.initialSection.toFun b _ (xs r)) := by
  constructor
  · intro eq b i s xs
    have same := eq b i (.roll s xs)
    rw [Algebra.Displayed.initialSection_roll, Algebra.Displayed.initialSection_roll] at same
    exact same.trans (congrArg (n.act b i s xs) (funext fun r => (eq b _ (xs r)).symm))
  · intro eq b i t
    induction t with
    | @roll j s xs ih =>
      rw [Algebra.Displayed.initialSection_roll, Algebra.Displayed.initialSection_roll, eq]
      exact congrArg (n.act b j s xs) (funext ih)

end Mettapedia.Languages.MeTTa.Relay.SelectedMethods
