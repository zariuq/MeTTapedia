module

public import Mettapedia.Languages.Lean.Spec.OpenCongruence

/-!
# Renaming the arguments of a computation rule

Pattern variables belong to the equation. They are never renamed with
the subject. Under k pattern binders, matching a literal index below k
tests that binder itself. Capturing an expression first removes those
k binders.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

def under (ρ : Nat → Nat) : Nat → Nat → Nat
  | 0 => ρ
  | k+1 => up (under ρ k)

theorem under_injective (h : Function.Injective ρ) (k : Nat) :
    Function.Injective (under ρ k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact up_injective ih

theorem under_fixed (ρ : Nat → Nat) {i k : Nat} (lt : i < k) : under ρ k i = i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ lt))

theorem lower (ρ : Nat → Nat) (k : Nat) (e : Expr) :
    lowerBy k (ren (under ρ k) e) = ren ρ (lowerBy k e) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    have step := ren_inst (under ρ k) e (.sort .zero)
    rw [sort] at step
    rw [lowerBy, under, step, ih, lowerBy]

abbrev Bindings := List (Option Expr) × List (Option VLevel)

def assignment (ρ : Nat → Nat) (s : Bindings) : Bindings :=
  (s.1.map (Option.map (ren ρ)), s.2)

private theorem next {s : Option Bindings} {f g : Bindings → Option Bindings}
    (h : ∀ t, g (assignment ρ t) = (f t).map (assignment ρ)) :
    (s.map (assignment ρ)).bind g = (s.bind f).map (assignment ρ) := by
  cases s with
  | none => rfl
  | some t => exact h t

theorem match_body (h : Function.Injective ρ) (k : Nat) (p e : Expr) (s : Bindings) :
    pmatch k p (ren (under ρ k) e) (assignment ρ s) =
      (pmatch k p e s).map (assignment ρ) := by
  induction p generalizing k e s with
  | bvar i =>
    rw [pmatch, pmatch]
    split
    · next lt =>
      have test := ren_eqB (under_injective h k) e (.bvar i)
      rw [var, under_fixed ρ lt] at test
      rw [test]
      split <;> rfl
    · simp only [assignment, List.getElem?_map]
      cases s.1[i-k]? with
      | none => rfl
      | some o =>
        cases o with
        | some => rfl
        | none =>
          simp only [Option.map_none, Option.map_some, assignment, List.map_set, lower]
  | app f a ihf iha =>
    cases e <;> try rfl
    rw [app, pmatch, pmatch, ihf]
    exact next (iha _ _)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    cases e <;> try rfl
    simp only [lam, pi, pmatch, ihA]
    exact next (ihb (k+1) _)
  | letE A v b ihA ihv ihb =>
    cases e <;> try rfl
    rw [letE, pmatch, pmatch, ihA, next (ihv _ _)]
    exact next (ihb (k+1) _)
  | proj t i x ih =>
    cases e <;> try rfl
    rw [proj, pmatch, pmatch]
    split
    · exact ih _ _ _
    · rfl
  | sort l =>
    cases e <;> try rfl
    rename_i u
    rw [sort, pmatch, pmatch]
    simp only [assignment, Option.map_map]
    rfl
  | const c us =>
    cases e <;> try rfl
    rw [const, pmatch, pmatch]
    split
    · simp only [assignment, Option.map_map]
      rfl
    · rfl
  | lit l =>
    cases e <;> try rfl
    rw [lit, pmatch, pmatch]
    split <;> rfl

theorem slots_default (ρ : Nat → Nat) (σ : List (Option Expr)) (i : Nat) :
    (((σ.map (Option.map (ren ρ))).getD i none).getD (.sort .zero)) =
      ren ρ ((σ.getD i none).getD (.sort .zero)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases σ[i]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem equation_match (h : Function.Injective ρ) (df : Equation) (e : Expr) :
    eqMatch df (ren ρ e) =
      (eqMatch df e).map (fun p => (p.1, p.2.map (ren ρ))) := by
  unfold eqMatch
  obtain ⟨n, body⟩ := stripLams df.lhs
  simp only
  split
  · have eq := match_body h 0 body e (List.replicate n none, List.replicate df.uvars none)
    have empty : assignment ρ (List.replicate n none, List.replicate df.uvars none) =
        (List.replicate n none, List.replicate df.uvars none) := by
      simp only [assignment, List.map_replicate, Option.map_none]
    rw [empty, under] at eq
    rw [eq]
    cases pmatch 0 body e (List.replicate n none, List.replicate df.uvars none) with
    | none => rfl
    | some s =>
      simp only [Option.map_some, assignment, slots_default, List.map_map, Function.comp_def]
  · rfl

theorem telescope_beta (ρ : Nat → Nat) (e : Expr) (xs : List Expr) :
    betaN (ren ρ e) (xs.map (ren ρ)) = ren ρ (betaN e xs) := by
  induction xs generalizing e with
  | nil => cases e <;> rfl
  | cons x xs ih =>
    cases e with
    | lam A b => rw [lam, List.map_cons, betaN, ren_inst, ih, betaN]
    | _ => exact applications ρ _ (x :: xs)

theorem major (ρ : Nat → Nat) (L : List Equation) (e : Expr) :
    majorPat L (ren ρ e) = majorPat L e := by
  unfold majorPat
  rw [spine_head]
  obtain ⟨head, args⟩ := spine e []
  cases head <;> try rfl
  simp only [const, List.length_map]

end Mettapedia.Languages.Lean.Spec.OpenTerms
