module

public import Mettapedia.Languages.Lean.Spec.OpenContexts

/-!
# Renaming comparison questions

A recursive service commutes with the assignment of names when synthesis
and head conversion return the same results in the new coordinates.
In a product, only the codomain reserves a fresh index.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

section Combinators

variable {α β γ : Type} (x : Res α) (f : α → β)

theorem mapped_bind (k : β → Res γ) :
    (x.map f).bind k = x.bind (fun a => k (f a)) := by cases x <;> rfl

theorem mapped_choice (k : β → Res γ) (other : Unit → Res γ) :
    (x.map f).bindElse k other = x.bindElse (fun a => k (f a)) other := by
  cases x <;> rfl

theorem map_after_bind (k : α → Res β) (g : β → γ) :
    (x.bind k).map g = x.bind (fun a => (k a).map g) := by cases x <;> rfl

theorem map_after_choice (k : α → Res β) (other : Unit → Res β) (g : β → γ) :
    (x.bindElse k other).map g =
      x.bindElse (fun a => (k a).map g) (fun u => (other u).map g) := by
  cases x <;> rfl

theorem map_after_else (other : Unit → Res α) :
    (x.orElse other).map f = (x.map f).orElse (fun u => (other u).map f) := by
  cases x <;> rfl

theorem map_twice (g : β → γ) : (x.map f).map g = x.map (fun a => g (f a)) := by
  cases x <;> rfl

theorem map_no : (Res.no : Res α).map f = .no := rfl
theorem map_ok (a : α) : (Res.ok a).map f = .ok (f a) := rfl

theorem map_option (t : Option α) : Res.ofOption (t.map f) = (Res.ofOption t).map f := by
  cases t <;> rfl

theorem map_ite (p : Prop) [Decidable p] (x y : Res α) :
    (if p then x else y).map f = if p then x.map f else y.map f := by split <;> rfl

end Combinators

/-- The two clauses are the interface between consecutive layers of the search. -/
structure Natural (rec : Task → Res Expr) : Prop where
  compare : ∀ {ρ Γ Δ}, Embeds ρ Γ Δ → ∀ e f,
    rec (.synth Δ (ren ρ e) (ren ρ f)) = (rec (.synth Γ e f)).map (ren ρ)
  head : ∀ {ρ Γ Δ}, Embeds ρ Γ Δ → ∀ e,
    rec (.whnfTy Δ (ren ρ e)) = (rec (.whnfTy Γ e)).map (ren ρ)

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}

def product (ρ : Nat → Nat) (p : Expr × Expr) := (ren ρ p.1, ren (up ρ) p.2)

private def asSort : Res Expr → Res VLevel
  | .ok (.sort u) => .ok u
  | .out => .out
  | _ => .no

private def asPi : Res Expr → Res (Expr × Expr)
  | .ok (.forallE A B) => .ok (A, B)
  | .out => .out
  | _ => .no

theorem Natural.sortOf (h : Natural rec) (w : Embeds ρ Γ Δ) (e : Expr) :
    toSort rec Δ (ren ρ e) = toSort rec Γ e := by
  have cmp (t : Expr) : asSort (rec (.whnfTy Δ (ren ρ t))) = asSort (rec (.whnfTy Γ t)) := by
    rw [h.head w]
    cases rec (.whnfTy Γ t) with
    | ok ty => cases ty <;> rfl
    | _ => rfl
  cases e <;> first | rfl | exact cmp _

theorem Natural.piOf (h : Natural rec) (w : Embeds ρ Γ Δ) (e : Expr) :
    toPi rec Δ (ren ρ e) = (toPi rec Γ e).map (product ρ) := by
  have cmp (t : Expr) : asPi (rec (.whnfTy Δ (ren ρ t))) =
      (asPi (rec (.whnfTy Γ t))).map (product ρ) := by
    rw [h.head w]
    cases rec (.whnfTy Γ t) with
    | ok ty =>
      cases ty <;> try rfl
      simp only [Res.map, Res.bind, pi, asPi, product]
    | _ => rfl
  cases e <;> first | exact cmp _ | rw [pi]; rfl

theorem Natural.convert (h : Natural rec) (w : Embeds ρ Γ Δ) (s t : Expr) :
    conv rec Δ (ren ρ s) (ren ρ t) = conv rec Γ s t := by
  simp only [conv, ren_eqB w.inj, h.compare w, mapped_bind, h.sortOf w]

theorem Natural.typed (h : Natural rec) (w : Embeds ρ Γ Δ) (e T : Expr) :
    typedAt rec Δ (ren ρ e) (ren ρ T) = typedAt rec Γ e T := by
  simp only [typedAt, h.compare w, mapped_bind, h.convert w]

theorem Natural.argument (h : Natural rec) (w : Embeds ρ Γ Δ) (T a b : Expr) :
    argJ rec Δ (ren ρ T) (ren ρ a) (ren ρ b) = (argJ rec Γ T a b).map (ren ρ) := by
  simp only [argJ, h.piOf w, h.compare w, mapped_bind, product, h.convert w,
    ren_inst, map_after_bind, map_twice]

theorem Natural.stepArgument (h : Natural rec) (w : Embeds ρ Γ Δ) (T a S : Expr) :
    argStepJ rec Δ (ren ρ T) (ren ρ a) (ren ρ S) =
      (argStepJ rec Γ T a S).map (ren ρ) := by
  simp only [argStepJ, h.piOf w, mapped_bind, product, h.convert w, ren_inst,
    map_after_bind, map_twice]

theorem Natural.proposition (h : Natural rec) (w : Embeds ρ Γ Δ) (e : Expr) :
    isProp U rec Δ (ren ρ e) = isProp U rec Γ e := by
  simp only [isProp, h.compare w, mapped_bind, h.sortOf w]

theorem Natural.numeral (h : Natural rec) (w : Embeds ρ Γ Δ) (n : Nat) :
    natLitOK ext E rec Δ n = natLitOK ext E rec Γ n := by
  have zero := h.typed w NatLitArith.zeroE NatLitArith.natE
  have succ := h.typed w NatLitArith.succC (.forallE NatLitArith.natE NatLitArith.natE)
  simp only [NatLitArith.zeroE, NatLitArith.succC, NatLitArith.natE, const, pi] at zero succ
  simp only [natLitOK, NatLitArith.zeroE, NatLitArith.natE, NatLitArith.succC, zero, succ]

theorem Natural.string (h : Natural rec) (w : Embeds ρ Γ Δ) (s : String) :
    strLitOK ext E safety rec Δ s = strLitOK ext E safety rec Γ s := by
  have val := strLitToConstructor_closed s 0
  have cmp := h.compare w (strLitToConstructor s) (strLitToConstructor s)
  rw [closed ρ val] at cmp
  have cv (t : Expr) := h.convert w t (.const stringName [])
  simp only [const] at cv
  simp only [strLitOK, cmp, mapped_bind, cv]

theorem spine_ren (ρ : Nat → Nat) (e : Expr) (args : List Expr) :
    spine (ren ρ e) (args.map (ren ρ)) =
      (ren ρ (spine e args).1, (spine e args).2.map (ren ρ)) := by
  induction e generalizing args with
  | app f a ih _ => exact ih (a :: args)
  | _ => rfl

theorem spine_head (ρ : Nat → Nat) (e : Expr) :
    spine (ren ρ e) [] = (ren ρ (spine e []).1, (spine e []).2.map (ren ρ)) :=
  spine_ren ρ e []

theorem applications (ρ : Nat → Nat) (e : Expr) (args : List Expr) :
    (ren ρ e).appN (args.map (ren ρ)) = ren ρ (e.appN args) := by
  induction args generalizing e with
  | nil => rfl
  | cons a as ih => exact ih (.app e a)

end Mettapedia.Languages.Lean.Spec.OpenTerms
