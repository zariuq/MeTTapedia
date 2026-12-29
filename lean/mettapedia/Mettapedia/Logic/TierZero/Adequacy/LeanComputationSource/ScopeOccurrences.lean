module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExpressionSyntax
public import Mettapedia.OSLF.Syntax.Strengthening
import all Init.Data.Repr
import all Lean.Level

/-!
# Which earlier fields have to be projected

A field can be passed over without a projection exactly when the
remaining telescope ignores its binder. This compares the Lean
index test with weakening in the higher-order signature. The more
precise invariant counts occurrences, including repeated uses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ScopeOccurrences

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {x : Var Γ expr} {k : Nat}
    {env : Scope B Γ} {e : Spec.Expr} {t : T B Γ expr}

/-- Count positions, also when the same subterm supplies two children. -/
def uses : Spec.Expr → Nat → Nat
  | .bvar i, k => if i == k then 1 else 0
  | .sort _, _ | .lit _, _ | .const .., _ => 0
  | .app f a, k => uses f k + uses a k
  | .lam a b, k | .forallE a b, k => uses a k + uses b (k+1)
  | .letE a v b, k => uses a k + uses v k + uses b (k+1)
  | .proj _ _ a, k => uses a k

theorem absent (e : Spec.Expr) (k : Nat) :
    uses e k = 0 ↔ e.hasLooseBVar k = false := by
  induction e generalizing k with
  | bvar => simp [uses, Spec.Expr.hasLooseBVar]
  | app _ _ f a | lam _ _ f a | forallE _ _ f a =>
    simp only [uses, Spec.Expr.hasLooseBVar, Nat.add_eq_zero_iff, f, a, Bool.or_eq_false_iff]
  | letE _ _ _ a v b =>
    simp only [uses, Spec.Expr.hasLooseBVar, Nat.add_eq_zero_iff, a, v, b, Bool.or_eq_false_iff]
  | proj _ _ _ p => exact p _
  | _ => exact iff_of_true rfl rfl

abbrev count (x : Var Γ expr) (a : T B Γ s) :=
  countVar (S := ParametricSource.ParameterTerms Terms B) x a

/-- Only references to the tracked local may contribute occurrences.
An external constant cannot introduce another use of the local. -/
structure Tracks (env : Scope B Γ) (x : Var Γ expr) (k : Nat) : Prop where
  localAt : ∀ i t, env.localAt i = some t → count x t = if i == k then 1 else 0
  sorts : ∀ l, count x (env.universeAt l) = 0
  constants : ∀ c ls, count x (env.constantAt c ls) = 0
  names : ∀ c, count x (env.recordAt c).1 = 0
  owners : ∀ c, count x (env.recordAt c).2 = 0
  literals : ∀ l, count x (env.literalAt l) = 0

theorem weakened (x : Var Γ expr) (a : T B Γ s) :
    count (.succ x) (under a) = count x a :=
  countVar_rename_of_reflect (S := ParametricSource.ParameterTerms Terms B)
    (fun _ v => .succ v) x (fun _ _ => rfl) a

theorem fresh (a : T B Γ s) : count .zero (under a) = 0 :=
  countVar_zero_of_weaken (S := ParametricSource.ParameterTerms Terms B) a

theorem newest (env : Scope B Γ) : Tracks env.push .zero 0 := by
  constructor
  · intro i t h
    cases i with
    | zero =>
      cases h
      rfl
    | succ i =>
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact fresh v
  all_goals intros; exact fresh _

theorem Tracks.push (p : Tracks env x k) : Tracks env.push (.succ x) (k+1) := by
  constructor
  · intro i t h
    cases i with
    | zero =>
      cases h
      rfl
    | succ i =>
      obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [weakened, p.localAt i v found]
      simp
  · exact fun _ => (weakened _ _).trans (p.sorts _)
  · exact fun _ _ => (weakened _ _).trans (p.constants _ _)
  · exact fun _ => (weakened _ _).trans (p.names _)
  · exact fun _ => (weakened _ _).trans (p.owners _)
  · exact fun _ => (weakened _ _).trans (p.literals _)

theorem position (x : Var Γ expr) (n : Nat) :
    count (B := B) x (Scope.position n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count (B := B) x (Scope.position n) + 0 = 0
    exact ih


theorem written (track : Tracks env x k) (seen : env.write e = some t) :
    count x t = uses e k := by
  induction e generalizing Γ k with
  | bvar i => exact track.localAt i t seen
  | sort l =>
    cases seen
    exact track.sorts l
  | const c ls =>
    cases seen
    exact track.constants c ls
  | lit l =>
    cases seen
    exact track.literals l
  | app f a ihf iha =>
    simp only [Scope.write, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at seen
    obtain ⟨p, hp, q, hq, rfl⟩ := seen
    exact congrArg₂ Nat.add (ihf track hp) (iha track hq)
  | lam a b iha ihb | forallE a b iha ihb =>
    simp only [Scope.write, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at seen
    obtain ⟨p, hp, q, hq, rfl⟩ := seen
    exact congrArg₂ Nat.add (iha track hp) (ihb track.push hq)
  | letE a v b iha ihv ihb =>
    simp only [Scope.write, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at seen
    obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := seen
    change count x q + (count x p + count (.succ x) r) = uses a k + uses v k + uses b (k+1)
    rw [iha track hp, ihv track hq, ihb track.push hr, Nat.add_left_comm, Nat.add_assoc]
  | proj c i a ih =>
    simp only [Scope.write, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at seen
    obtain ⟨p, hp, rfl⟩ := seen
    change count x (env.recordAt c).1 + (count x (env.recordAt c).2 +
      (count (B := B) x (Scope.position i) + count x p)) = uses a k
    rw [track.names, track.owners, position, ih track hp, Nat.zero_add, Nat.zero_add, Nat.zero_add]

theorem occurrences {w : T B (expr :: Γ) expr} (seen : env.push.write e = some w) :
    holeCount (S := ParametricSource.ParameterTerms Terms B) w = uses e 0 :=
  written (newest env) seen

/-- An ignored binder in the authored clause is exactly an absent index
in the dependent telescope. This holds even with external open terms. -/
theorem skipped_iff {w : T B (expr :: Γ) expr} (seen : env.push.write e = some w) :
    (∃ q, under q = w) ↔ e.hasLooseBVar 0 = false :=
  (exists_unweaken_iff (S := ParametricSource.ParameterTerms Terms B) w).trans <|
    (occurrences seen).symm ▸ absent e 0

theorem repeated (env : Scope B Γ) :
    let e := Spec.Expr.lam (.bvar 0) (.app (.bvar 1) (.bvar 0))
    ∃ w, env.push.write e = some w ∧
      holeCount (S := ParametricSource.ParameterTerms Terms B) w = 2 := by
  exact ⟨_, rfl, rfl⟩

end ScopeOccurrences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
