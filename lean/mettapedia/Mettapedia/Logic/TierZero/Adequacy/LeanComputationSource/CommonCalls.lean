module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications

/-!
# Transporting arguments at an explicit common signature

A worker whose result is independent of its arguments has an ordinary
curried type. At that type, application congruence and transitivity
suffice for all its arguments. Without this explicit signature,
the application types can be recovered either by uniqueness or
by structural generation with replaceable operands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypedSpine (Replaces Coherence Signature)
open ReadbackTerms (Entered)
open NatLitArith (natE)
open _root_.Lean (DefinitionSafety Name)

namespace CommonCalls

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g x y z A B R : Expr} {P : Name → Prop} {As xs ys : List Expr}

def arrows : List Expr → Expr → Expr
  | [], R => R
  | A :: As, R => .forallE A (arrows As R).lift

inductive Arguments (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    List Expr → List Expr → List Expr → Prop
  | nil : Arguments t U s Γ [] [] []
  | next {A x y : Expr} {As xs ys : List Expr} : Revision.Derives t U s Γ x y A → Arguments t U s Γ As xs ys →
      Arguments t U s Γ (A :: As) (x :: xs) (y :: ys)

theorem Arguments.apply (args : Arguments t U s Γ As xs ys)
    (fn : Revision.Derives t U s Γ f g (arrows As R)) :
    Revision.Derives t U s Γ (f.appN xs) (g.appN ys) R := by
  induction args generalizing f g with
  | nil => exact fn
  | @next A x y As xs ys first _ ih =>
    rw [arrows] at fn
    have next := Revision.Derives.appDF fn first
    rw [Expr.lift,Expr.inst_lift_self] at next
    exact ih next

theorem Arguments.replace (args : Arguments t U s Γ As xs ys) (ok : Coherence t U s Γ) :
    List.Forall₂ (Replaces t U s Γ) xs ys := by
  induction args with
  | nil => exact .nil
  | next first _ ih => exact .cons (ok.compare first) ih

def Replaceable (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :=
  ∀ ⦃x y⦄, Revision.Derives t U s Γ x y A → Replaces t U s Γ x y

theorem Arguments.replace_at (args : Arguments t U s Γ As xs ys)
    (allowed : ∀ A ∈ As, Replaceable t U s Γ A) : List.Forall₂ (Replaces t U s Γ) xs ys := by
  induction args with
  | nil => exact .nil
  | next first _ ih =>
    exact .cons (allowed _ List.mem_cons_self first) (ih (fun _ h => allowed _ (.tail _ h)))

inductive Worker (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) (As : List Expr) (R : Expr) : Prop
  | typed : Revision.Derives t U s Γ f f (arrows As R) → Worker t U s Γ f As R
  | inferred {P : Name → Prop} :
      Signature t s → Entered .introduced U P t s Γ → Coherence t U s Γ → Worker t U s Γ f As R
  | generated {P : Name → Prop} :
      TypeGeneration.Generation t s → Entered .introduced U P t s Γ →
      (∀ A ∈ As, Replaceable t U s Γ A) → Worker t U s Γ f As R

theorem Worker.change (worker : Worker t U s Γ f As R)
    (closed : EnvClosed t.visible t.equations) (args : Arguments t U s Γ As xs ys)
    (known : Revision.Derives t U s Γ (f.appN ys) z R) :
    Revision.Derives t U s Γ (f.appN xs) z R := by
  cases worker with
  | typed fn => exact (args.apply fn).trans known
  | inferred signature entered agreement =>
    exact (Replaces.arguments closed signature entered agreement (.same f) (args.replace agreement)).use known
  | generated ok entered allowed =>
    exact (ok.replace_spine entered (.same f) (args.replace_at allowed)).use known

theorem Worker.unary (worker : Worker t U s Γ f [natE] R)
    (closed : EnvClosed t.visible t.equations) : NumericArguments.Unary t U s Γ f R :=
  fun _ _ _ arg known => worker.change closed (.next arg .nil) known

theorem Worker.binary (worker : Worker t U s Γ f [natE,natE] R)
    (closed : EnvClosed t.visible t.equations) : NumericArguments.Binary t U s Γ f R :=
  fun _ _ _ _ _ first second known => worker.change closed (.next first (.next second .nil)) known

theorem arrows_lift (As : List Expr) (R : Expr) :
    (arrows As R).lift = arrows (As.map Expr.lift) R.lift := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    rw [arrows,List.map_cons,arrows,← ih]
    change Expr.forallE _ (((arrows As R).liftN 1 0).liftN 1 1) =
      Expr.forallE _ (((arrows As R).liftN 1 0).liftN 1 0)
    rw [Expr.liftN_liftN_merge _ _ _ _ _ (by decide) (by decide),
      Expr.liftN_liftN_merge _ _ _ _ _ (by decide) (by decide)]

theorem under_binder (closed : EnvClosed t.visible t.equations)
    (typed : Revision.Derives t U s Γ f g (arrows As R)) (d : LocalDecl) :
    Revision.Derives t U s (d :: Γ) f.lift g.lift (arrows (As.map Expr.lift) R.lift) := by
  rw [← arrows_lift]
  exact typed.weak closed d

end CommonCalls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
