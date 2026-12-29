module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineProjections

/-!
# Shared parameters of a type and its constructor

The constructor can present the same parameters at convertible
domains. Each pair is compared before the actual argument is known.
After opening both domains with that argument, the next pair again
lives in one context. No index is consumed by this process.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters Through)
open TypedProjection (Typed Equivalent Row)
open RecordEta (typeOf)
open Check (StructRec)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

inductive Pairing (t : Theory) (U : Nat) (s : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Nat → Prop
  | stop {Γ a b} : Pairing t U s Γ a b 0
  | next {Γ a b x y n} :
      Equivalent t U s Γ a b → Pairing t U s (.cdecl a :: Γ) x y n →
      Pairing t U s Γ (.forallE a x) (.forallE b y) (n+1)

variable {t : Theory} {U i j k n : Nat} {s : DefinitionSafety} {Γ Δ Ξ : List LocalDecl}
    {f x y z v T A B C : Expr} {ps is ds xs : List Expr} {owner : Name}
    {ls : List VLevel} {r : StructRec}

theorem Pairing.common (ds : List Expr) (x y : Expr) :
    Pairing t U s Γ (Expr.forallTel ds x) (Expr.forallTel ds y) ds.length := by
  induction ds generalizing Γ with
  | nil => exact .stop
  | cons _ _ ih => exact .next .same ih

theorem Pairing.supply (pair : Pairing t U s Δ B C n) (closed : EnvClosed t.visible t.equations)
    (arg : Revision.Derives t U s Γ v v A) (bind : InstCtx Γ (.cdecl A) v k Δ Ξ) :
    Pairing t U s Ξ (B.inst v k) (C.inst v k) n := by
  induction pair generalizing k Ξ with
  | stop => exact .stop
  | next eqv _ ih =>
    refine .next ?_ (ih bind.succ)
    cases eqv with
    | same => exact .same
    | atSort eq => exact .atSort (eq.supply closed (d := .cdecl A) arg bind)

theorem Pairing.parameters (pair : Pairing t U s Γ A B n) (closed : EnvClosed t.visible t.equations)
    (rigid : ∀ a b, f ≠ .lam a b) (agree : DeclaredDomains t U s Γ f A)
    (fn : Revision.Derives t U s Γ f f A) (seen : Spine t U s Γ (f.appN ps))
    (size : ps.length = n) :
    ∃ z, Through (Typed t U s Γ) i B ps z := by
  induction ps generalizing f A B n i with
  | nil => exact ⟨_,.stop⟩
  | cons v ps ih =>
    subst n
    cases pair with
    | next eqv rest =>
      have arg := agree.argument seen rigid fn
      obtain ⟨z,tail⟩ := ih (f := .app f v) (i := i+1) (rest.supply closed arg .zero)
        (by nofun) (agree.apply v) (.appDF fn arg) seen rfl
      exact ⟨z,.enter (eqv.change arg) tail⟩

def Shared (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) :=
  ∃ T, DeclaredDomains t U s Γ (.const owner ls) T ∧
    Revision.Derives t U s Γ (.const owner ls) (.const owner ls) T ∧
    Pairing t U s Γ T (r.ctorTy.instL ls) r.nP

theorem Shared.parameters (shared : Shared t U s Γ owner r ls)
    (closed : EnvClosed t.visible t.equations) (row : Row t U s Γ owner r ls ps is)
    (seen : Spine t U s Γ (typeOf owner ls (ps ++ is)))
    (used : Parameters (r.ctorTy.instL ls) ps C) :
    Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) ps C := by
  obtain ⟨T,agree,fn,pairing⟩ := shared
  rw [typeOf,Expr.appN_append] at seen
  have prefixSeen : Spine t U s Γ ((Expr.const owner ls).appN ps) := seen.initial
  obtain ⟨_,path⟩ := pairing.parameters (i := 0) closed (by nofun) agree fn prefixSeen row.params
  obtain rfl := used.unique (ReadbackApplications.forget path)
  exact path

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
