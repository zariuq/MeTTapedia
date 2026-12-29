module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDomains
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPaths

/-!
# Agreement of domains along a declared telescope

Only an actual prefix ending at a product needs a comparison.
The domain may follow a path through different universes. No
condition is imposed on applications after the last binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters Through)
open TypedProjection (Typed Equivalent)
open _root_.Lean (DefinitionSafety)

namespace TypedSpine

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f x T A B : Expr} {ds xs : List Expr}

open TypeGeneration (Path)

def DeclaredDomains (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f T : Expr) :=
  ∀ ⦃xs A B C D⦄, Parameters T xs (.forallE A B) →
    Revision.Derives t U s Γ (f.appN xs) (f.appN xs) (.forallE A B) →
    Revision.Derives t U s Γ (f.appN xs) (f.appN xs) (.forallE C D) →
    Path t U s Γ A C

theorem equivalent_path (eq : Equivalent t U s Γ A B) : Path t U s Γ A B := by
  cases eq with
  | same => exact .same
  | atSort step => exact .one step

theorem Domains.declared (ok : Domains t U s Γ f) : DeclaredDomains t U s Γ f T := by
  intro xs A B C D _ left right
  exact equivalent_path (ok xs left right)

theorem DeclaredDomains.apply (ok : DeclaredDomains t U s Γ f (.forallE A B)) (x : Expr) :
    DeclaredDomains t U s Γ (.app f x) (B.inst x) :=
  fun ⦃_ _ _ _ _⦄ more => ok (.apply more)

theorem DeclaredDomains.argument (ok : DeclaredDomains t U s Γ f (.forallE A B))
    (seen : Spine t U s Γ (f.appN (x :: xs))) (rigid : ∀ a b, f ≠ .lam a b)
    (fn : Revision.Derives t U s Γ f f (.forallE A B)) : Revision.Derives t U s Γ x x A := by
  obtain ⟨_,_,other,arg⟩ := seen.product rigid
  exact (ok .start fn other).symm.cast arg

theorem DeclaredDomains.walk (ok : DeclaredDomains t U s Γ f T)
    (seen : Spine t U s Γ (f.appN xs)) (rigid : ∀ a b, f ≠ .lam a b)
    (fn : Revision.Derives t U s Γ f f T) (path : Parameters T xs A) :
    Through (Typed t U s Γ) i T xs A := by
  induction path generalizing f i with
  | start => exact .stop
  | @apply a b x y ys _ ih =>
    have arg := ok.argument seen rigid fn
    exact .enter arg (ih (ok.apply x) seen (by nofun) (.appDF fn arg))

theorem DeclaredDomains.supplied {v : Expr}
    (ok : DeclaredDomains t U s Γ f (Expr.forallTel ds T))
    (seen : Spine t U s Γ (f.appN xs)) (rigid : ∀ a b, f ≠ .lam a b)
    (fn : Revision.Derives t U s Γ f f (Expr.forallTel ds T))
    (inside : i < ds.length) (hit : xs[i]? = some v) :
    ∃ a b, Parameters (Expr.forallTel ds T) (xs.take i) (.forallE a b) ∧
      Revision.Derives t U s Γ v v a := by
  induction xs generalizing f ds T i with
  | nil => simp at hit
  | cons x xs ih =>
    cases ds with
    | nil => cases inside
    | cons a ds =>
      rw [Expr.forallTel_cons] at ok fn ⊢
      have typed := ok.argument seen rigid fn
      cases i with
      | zero =>
        cases hit
        exact ⟨_,_,.start,typed⟩
      | succ i =>
        have rest := ok.apply x
        have app := Revision.Derives.appDF fn typed
        rw [ProjectionSpelling.specialize] at rest app
        obtain ⟨d,b,slot,arg⟩ := ih rest seen (by nofun) app
          (by rw [Expr.length_instTel]; exact Nat.lt_of_succ_lt_succ inside) hit
        rw [List.take_succ_cons]
        refine ⟨d,b,.apply ?_,arg⟩
        rwa [ProjectionSpelling.specialize]

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
