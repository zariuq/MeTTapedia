module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedProjection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpelling

/-!
# Recovering a declared telescope from an application

The two coherence conditions below concern products at partial
applications of a fixed head. Agreement of the domains suffices to
check all the arguments of a given prefix. Separating a product from
a family application also determines how many arguments a constructor
must have when its result is a family application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters Through)
open TypedProjection (Typed Equivalent)
open RecordEta (typeOf)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

def Domains (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f : Expr) :=
  ∀ (ps : List Expr) ⦃A B C D⦄,
    Revision.Derives t U s Γ (f.appN ps) (f.appN ps) (.forallE A B) →
    Revision.Derives t U s Γ (f.appN ps) (f.appN ps) (.forallE C D) →
    Equivalent t U s Γ A C

/-- Only the result family of this constructor matters when detecting
partial and over-applied constructors. -/
def Disjoint (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f : Expr) (owner : Name) :=
  ∀ (ps : List Expr) ⦃A B ls xs⦄,
    Revision.Derives t U s Γ (f.appN ps) (f.appN ps) (.forallE A B) →
    ¬ Revision.Derives t U s Γ (f.appN ps) (f.appN ps) (typeOf owner ls xs)

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f x T A B : Expr} {ds xs ys zs : List Expr} {owner : Name} {ls us : List VLevel}

theorem Domains.apply (ok : Domains t U s Γ f) (x : Expr) : Domains t U s Γ (.app f x) :=
  fun ps => ok (x :: ps)

theorem Disjoint.apply (ok : Disjoint t U s Γ f owner) (x : Expr) : Disjoint t U s Γ (.app f x) owner :=
  fun ps => ok (x :: ps)

theorem Spine.domain (seen : Spine t U s Γ (f.appN (x :: xs)))
    (rigid : ∀ a b, f ≠ .lam a b) (agree : Domains t U s Γ f)
    (fn : Revision.Derives t U s Γ f f (.forallE A B)) : Revision.Derives t U s Γ x x A := by
  obtain ⟨_,_,other,arg⟩ := seen.product rigid
  exact (agree [] other fn).change arg

theorem Spine.walk (seen : Spine t U s Γ (f.appN xs))
    (rigid : ∀ a b, f ≠ .lam a b) (agree : Domains t U s Γ f)
    (fn : Revision.Derives t U s Γ f f A) (path : Parameters A xs B) :
    Through (Typed t U s Γ) i A xs B := by
  induction path generalizing f i with
  | start => exact .stop
  | @apply a b x y ys _ ih =>
    have arg := seen.domain rigid agree fn
    exact .enter arg (ih seen (by nofun) (agree.apply x) (.appDF fn arg))

theorem Spine.complete (seen : Spine t U s Γ (f.appN xs))
    (rigid : ∀ a b, f ≠ .lam a b) (agree : Domains t U s Γ f) (separate : Disjoint t U s Γ f owner)
    (fn : Revision.Derives t U s Γ f f (Expr.forallTel ds (typeOf owner us ys)))
    (obj : Revision.Derives t U s Γ (f.appN xs) (f.appN xs) (typeOf owner ls zs)) :
    xs.length = ds.length ∧
      ∃ z, Through (Typed t U s Γ) i (Expr.forallTel ds (typeOf owner us ys)) xs z := by
  induction xs generalizing f i ds ys with
  | nil =>
    cases ds with
    | nil => exact ⟨rfl,_,.stop⟩
    | cons => exact (separate [] fn obj).elim
  | cons x xs ih =>
    cases ds with
    | nil =>
      obtain ⟨_,_,product,_⟩ := seen.product rigid
      exact (separate [] product fn).elim
    | cons d ds =>
      rw [Expr.forallTel_cons] at fn ⊢
      have arg := seen.domain rigid agree fn
      have next := Revision.Derives.appDF fn arg
      rw [ProjectionSpelling.specialize,typeOf,Expr.inst_appN] at next
      obtain ⟨size,z,path⟩ := ih (f := .app f x) (ds := Expr.instTel x 0 ds)
        (ys := ys.map (fun v => v.inst x ds.length)) (i := i+1) seen (by nofun) (agree.apply x)
        (separate.apply x) (by simpa only [typeOf,Expr.inst,Nat.zero_add] using next) obj
      rw [Expr.length_instTel] at size
      refine ⟨congrArg Nat.succ size,z,.enter arg ?_⟩
      rw [ProjectionSpelling.specialize,typeOf,Expr.inst_appN,Nat.zero_add]
      exact path

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
