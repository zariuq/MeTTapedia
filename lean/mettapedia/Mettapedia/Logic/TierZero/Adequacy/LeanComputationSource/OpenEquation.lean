module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleLookup

/-!
# Forming a primitive equation under local binders

A source typing judgment is carried through the open telescope.
Each binder requires the domain at a sort. Each leaf requires the
actual premises of a primitive computation. This construction can
be used before the new equation is available as a conversion rule.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open PrimitiveEquation (Input Row)
open _root_.Lean (Name)

namespace OpenEquation

noncomputable section

open CodedDerivations FamilyFormation JudgmentsWithProofs
open FamilyFormation.WrittenOut
open scoped CodedDerivations.Values

variable {N : Type} {M : Places N} {U : Nat} {D : Book N} {old : Library N}
    {Γ : List LocalDecl} {u v : VLevel} {x y A B : Expr} {i : Nat}

def Has (M : Places N) (D : Book N) (old : Library N) (U : Nat)
    (Γ : List LocalDecl) (x A : Expr) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs⦄, Extension (D.scope M U) env hs Γ →
    Compared old env hs x x A

def Proves (M : Places N) (D : Book N) (old : Library N) (U : Nat)
    (Γ : List LocalDecl) (x y A : Expr) :=
  ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs⦄, Extension (D.scope M U) env hs Γ →
    Spelled env x y A (Input old hs)

theorem slot (atVar : LocalTyLookup Γ i A) : Has M D old U Γ (.bvar i) A :=
  fun _ _ _ path => (aligned path).variableAt atVar

theorem constant {n : Name} {ls : List VLevel}
    (given : Imported old (D.scope M U) (context N U) n ls ls A) :
    Has M D old U Γ (.const n ls) A :=
  fun _ _ _ path => ConversionLibrary.reuse path (given.source M (ContextualAssumptions.initial _ _))

theorem sort (valid : u.WF U) : Has M D old U Γ (.sort u) (.sort (.succ u)) := by
  intro Ω env hs path
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have formed := (FieldSorting.sort_use hs noSorts
    (two (kernel! (env.universeAt u)) (kernel! (env.universeAt u)))).mp
    ((FieldSorting.rules closed I).1 _ _ _ hs) (ConversionLibrary.levelEq (M := M) path rfl valid valid rfl)
  refine ⟨_,_,_,rfl,rfl,?_,formed⟩
  rw [Scope.write,ConversionLibrary.successor (M := M) path rfl]
  rfl

theorem product (dom : Has M D old U Γ A (.sort u))
    (body : Has M D old U (.cdecl A :: Γ) B (.sort v)) :
    Has M D old U Γ (.forallE A B) (.sort (.imax u v)) := by
  intro Ω env hs path
  have typed := dom path
  obtain ⟨w,_,read,_⟩ := typed.at_sort
  exact typed.product ⟨w,read,body (path.next read)⟩ (ConversionLibrary.product (M := M) path rfl u v)

theorem app (fn : Has M D old U Γ x (.forallE A B)) (arg : Has M D old U Γ y A) :
    Has M D old U Γ (.app x y) (B.inst y) :=
  fun _ _ _ path => (fn path).app (arg path)

theorem binder (ordered : (old.map Prod.fst).Nodup) (dom : Has M D old U Γ A (.sort u))
    (body : Proves M D old U (.cdecl A :: Γ) x y B) :
    Proves M D old U Γ (.lam A x) (.lam A y) (.forallE A B) := by
  intro Ω env hs path
  obtain ⟨a,_,word,other,typed⟩ := (dom path).at_sort
  obtain rfl := Option.some.inj (word.symm.trans other)
  obtain ⟨l,r,t,first,second,ty,given⟩ := body (path.next word)
  refine ⟨Scope.lam a l,Scope.lam a r,AppliedFamily.field a t,?_,?_,?_,
    .binder (MixedAnswers.observe M ordered (fun _ m => m) typed) given⟩
  · rw [Scope.write,word,first]; rfl
  · rw [Scope.write,word,second]; rfl
  · rw [Scope.write,word,ty]; rfl

theorem row {df : Spec.Equation} {ls : List VLevel}
    (proof : Proves M D old U [] (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)) :
    Row old (D.scope M U) (context N U) df ls :=
  proof (.start (fun _ => rfl))

end
end OpenEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
