module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StringSpelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralWrapper
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralRestoration
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The closed proof used by a one-field literal

A constructor with no validity field receives the identity proof of a quantified implication. Both presentations check it under any surrounding context.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace LiteralProof

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const sameLevel zeroAt sortAt)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Observation Under)
open Spec Spec.Revision
open Lean4Lean (VLevel)
open Elimination (inside)
open SelectedSpine (TermAt)
open scoped UnseenValues

variable {N : Type} {old : Library N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {M : Places N} {env : Scope (Names N) Ω}

noncomputable section

def statement := Expr.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def evidence := Expr.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
abbrev rank : VLevel := .imax (.succ .zero) (.imax .zero .zero)

/-- The selected vocabulary needs only the zero, its successor and
the two products used by this one closed type. -/
structure Levels (env : Scope (Names N) Ω) : Prop where
  zero : env.universeAt .zero = zeroAt noSorts
  next : env.universeAt (.succ .zero) = FieldSorting.riseAt noSorts (env.universeAt .zero)
  inner : env.universeAt (.imax .zero .zero) =
    ProjectionInputs.productAt noSorts (env.universeAt .zero) (env.universeAt .zero)
  outer : env.universeAt rank =
    ProjectionInputs.productAt noSorts (env.universeAt (.succ .zero)) (env.universeAt (.imax .zero .zero))

theorem successor (M : Places N) (U : Nat) (u : VLevel) :
    LevelFacts.read M U (.succ u) = FieldSorting.riseAt noSorts (LevelFacts.read M U u) := by
  have move {Δ : List (Ty H Empty)} (eq : LevelAgreement.context [] U = Δ) :
      LevelFacts.atScope M U eq (.succ u) =
        FieldSorting.riseAt noSorts (LevelFacts.atScope M U eq u) := by
    subst Δ
    rfl
  exact move _

theorem product (M : Places N) (U : Nat) (u v : VLevel) :
    LevelFacts.read M U (.imax u v) =
      ProjectionInputs.productAt noSorts (LevelFacts.read M U u) (LevelFacts.read M U v) := by
  have move {Δ : List (Ty H Empty)} (eq : LevelAgreement.context [] U = Δ) :
      LevelFacts.atScope M U eq (.imax u v) =
        ProjectionInputs.productAt noSorts (LevelFacts.atScope M U eq u) (LevelFacts.atScope M U eq v) := by
    subst Δ
    rfl
  exact move _

theorem vocabulary (D : PublicDirectory.Book N) (M : Places N) (U : Nat) (v : Revision) :
    Levels (StringSpelling.scopeAt D M U v) :=
  ⟨LevelFacts.zero M U,successor M U _,product M U _ _,product M U _ _⟩

theorem Levels.push (p : Levels env) : Levels env.push := by
  constructor
  · simp only [Scope.push,p.zero]; rfl
  · simp only [Scope.push,p.next]; rfl
  · simp only [Scope.push,p.inner]; rfl
  · simp only [Scope.push,p.outer]; rfl

theorem sort (M : Places N) (levels : Levels env) :
    Compared old env hs (.sort .zero) (.sort .zero) (.sort (.succ .zero)) := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have base : From (Issued old) ⟨Ω,hs,sameLevel (zeroAt noSorts) (zeroAt noSorts)⟩ := by
    obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
      ⟨Ω,by simp [LevelAgreement.context]⟩
    exact FieldSorting.same_level (B := Names N) noParameters M Δ closed (U := 0)
      (hs := hs) (by intro j h; cases h)
      (Spec.LevelInferences.equal_iff.mpr ⟨show VLevel.zero.WF 0 from trivial,
        show VLevel.zero.WF 0 from trivial,rfl⟩)
  obtain ⟨I⟩ := exists_interpretation (Names N)
  let a : T (Names N) Ω level := zeroAt noSorts
  have prop := (FieldSorting.sort_use hs noSorts (two (kernel! a) (kernel! a))).mp
    ((FieldSorting.rules closed I).1 _ _ _ hs) base
  refine ⟨_,_,_,?_,?_,?_,prop⟩ <;> rw [Scope.write] <;> simp only [levels.next,levels.zero] <;> rfl

theorem source (M : Places N) (levels : Levels env) (ctx : Aligned N env hs Γ) :
    Compared old env hs statement statement (.sort rank) ∧ Compared old env hs evidence evidence statement := by
  have prop := sort (old := old) (hs := hs) M levels
  let a := sortAt noSorts (env.universeAt .zero)
  have p := ctx.bind (A := .sort .zero) (a := a) rfl
  have q := p.bind (A := .bvar 0) (a := .var .zero) rfl
  have first : Compared old env.push (inside hs a) (.bvar 0) (.bvar 0) (.sort .zero) :=
    p.variableAt .zeroC
  have lifted : Compared old env.push.push (inside (inside hs a) (.var .zero))
      (.bvar 1) (.bvar 1) (.sort .zero) := q.variableAt (.succ .zeroC)
  have proof : Compared old env.push.push (inside (inside hs a) (.var .zero))
      (.bvar 0) (.bvar 0) (.bvar 1) := q.variableAt .zeroC
  have dom := first.product ⟨.var .zero,rfl,lifted⟩ levels.push.inner
  have val := first.abstracted ⟨.var .zero,rfl,proof⟩
  exact ⟨prop.product ⟨a,rfl,dom⟩ levels.outer,prop.abstracted ⟨a,rfl,val⟩⟩

theorem reference (t : Theory) (U : Nat) (Γ : List LocalDecl) :
    Revision.Derives t U .safe Γ statement statement (.sort rank) ∧
    Revision.Derives t U .safe Γ evidence evidence statement := by
  have base : Revision.Derives t U .safe Γ (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial rfl
  have top : Revision.Derives t U .safe (.cdecl (.sort .zero) :: Γ)
      (.bvar 0) (.bvar 0) (.sort .zero) := .bvar .zeroC
  exact ⟨.forallEDF base (.forallEDF top (.bvar (.succ .zeroC))),
    .lamDF base (.lamDF top (.bvar .zeroC))⟩

end

end LiteralProof
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
