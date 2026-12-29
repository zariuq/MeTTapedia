module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofType

/-!
# Substitution for the origin of a proof-valued projection

A variable may become a projection after a beta or zeta reduction.
In that case the argument supplies its origin. At a converted type
the conversion itself is specialized under the same binder.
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
open UnseenValues (expr convert zeroAt)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open LogicRange (Judged)
open DeclarationOrder (Library)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Spelled)
open ContextualAssumptions (letFacts)
open SelectedSpine (TermAt Host)
open _root_.Lean (Name)

namespace ProofFields

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {next : Facts Judged (Names N) (expr :: Ω)} {Γ : List LocalDecl}
    {x y z A B C v : Expr} {d : LocalDecl} {u : VLevel}

inductive Fill (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (v A : Expr) : LocalDecl → Facts Judged (Names N) (expr :: Ω) → Prop where
  | argument {a : TermAt N Ω} :
      env.write A = some a → Compared old env hs v v A →
      Fill old env hs v A (.cdecl A) (inside hs a)
  | definition {a w : TermAt N Ω} :
      env.write A = some a → env.write v = some w → Compared old env hs v v A →
      Fill old env hs v A (.ldecl A v) (letFacts hs a w)

variable (input : Fill old env hs v A d next)
include input

theorem Fill.substitute (body : Compared old env.push next x y B) :
    Compared old env hs (x.inst v) (y.inst v) (B.inst v) := by
  cases input with
  | argument typeAt given => exact MixedTransport.supply body typeAt given
  | definition typeAt valAt given => exact MixedTransport.supplyLet body typeAt valAt given

theorem Fill.localAt {i : Nat} (value : Origin old env hs Γ v A)
    (position : LocalTyLookup (d::Γ) i B) : Origin old env hs Γ ((Expr.bvar i).inst v) (B.inst v) := by
  cases position with
  | zeroC | zeroL =>
    cases input
    rw [Expr.inst_bvar_self,Expr.liftN_zero,Expr.lift,Expr.inst_lift_self]
    exact value
  | succ previous =>
    rw [Expr.inst_bvar_succ,Expr.lift,Expr.inst_lift_self]
    exact .variableAt previous

theorem Origin.fill (body : Origin old env.push next (d::Γ) x B) (value : Origin old env hs Γ v A) :
    Origin old env hs Γ (x.inst v) (B.inst v) := by
  induction body with
  | variableAt position => exact input.localAt value position
  | projection proof => exact .projection (input.substitute proof)
  | other shape => exact .other (shape.inst _)
  | cast _ changed ih => exact .cast ih (input.substitute changed)

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
