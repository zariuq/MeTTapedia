module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Combining two open equations and a numerical answer

The owner of each local comparison may use an independent ordered slice. Their interpretations must agree on the function, its type and the surrounding variables.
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
open ConstructorLookup (pos first)
open Mettapedia.Languages.Lean

namespace AdditionImport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Arithmetic (digits Statement Written numeral)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled Aligned)
open IndependentWitnesses (Piece)
open SelectedSpine (Host TermAt)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (NatOp natE litE zeroE succE binTy)
open _root_.Lean (DefinitionSafety)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open NumericImport (Family Installed natural zero successor)
open Elimination (inside)
open AppliedFamily (appAt)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f z A : Expr}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {M : Places N}
    {d : T (Names N) Ω digits} {m n : Nat} {fn : TermAt N Ω}

noncomputable section

/-- The two equations are asked under one and two variable
declarations respectively. The earlier bindings are retained. -/
structure Plan (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (f : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (binTy natE)
  zero : Piece M old t U s env.push (inside hs (natural env))
    (.cdecl natE::Γ) (start f) (.bvar 0) natE
  next : Piece M old t U s env.push.push (inside (inside hs (natural env)) (under (natural env)))
    (.cdecl natE::.cdecl natE::Γ) (following f) (succE (current f)) natE

theorem typed (evidence : Plan M old t U s env hs Γ f) (ok : Aligned N env hs Γ) :
    Compared old env hs f f (binTy natE) ∧ Laws t U s Γ .add f := by
  obtain ⟨selected,typed⟩ := evidence.signature.assemble ok
  have one := ok.bind (A := natE) (a := natural env) rfl
  have two := one.bind (A := natE) (a := under (natural env)) rfl
  exact ⟨selected,.add ⟨typed,(evidence.zero.assemble one).2,(evidence.next.assemble two).2⟩⟩

theorem at_terms {l r T : TermAt N Ω} (answer : Compared old env hs x y A)
    (left : env.write x = some l) (right : env.write y = some r)
    (domain : env.write A = some T) : From (Issued old) ⟨Ω,hs,convert l r T⟩ := by
  obtain ⟨_,_,_,x,y,a,out⟩ := answer
  cases Option.some.inj (left.symm.trans x)
  cases Option.some.inj (right.symm.trans y)
  cases Option.some.inj (domain.symm.trans a)
  exact out

theorem base (mapped : env.write f = some fn)
    (proof : Compared old env.push (inside hs (natural env)) (start f) (.bvar 0) natE) :
    From (Issued old) ⟨expr::Ω,inside hs (natural env),
      AdditionReading.start fn (zero env) (natural env)⟩ := by
  refine at_terms proof ?_ rfl rfl
  rw [start,apply₂,Scope.write,Scope.write,ScopeShift.push_write,mapped]
  rfl

theorem successor_eq (mapped : env.write f = some fn)
    (proof : Compared old env.push.push (inside (inside hs (natural env)) (under (natural env)))
      (following f) (succE (current f)) natE) :
    From (Issued old) ⟨expr::expr::Ω,inside (inside hs (natural env)) (under (natural env)),
      AdditionReading.step fn (successor env) (natural env)⟩ := by
  refine at_terms proof ?_ ?_ rfl
  · rw [following,apply₂,Scope.write,Scope.write,ScopeShift.push_write,ScopeShift.push_write,mapped]
    rfl
  · have inner : env.push.push.write (current f) = some
        (appAt noSorts (appAt noSorts (under (under fn)) (.var (.succ .zero))) (.var .zero)) := by
      rw [current,apply₂,Scope.write,Scope.write,Scope.write,ScopeShift.push_write,ScopeShift.push_write,mapped]
      rfl
    rw [succE,Scope.write,inner]
    rfl

/-- The reference equations and the permission in the authored
logic come from the very same two contributions. -/
theorem formation (evidence : Plan M old t U s env hs Γ f) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) :
    ∃ fn, env.write f = some fn ∧
      From (Issued old) ⟨Ω,hs,computesAt noSorts h Arithmetic.Operation.add.term fn⟩ ∧
      Laws t U s Γ .add f := by
  obtain ⟨⟨fn,_,_,mapped,_⟩,law⟩ := typed evidence ok
  have one := ok.bind (A := natE) (a := natural env) rfl
  have two := one.bind (A := natE) (a := under (natural env)) rfl
  exact ⟨_,mapped,AdditionReading.addition (family.natural_numbers M ok.locals)
    (base mapped (evidence.zero.assemble one).1)
    (successor_eq mapped (evidence.next.assemble two).1),law⟩

theorem compute (evidence : Plan M old t U s env hs Γ f) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) (installed : Installed t)
    (left : Piece M old t U s env hs Γ x (litE m) natE)
    (right : Piece M old t U s env hs Γ y (litE n) natE)
    (answer : Observation old hs (Statement.gives .add (numeral m) (numeral n) d).judgment) :
    Written d (m+n) ∧ Compared old env hs (apply₂ f x y) (litE (m+n)) natE ∧
    Revision.Derives t U s Γ (apply₂ f x y) (litE (m+n)) natE := by
  obtain ⟨fn,mapped,yes,law⟩ := formation evidence ok family
  obtain ⟨digits,compared,checked⟩ :=
    NumericImport.combined M ok.locals family installed mapped .plus law yes answer
  obtain ⟨called,_⟩ := evidence.signature.assemble ok
  obtain ⟨a,p⟩ := left.assemble ok
  obtain ⟨b,q⟩ := right.assemble ok
  have pair : Compared old env hs (apply₂ f x y) (call f m n) natE := (called.app a).app b
  exact ⟨digits,MixedTransport.transitive pair compared,.trans (congruence law.binary p q) checked⟩

end

end AdditionImport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
