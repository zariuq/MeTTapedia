module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationPlan
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelationImport
public import Mettapedia.Languages.Lean.Spec.Versions.BinaryDigits
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a computation with a checked loop

The signature, the selected operation, the receiving equations and the three digit terms are separate obligations. An arithmetic calculation never licenses an unexamined definition.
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

namespace NumericLoops

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Arithmetic (digits Statement Written numeral Operation)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled Aligned)
open IndependentWitnesses (Piece)
open SelectedSpine (Host TermAt)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (natE litE zeroE succE binTy)
open _root_.Lean (DefinitionSafety)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open NumericImport (Family Installed natural zero successor)
open Elimination (inside)
open AppliedFamily (appAt)
open IterationPlan (Binary)
open AdditionImport (at_terms)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f g : Expr}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {M : Places N}
    {d : T (Names N) Ω digits} {m n : Nat} {fn arg : TermAt N Ω} {o : Operation} {e R yes no u r op c : Expr} {i j k : Bool}

noncomputable section

/-- A loop and its parameters are checked at one fixed theory and
context. A divisor of zero, the guard for the recursive call and
the order of the last three truth-table cells are all observable. -/
inductive Law (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    Operation → Expr → Prop
  | division {f g e u R yes no : Expr} {P : Expr → Expr} {Q : Expr → Expr → Expr → Expr} :
      Revision.RepeatedSubtraction.Clauses t U s Γ .count f g e u R yes no P Q → Law t U s Γ .div f
  | remainder {f g e u R yes no : Expr} {P : Expr → Expr} {Q : Expr → Expr → Expr → Expr} :
      Revision.RepeatedSubtraction.Clauses t U s Γ .rest f g e u R yes no P Q → Law t U s Γ .mod f
  | shortcut {f g e R yes no : Expr} :
      Revision.ShortDivision.Shortcut t U s Γ f g e R yes no → Law t U s Γ .mod f
  | euclid {f g Q e R yes no r : Expr} {W : Expr → Expr} :
      Revision.CountingProofs.Entry t U s Γ f g Q e R yes no W →
      Revision.BoundedRounds.Euclid t U s Γ g Q r → Law t U s Γ .gcd f
  | halves {f g Q e R yes no op c d r u : Expr} {W E H : Expr → Expr}
      {table : Bool → Bool → Bool} :
      Revision.CountingProofs.Entry t U s Γ f g Q e R yes no W →
      Revision.BinaryDigits.TruthTable t U s Γ R yes no op c table →
      Revision.BinaryDigits.Split t U s Γ R yes no e d r E H →
      Revision.BinaryDigits.Halves t U s Γ g Q op c yes no u E H →
      Law t U s Γ (.digitwise (table false true) (table true false) (table true true)) f

theorem typed (installed : Installed t) (law : Law t U s Γ o f) :
    Revision.IterationPermission.Function t U s Γ f o.apply := by
  cases law with
  | division eqs => exact Revision.RepeatedSubtraction.dividing installed.basis eqs
  | remainder eqs => exact Revision.RepeatedSubtraction.remainder installed.basis eqs
  | shortcut eqs => exact Revision.ShortDivision.remainder installed.basis eqs
  | euclid entry eqs => exact Revision.BoundedRounds.gcd installed.basis entry eqs
  | halves entry bits parts eqs =>
    have result := Revision.BinaryDigits.bitwise installed.basis entry bits parts eqs
    rw [← Revision.BinaryDigits.truth_table bits] at result
    exact result

/-- A reader receives the function at the actual operation and
checks its law in the same scope. A selected computation alone
does not identify the receiving function's implementation. -/
structure Plan (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (o : Operation) (f : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (binTy natE)
  operation : ∃ fn, env.write f = some fn ∧ Observation old hs (computesAt noSorts h o.term fn)
  law : Law t U s Γ o f

theorem available (plan : Plan M old t U s env hs Γ h o f) (ok : Aligned N env hs Γ)
    (installed : Installed t) : Binary old t U s env hs Γ h o f := by
  obtain ⟨fn,mapped,yes⟩ := plan.operation
  exact ⟨(plan.signature.assemble ok).1,
    ⟨fn,mapped,yes.read M ok.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)⟩,
    typed installed plan.law⟩

theorem compute (plan : Plan M old t U s env hs Γ h o f)
    (ok : Aligned N env hs Γ) (family : Family old env hs h) (installed : Installed t)
    (left : Piece M old t U s env hs Γ x (litE m) natE)
    (right : Piece M old t U s env hs Γ y (litE n) natE)
    (answer : Observation old hs (Statement.gives o (numeral m) (numeral n) d).judgment) :
    let k := o.apply m n
    Written d k ∧ Compared old env hs (apply₂ f x y) (litE k) natE ∧
    Revision.Derives t U s Γ (apply₂ f x y) (litE k) natE :=
  IterationPlan.compute ok family (available plan ok installed) left right answer

end

end NumericLoops
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
