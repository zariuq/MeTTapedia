module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericLoops
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResidueReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Selected arithmetic at nested expressions

A power followed by a remainder can be read in a single step. The answer may have leading zeroes. A logarithm supplies canonical digits. The operands and operation permissions are checked in the same scope.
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

namespace NestedArithmetic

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
    {d : T (Names N) Ω digits} {m n : Nat} {fn arg : TermAt N Ω} {o : Operation} {e R yes no u r op c : Expr} {z : Expr} {l : Nat}

noncomputable section

open Arithmetic (written_numeral)
open ResidueReading (logOp)
open ArithmeticContext (app)

theorem normalize (M : Places N) (locals : ContextualAssumptions.Locals hs)
    (chosen : Observation old hs (Statement.residue (numeral m) (numeral n) (numeral l) d).judgment) :
    Written d (m ^ n % l) ∧ From (Issued old)
      ⟨Ω,hs,(Statement.residue (numeral m) (numeral n) (numeral l) (numeral (m ^ n % l))).judgment⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read := NumericConversion.read M C locals
    (j := .residue (numeral m) (numeral n) (numeral l) d) chosen
  refine ⟨Arithmetic.answered_of_derives noParameters M C NumericConversion.published
      (NumericConversion.localFacts locals)
      (x := .residue (numeral m) (numeral n) (numeral l) d) read m n l
        (written_numeral _) (written_numeral _) (written_numeral _),
    (Ordinary.from_iff C _).mpr ?_⟩
  exact (Arithmetic.derives_iff_holds noParameters M C NumericConversion.published
    (NumericConversion.localFacts locals) (.residue m n l (m ^ n % l))).mpr rfl

/-- Only the outer arithmetic result has to be represented by
digits. The power is part of the mathematical justification. -/
theorem residue (ok : Aligned N env hs Γ) (family : Family old env hs h)
    (outer : Binary old t U s env hs Γ h .mod f)
    (inner : Binary old t U s env hs Γ h .pow g)
    (base : Piece M old t U s env hs Γ x (litE m) natE)
    (power : Piece M old t U s env hs Γ y (litE n) natE)
    (modulus : Piece M old t U s env hs Γ z (litE l) natE)
    (answer : Observation old hs (Statement.residue (numeral m) (numeral n) (numeral l) d).judgment) :
    let a := apply₂ f (apply₂ g x y) z
    Written d (m ^ n % l) ∧ Compared old env hs a (litE (m ^ n % l)) natE ∧
    Revision.Derives t U s Γ a (litE (m ^ n % l)) natE := by
  obtain ⟨fn,wf,rem⟩ := outer.source
  obtain ⟨gn,wg,pow⟩ := inner.source
  obtain ⟨digits,value⟩ := normalize M ok.locals answer
  have act := ResidueReading.reduce (family.natural_numbers M ok.locals) rem pow value
  have comparison : Compared old env hs (apply₂ f (call g m n) (litE l)) (litE (m ^ n % l)) natE :=
    ⟨_,_,_,app (app wf (family.call wg _ _)) (family.spelling l),family.spelling _,rfl,act⟩
  obtain ⟨a,p⟩ := base.assemble ok
  obtain ⟨b,v⟩ := power.assemble ok
  obtain ⟨c,w⟩ := modulus.assemble ok
  have step : Compared old env hs (apply₂ g x y) (call g m n) natE := (inner.signature.app a).app b
  have whole : Compared old env hs (apply₂ f (apply₂ g x y) z) (apply₂ f (call g m n) (litE l)) natE :=
    (outer.signature.app step).app c
  exact ⟨digits,MixedTransport.transitive whole comparison,
    Revision.IterationPermission.call_at (r := Nat.mod) (m := m ^ n) outer.typed
      (Revision.IterationPermission.call_at inner.typed p v) w⟩

structure Logarithm (M : Places N) (old : Library N) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (h : T (Names N) Ω head) (f : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (.forallE natE natE)
  operation : ∃ fn, env.write f = some fn ∧ Observation old hs (computesAt noSorts h (logOp noSorts) fn)
  steps : ∃ g e u R yes no, Revision.ShortDivision.Halvings t U s Γ f g e u R yes no

theorem logarithm (ok : Aligned N env hs Γ) (family : Family old env hs h)
    (installed : Installed t) (plan : Logarithm M old t U s env hs Γ h f)
    (arg : Piece M old t U s env hs Γ x (litE m) natE)
    (answer : Observation old hs (Statement.logarithm (numeral m) d).judgment) :
    d = numeral m.log2 ∧ Compared old env hs (.app f x) (litE m.log2) natE ∧
    Revision.Derives t U s Γ (.app f x) (litE m.log2) natE := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have derived := NumericConversion.read M C ok.locals (j := .logarithm (numeral m) d) answer
  have exact_value := (Arithmetic.derives_logarithm_iff noParameters M C NumericConversion.published
    (NumericConversion.localFacts ok.locals) m d).mp derived
  subst d
  obtain ⟨fn,wf,sel⟩ := plan.operation
  have active := sel.read M ok.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  have proof := ResidueReading.log (a := numeral m) (b := numeral m.log2)
    (family.natural_numbers M ok.locals) active ((Ordinary.from_iff C _).mpr derived)
  obtain ⟨a,left⟩ := arg.assemble ok
  have applied : Compared old env hs (.app f x) (.app f (litE m)) natE := (plan.signature.assemble ok).1.app a
  obtain ⟨_,_,_,_,_,_,laws⟩ := plan.steps
  exact ⟨rfl,MixedTransport.transitive applied ⟨_,_,_,app wf (family.spelling m),family.spelling _,rfl,proof⟩,
    Revision.ShortDivision.logarithm installed.basis laws left⟩

end

end NestedArithmetic
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
