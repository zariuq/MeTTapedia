module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericAnswers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedAnswers
public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# When an arithmetic answer establishes a typed conversion

A selection can use a smaller library. Issuing declarations or moving under binders adds no numerical hypotheses. The selected answer fixes the number. The function equations authorize the conversion.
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

namespace NumericConversion

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open Arithmetic hiding J Judged Terms
open NumericAnswers (ResultFor)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation)
open ContextualAssumptions (Locals)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory Derives)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (NatOp natE litE)
open _root_.Lean (DefinitionSafety)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f z : Expr} {op : NatOp}
    {a b d : T (Names N) Ω digits} {m n : Nat}

theorem published (j : ClosedJudgment Judged (Names N)) (hit : Issued old j) :
    ¬ AboutNumbers j := by
  obtain ⟨_,_,rfl⟩ := hit
  intro h
  exact Bool.false_ne_true h

theorem localFacts (locals : Locals hs) : ∀ h ∈ hs, ¬ AboutNumbers h := by
  intro h member
  cases locals _ member <;> intro bad <;> exact Bool.false_ne_true bad

theorem read (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    (locals : Locals hs) {j : Statement (T (Names N) Ω digits)}
    (seen : Observation old hs j.judgment) :
    Arithmetic.Derives C (Issued old) hs j.judgment := by
  apply (Ordinary.from_iff C _).mp
  apply seen.read M locals
  · cases j <;> exact Nat.blt_eq.mp (by kernel_rfl)
  · cases j <;> kernel_rfl

theorem run (M : Places N) (locals : Locals hs)
    {o : Operation} (left : Written a m) (right : Written b n)
    (selected : Observation old hs (Statement.gives o a b d).judgment) :
    Written d (o.apply m n) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact NumericAnswers.computes noParameters M C published (localFacts locals) left right
    (read M C locals (j := .gives o a b d) selected)

/-- Both arguments may themselves be expressions with proofs of
conversion to the numbers offered to the arithmetic derivation. -/
theorem application (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    (locals : Locals hs) (basis : Basis t U s Γ) (law : Laws t U s Γ op f)
    (left : Written a m) (right : Written b n)
    (givenX : Revision.Derives t U s Γ x (litE m) natE)
    (givenY : Revision.Derives t U s Γ y (litE n) natE)
    (answer : ResultFor C (Issued old) hs op a b z) :
    Revision.Derives t U s Γ (apply₂ f x y) z (.const op.ty []) := by
  rw [NumericAnswers.value noParameters M C published (localFacts locals) left right answer]
  exact law.convert basis givenX givenY

theorem selected (M : Places N) (locals : Locals hs) (basis : Basis t U s Γ)
    (law : Laws t U s Γ op f) {o : Operation} (which : NumericAnswers.Numeric op o)
    (left : Written a m) (right : Written b n)
    (givenX : Revision.Derives t U s Γ x (litE m) natE)
    (givenY : Revision.Derives t U s Γ y (litE n) natE)
    (answer : Observation old hs (Statement.gives o a b d).judgment) :
    ∃ k, Written d k ∧ Revision.Derives t U s Γ (apply₂ f x y) (litE k) natE := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have out := run M locals left right answer
  have step := application M C locals basis law left right givenX givenY
    (.number which (read M C locals (j := .gives o a b d) answer) out)
  refine ⟨_,out,?_⟩
  cases which <;> exact step

theorem observable (M : Places N) (locals : Locals hs)
    (ordered : (old.map Prod.fst).Nodup) {o : Operation} {r : Nat} :
    Observation old hs (Statement.gives o (numeral m) (numeral n) (numeral r)).judgment ↔
      r = o.apply m n := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have number := NumericAnswers.canonical_result noParameters M C
    (A := Issued old) published (localFacts locals) o m n r
  exact ⟨fun answer => number.mp (read M C locals (j := .gives o _ _ _) answer),
    fun eq => MixedAnswers.observe M ordered (fun _ h => h) ((Ordinary.from_iff C _).mpr (number.mpr eq))⟩

end NumericConversion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
