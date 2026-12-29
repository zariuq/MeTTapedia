module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Importing arithmetic evidence into a dependent comparison

Use the visible signatures for the reference derivation. Use the same family head throughout the selected premises, including the term in which the literal occurs.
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

namespace NumericImport

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head const convert)
open Arithmetic (digits Statement Operation Written numeral written_numeral)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled)
open ContextualAssumptions (Locals)
open SelectedSpine (Host TermAt)
open Spec (Revision LocalDecl Expr)
open Spec.Revision (Theory)
open Spec.Revision.LiteralFunctions
open Spec.NatLitArith (NatOp natE litE zeroE succC)
open _root_.Lean (DefinitionSafety)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)

variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {x y f z : Expr} {op : NatOp}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head}
    {d : T (Names N) Ω digits} {m n : Nat} {o : Operation}

noncomputable section

/-- All three signatures must be visible to the receiving theory. -/
structure Installed (t : Theory) : Prop where
  closed : Spec.EnvClosed t.visible t.equations
  family : t.visible.lookup Spec.natName = some Spec.natInductInfo
  zero : t.visible.lookup Spec.natZeroName = some Spec.natZeroInfo
  successor : t.visible.lookup Spec.natSuccName = some Spec.natSuccInfo

theorem Installed.basis (ok : Installed t) : Basis t U s Γ where
  closed := ok.closed
  nat := ok.family
  zero := .constDF ok.zero ⟨by nofun,by nofun⟩ (by trivial) (by simp) (by simp) rfl .nil
  succ := .constDF ok.successor ⟨by nofun,by nofun⟩ (by constructor <;> trivial)
    (by simp) (by simp) rfl .nil

def natural (env : Scope (Names N) Ω) := const (env.constantAt Spec.natName [])
def zero (env : Scope (Names N) Ω) := const (env.constantAt Spec.natZeroName [])
def successor (env : Scope (Names N) Ω) := const (env.constantAt Spec.natSuccName [])

/-- The literal and both operations use the same head. -/
structure Family (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (h : T (Names N) Ω head) : Prop where
  literals : ∀ i, env.literalAt (.natVal i) = LiteralSyntax.number h (numeral i)
  selected : Observation old hs (numeralsAt noSorts h (natural env) (zero env) (successor env))

theorem Family.natural_numbers (M : Places N) (locals : Locals hs) (ok : Family old env hs h) :
    From (Issued old) ⟨Ω,hs,numeralsAt noSorts h (natural env) (zero env) (successor env)⟩ :=
  ok.selected.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)

theorem Family.spelling (ok : Family old env hs h) (i : Nat) :
    env.write (litE i) = some (numeralAt noSorts h (numeral i)) := by
  rw [litE,Scope.write,ok.literals]
  rfl

theorem Family.call (ok : Family old env hs h) {fn : TermAt N Ω} (mapped : env.write f = some fn)
    (m n : Nat) :
    env.write (Spec.Revision.LiteralFunctions.call f m n) =
      some (appliedAt noSorts h fn (numeral m) (numeral n)) := by
  rw [Spec.Revision.LiteralFunctions.call,apply₂,Scope.write,Scope.write,mapped,ok.spelling,ok.spelling]
  rfl

/-- Extraction may produce a noncanonical zero. Requesting the
canonical result is itself justified by the arithmetic of the
authored presentation. No syntactic equality of digit terms is used. -/
theorem normalize (M : Places N) (locals : Locals hs)
    (chosen : Observation old hs (Statement.gives o (numeral m) (numeral n) d).judgment) :
    Written d (o.apply m n) ∧ From (Issued old)
      ⟨Ω,hs,(Statement.gives o (numeral m) (numeral n) (numeral (o.apply m n))).judgment⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read := NumericConversion.run M locals (written_numeral m) (written_numeral n) chosen
  refine ⟨read,(Ordinary.from_iff C _).mpr ?_⟩
  exact (NumericAnswers.canonical_result noParameters M C (A := Issued old)
    NumericConversion.published (NumericConversion.localFacts locals) o m n _).mpr rfl

/-- Contributors supply a family, function evidence and a digit
answer. The conclusion recovers both comparisons and can be
received under any interpretation of the computational clauses. -/
theorem combined (M : Places N) (locals : Locals hs) (family : Family old env hs h)
    (installed : Installed t) {fn : TermAt N Ω} (mapped : env.write f = some fn)
    (which : NumericAnswers.Numeric op o) (valid : Laws t U s Γ op f)
    (law : From (Issued old) ⟨Ω,hs,computesAt noSorts h o.term fn⟩)
    (chosen : Observation old hs (Statement.gives o (numeral m) (numeral n) d).judgment) :
    let k := o.apply m n
    Written d k ∧ Compared old env hs (call f m n) (litE k) natE ∧
    Revision.Derives t U s Γ (call f m n) (litE k) natE := by
  obtain ⟨value,gives⟩ := normalize M locals chosen
  have act := NumericReading.conversion (family.natural_numbers M locals) law gives
  have typed := valid.eval installed.basis m n
  exact ⟨value,⟨_,_,_,family.call mapped m n,family.spelling _,by rw [natE,Scope.write]; rfl,act⟩,
    by cases which <;> exact typed⟩

end

end NumericImport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
