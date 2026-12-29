module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionImport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericOwner
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A numeral comparison from an independently checked article

Issue a recursive inductive with no assumptions. Read its member and constructor roles out of the selected declaration. The numeral interpretation admits both revised recursor policies.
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

namespace NaturalSession

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled)
open SelectedSpine (Host TermAt)
open ContextualAssumptions (Locals)
open NumericImport (Installed Family natural zero successor)
open NumericReading (numeralAt)
open Arithmetic (numeral)
open _root_.Lean (Name DefinitionSafety)
open Spec (Revision LocalDecl natDecl natName natZeroName natSuccName natLitToConstructor)
open Spec.NatLitArith (litE natE)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open Spec.Revision.Controls (natSmall)
open NaturalPublication (Mode line)
open IssuedDirectory (Owner Routing Registry book)
open ThreeFamilies (Symbol M Base)

noncomputable section

section
variable {N : Type} {t : Theory} {U : Nat}
    {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {s : DefinitionSafety} {env : Scope (Names N) Ω}
    {h : T (Names N) Ω head}

/-- Permitting a literal's constructor form takes one arithmetic
successor judgment regardless of the numeral's size. -/
theorem source (places : Places N) (locals : Locals hs) (ok : Family old env hs h) (n : Nat) :
    Compared old env hs (litE n) (natLitToConstructor n) natE := by
  obtain ⟨start,step⟩ := NumeralSteps.expose (ok.natural_numbers places locals)
  cases n with
  | zero =>
    exact ⟨_,zero env,natural env,ok.spelling _,rfl,rfl,start⟩
  | succ n =>
    obtain ⟨C⟩ := exists_interpretation (Names N)
    have digit := Arithmetic.derives_of_holds noParameters places C
      (I := EqualityLaw ⊔ Lines (Issued old)) hs (x := .next n (n+1)) rfl
    have fired := step (numeral n) (numeral (n+1)) ((Ordinary.from_iff C _).mpr digit)
    refine ⟨_,_,natural env,ok.spelling _,?_,rfl,fired⟩
    change env.write (.app (.const natSuccName []) (litE n)) = _
    rw [Scope.write,ok.spelling n]
    rfl

theorem both (places : Places N) (locals : Locals hs) (ok : Family old env hs h)
    (visible : Installed t) (n : Nat) :
    Compared old env hs (litE n) (natLitToConstructor n) natE ∧
    Revision.Derives t U s Γ (litE n) (natLitToConstructor n) natE :=
  ⟨source places locals ok n,visible.basis.constructor n⟩

end

def recursor : Mode → Spec.Recursors.Policy
  | .inferred => Spec.Recursors.inferred natDecl
  | .large => Spec.Recursors.declared {HistoryControls.plain with large := true}
  | .small => Spec.Recursors.declared HistoryControls.plain

def directory (v : Mode) : Symbol → Sigma Owner
  | 0 => ⟨_,.family natDecl NumericOwner.distinct (recursor v)⟩
  | 1 => ⟨_,.plain natZeroName⟩
  | 2 => ⟨_,.plain natSuccName⟩
  | 3 => ⟨_,.plain (Lean4Lean.recName natName)⟩
  | 4 => ⟨_,.plain `Nat.add⟩
  | 5 => ⟨_,.plain `otherPlus⟩
  | 6 => ⟨_,.plain Spec.stringName⟩

def raw (n : Name) : Symbol :=
  if Spec.nameEqB n natName then 0
  else if Spec.nameEqB n natZeroName then 1
  else if Spec.nameEqB n natSuccName then 2
  else if Spec.nameEqB n (Lean4Lean.recName natName) then 3
  else if Spec.nameEqB n `Nat.add then 4
  else if Spec.nameEqB n `otherPlus then 5
  else 6

def routing : Routing Symbol where
  raw := raw
  locate n := if (raw n).val < 4 then 0 else raw n
  numbers := 0
  texts := 6

def refer (v : Mode) (i : Symbol) := (directory v i).1
def index (v : Mode) : Registry (refer v) := fun i => (directory v i).2

theorem owns (v : Mode) : NumericOwner.At (index v) routing 0 (recursor v) :=
  ⟨rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

def library (v : Mode) : Library Symbol := [(0,line v)]
def scope (v : Mode) := (book (index v) routing).scope M 0

theorem selected (v : Mode) :
    Family (library v) (scope v) [] (NumeralHeader.named 0) :=
  (owns v).numerals M (by simp) List.mem_cons_self

def theory (pg : ProjGuardPolicy) : Mode → Theory
  | .inferred => .legacy pg natEnvI natEqs
  | .large => admitted largeNat
  | .small => admitted natSmall

theorem historical (pg : ProjGuardPolicy) :
    TypedEnvExt true pg .standard (Env.empty,fun _ => False) (natEnvI,natEqs) :=
  .step (.refl _) (admit_nat true pg _)

theorem installed (pg : ProjGuardPolicy) (v : Mode) : Installed (theory pg v) := by
  cases v with
  | large => exact NumericOwner.large_installed
  | small => exact NumericOwner.small_installed
  | inferred =>
    change Installed (.legacy pg natEnvI natEqs)
    refine ⟨?_,natEnvI_lookup,natEnvI_lookup_zero,?_⟩
    · rw [Theory.legacy_equations]
      exact (historical pg).envClosed_of_empty
    · change natEnvI.lookup natSuccName = some natSuccInfo
      rw [natEnvI,← Check.extendN_eq]
      apply Check.foundB_iff.mp
      decide +kernel

/-- Issue the selected block without imported axioms, then read an
arbitrary numeral from its entry. The reference checks exactly the
constructor form of that numeral. -/
theorem checked (F : Host Symbol) (pg : ProjGuardPolicy) (v : Mode) (n : Nat) :
    Execution.Checks F .sealed [] [.publish 0 (line v)] ∧
    Spelled (scope v) (litE n) (natLitToConstructor n) natE
      (fun a b T => ContextualAnswer.Selected F (Issued (library v)) ⟨[],[],convert a b T⟩) ∧
    Revision.Derives (theory pg v) 0 .safe [] (litE n) (natLitToConstructor n) natE := by
  obtain ⟨answer,typed⟩ := both (U := 0) (s := .safe) (Γ := []) M
    (by intro j m; cases m) (selected v) (installed pg v) n
  exact ⟨NaturalPublication.publishes v F 0,answer.receive M F,typed⟩

end

end NaturalSession
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
