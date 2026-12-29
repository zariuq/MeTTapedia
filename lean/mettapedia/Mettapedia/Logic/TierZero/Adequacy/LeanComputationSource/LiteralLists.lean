module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralProof
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSession
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Checking the list shared by two representations

The source clauses consume one number per element. A list of characters supplies scalar values and a list of octets supplies unsigned bytes. Both retain their original ordering.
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

namespace LiteralLists

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const headSays)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Observation Under)
open Spec Spec.Revision
open Spec.NatLitArith (litE natE)
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)
open SequenceReading (sequenceTy listedAt Builds oneMore)
open AppliedFamily (appAt)
open WrittenReading (literalAt textsAt encodedAt representationAt package revisedAt)
open ContainerInstance (substitute)
open NumeralHeader (named)
open QuotientAgreement (edition tag)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open LiteralProof (statement evidence)
open LiteralRestoration (earlierAt)
open Elimination (inside)
open MixedTransport (shift symmetric transitive)
open Arithmetic (numeral)

variable {N : Type} {old : Library N} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {M : Places N} {env : Scope (Names N) Ω}
    {h b : T (Names N) Ω head} {f e c l o q K x v : TermAt N Ω}
    {P : T (Names N) (expr :: Ω) expr} {ed : T (Names N) Ω edition}
    {s : T (Names N) Ω sequenceTy} {xs : List UInt8}
    {t : Theory} {k : Bytes.Constructors}

noncomputable section

/-- The declarations on which this list depends. The element
constructor and the list constructors are all checked functions. -/
def item (X : Name) := Expr.const X []
def atType (X y : Name) := Expr.app (.const y [.zero]) (item X)
def list (X : Name) := atType X listName
def ofNumber (g : Name) := Expr.const g []

def cells {α : Type} (X g : Name) (number : α → Nat) (values : List α) :=
  values.foldr (fun a l => Expr.app (.app (atType X listConsName) (.app (ofNumber g) (litE (number a)))) l)
    (atType X listNilName)

def stream {α : Type} (number : α → Nat) (values : List α) : T (Names N) Ω sequenceTy :=
  values.foldr (fun a tail => LiteralSyntax.prepend (numeral (number a)) tail) LiteralSyntax.stop

def atItem (env : Scope (Names N) Ω) (X y : Name) :=
  appAt noSorts (const (env.constantAt y [.zero])) (const (env.constantAt X []))

structure Operations (old : Library N) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (X g : Name) : Prop where
  empty : Compared old env hs (atType X listNilName) (atType X listNilName) (list X)
  cons : Compared old env hs (atType X listConsName) (atType X listConsName)
    (.forallE (item X) (.forallE (list X) (list X)))
  make : Compared old env hs (ofNumber g) (ofNumber g) (.forallE natE (item X))

variable {α : Type} {X g : Name}

theorem typed (M : Places N) (locals : Locals hs) (family : NumericImport.Family old env hs h)
    (ops : Operations old env hs X g) (number : α → Nat) (values : List α) :
    Compared old env hs (cells X g number values) (cells X g number values) (list X) := by
  induction values with
  | nil => exact ops.empty
  | cons a xs ih =>
    have step := NaturalSession.source M locals family (number a)
    have digit := transitive step (symmetric step)
    have byte := ops.make.app digit
    have read : Compared old env hs _ _ (.forallE (list X) (list X)) := ops.cons.app byte
    exact read.app ih

theorem spell (family : NumericImport.Family old env hs h)
    (X g : Name) (number : α → Nat) (values : List α) :
    ∃ l, env.write (cells X g number values) = some l ∧
      Builds h (const (env.constantAt g [])) (atItem env X listNilName)
        (atItem env X listConsName) (stream number values) l := by
  induction values with
  | nil => exact ⟨_,rfl,.start⟩
  | cons a xs ih =>
    obtain ⟨l,w,ok⟩ := ih
    have read : env.write (.app (ofNumber g) (litE (number a))) =
        some (appAt noSorts (const (env.constantAt g []))
          (NumericReading.numeralAt noSorts h (numeral (number a)))) :=
      ArithmeticContext.app rfl (family.spelling _)
    exact ⟨_,ArithmeticContext.app (ArithmeticContext.app (show env.write (atType X listConsName) =
      some (atItem env X listConsName) from rfl) read) w,.next ok⟩

theorem read_iff (family : NumericImport.Family old env hs h) (locals : Locals hs)
    (X g : Name) (number : α → Nat) (values : List α) :
    From (Issued old) ⟨Ω,hs,listedAt noSorts h (const (env.constantAt g []))
      (atItem env X listNilName) (atItem env X listConsName) (stream number values) l⟩ ↔
      env.write (cells X g number values) = some l := by
  rw [SequenceReading.derived_iff ByteListing.clean (ByteListing.quiet locals)]
  obtain ⟨result,found,yes⟩ := spell family X g number values
  rw [found,Option.some.injEq]
  exact ⟨fun answer => yes.unique answer,fun same => same ▸ yes⟩

theorem characters (cs : List Char) :
    stream (N := N) (Ω := Ω) Char.toNat cs = StringSpelling.scalars cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact congrArg (LiteralSyntax.prepend (numeral a.toNat)) ih

theorem octets (xs : List UInt8) :
    stream (N := N) (Ω := Ω) UInt8.toNat xs = LiteralSyntax.bytes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (LiteralSyntax.prepend (numeral a.toNat)) ih

theorem as_bytes (xs : List UInt8) :
    cells `UInt8 `UInt8.ofNat UInt8.toNat xs = Bytes.elements xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (Expr.app (.app (Bytes.withByte listConsName) (Bytes.byteOf b))) ih

end

end LiteralLists
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
