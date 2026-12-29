module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierText
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The byte array observed through a first projection

The representation computes through two applications before the constructor becomes visible. The projection permission suffices to obtain the array. Restoring a whole byte array uses eta as well.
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

namespace ByteExpansion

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

open LiteralLists (Operations cells stream list item atItem)
open ListPresentation (Declaration Displays publicType packing)
open ProjectionInputs (record project)
open ConstructorLookup (eta)
open AppliedFamily (field)
open Articles (name)
open Elimination (expandAt)

def body (k : Bytes.Constructors) :=
  Expr.app (.const k.pack []) (.app (Bytes.withByte `Array.mk) (.bvar 0))

def literal (owner : T (Names N) Ω head) (xs : List UInt8) :=
  literalAt noSorts owner (LiteralSyntax.bytes xs)

def builder (env : Scope (Names N) Ω) (k : Bytes.Constructors) := const (env.constantAt k.pack [])

def dataType (env : Scope (Names N) Ω) (k : Bytes.Constructors) := ByteListing.overByte env k.arrayName

/-- Only the functions actually used to build the list and the two
constructors are required. The projection permission is separate. -/
structure Source (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (owner h : T (Names N) Ω head) (k : Bytes.Constructors) : Prop where
  numbers : NumericImport.Family old env hs h
  operations : Operations old env hs `UInt8 `UInt8.ofNat
  array : Compared old env hs (Bytes.withByte `Array.mk) (Bytes.withByte `Array.mk)
    (.forallE Bytes.list (Bytes.array k))
  packed : Compared old env hs (.const k.pack []) (.const k.pack []) (.forallE (Bytes.array k) Bytes.bytes)
  stated : ∃ P o, env.push.write statement.lift = some P ∧
    env.write (packing `UInt8 (body k)) = some o ∧
    From (Issued old) ⟨Ω,hs,headSays owner (textsAt noSorts (revisedAt noSorts) h
      (publicType env `ByteArray) (ByteListing.fromNat env)
      (ByteListing.overByte env listNilName) (ByteListing.overByte env listConsName) P o)⟩

variable {owner : T (Names N) Ω head} {z : T (Names N) Ω eta}
    {d : T (Names N) Ω name} {idx : T (Names N) Ω pos}
    {tail : T (Names N) (expr :: Ω) expr}

theorem declaration (ctx : Aligned N env hs Γ) (seen : Source old env hs owner h k) :
    Declaration old env hs (revisedAt noSorts) owner h `UInt8 `UInt8.ofNat `ByteArray (body k) := by
  let D := ByteListing.overByte env listName
  have domain : env.write Bytes.list = some D := rfl
  have arg : Compared old env.push (inside hs D) (.bvar 0) (.bvar 0) Bytes.list.lift :=
    (ctx.bind domain).variableAt .zeroC
  have arr := LiteralWrapper.under_list (K := Bytes.array k) seen.array D
  have pack := LiteralWrapper.under_list (K := Bytes.bytes) seen.packed D
  exact ⟨seen.numbers,seen.operations,
    ⟨D,domain,LiteralWrapper.apply pack (LiteralWrapper.apply arr arg)⟩,seen.stated⟩

theorem constructor (k : Bytes.Constructors) (xs : List UInt8) :
    (body k).inst (cells `UInt8 `UInt8.ofNat UInt8.toNat xs) = Bytes.expand k xs := by
  rw [LiteralLists.as_bytes]
  change Expr.app (.const k.pack []) (.app (Bytes.withByte `Array.mk) ((Bytes.elements xs).liftN 0)) = _
  rw [Expr.liftN_zero]
  rfl

theorem display (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h k) (xs : List UInt8) :
    Displays old env hs (revisedAt noSorts) (literal owner xs) `ByteArray (Bytes.expand k xs) := by
  have read := ListPresentation.display M ctx levels (declaration ctx seen) UInt8.toNat xs
  rw [LiteralLists.octets,constructor] at read
  exact read

theorem spelled (seen : Source old env hs owner h k) (xs : List UInt8) :
    env.write (Bytes.data xs) =
      some (ByteListing.arrayTerm env (ByteListing.octets env h xs)) :=
  ArithmeticContext.app (show env.write (Bytes.withByte `Array.mk) =
      some (ByteListing.overByte env `Array.mk) from rfl) (ByteListing.write_list seen.numbers xs)

def Structure (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (k : Bytes.Constructors) (z : T (Names N) Ω eta) :=
  From (Issued old) ⟨Ω,hs,record (publicType env `ByteArray) (env.recordAt `ByteArray).1
    (env.recordAt `ByteArray).2 z (builder env k)
    (field (dataType env k) (under (publicType env `ByteArray)))⟩

abbrev firstField (env : Scope (Names N) Ω) (x : TermAt N Ω) :=
  project (env.recordAt `ByteArray).1 (env.recordAt `ByteArray).2 first x

/-- Use the representation clause to project the immediate wrapper,
congruence to pass its two beta reductions, then the position of the
constructor argument to get the data itself. -/
theorem data_only (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h k) (allowed : Structure old env hs k z)
    (xs : List UInt8) :
    From (Issued old) ⟨Ω,hs,convert (firstField env (literal owner xs))
      (ByteListing.arrayTerm env (ByteListing.octets env h xs)) (dataType env k)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  obtain ⟨typed,r,v,w,repr,beta⟩ := display M ctx levels seen xs
  let a := ByteListing.arrayTerm env (ByteListing.octets env h xs)
  have read : env.write (Bytes.expand k xs) = some (appAt noSorts (builder env k) a) :=
    ArithmeticContext.app rfl (spelled seen xs)
  cases Option.some.inj (w.symm.trans read)
  have exposed := LiteralRestoration.data_only typed repr allowed
  have computed := FieldArguments.congruence beta (FieldSpine.permits_first allowed r)
  have ctor := BinderDischarge.compose closed (BinderDischarge.reverse closed beta) beta
  have value := FieldSpine.compute_first allowed a [] ctor
  exact BinderDischarge.compose closed exposed (BinderDischarge.compose closed computed value)

theorem projection (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h k) (allowed : Structure old env hs k z)
    (ready : Bytes.Access t k) (xs : List UInt8) :
    (∃ l, env.write (Bytes.data xs) = some l ∧
      From (Issued old) ⟨Ω,hs,convert (firstField env (literal owner xs)) l (dataType env k)⟩) ∧
    Revision.Derives t 0 .safe Γ (.proj `ByteArray 0 (Bytes.expand k xs)) (Bytes.data xs) (Bytes.array k) :=
  ⟨⟨_,spelled seen xs,data_only M ctx levels seen allowed xs⟩,(ready.realize xs).field⟩

theorem restore (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h k) (allowed : Structure old env hs k (expandAt noSorts))
    (ok : Bytes.compareConstructor t k)
    {rep : Expr} (actual : Bytes.Observed t k Γ xs rep) :
    (∃ v, env.write (Bytes.expand k xs) = some v ∧
      From (Issued old) ⟨Ω,hs,convert (literal owner xs) v (publicType env `ByteArray)⟩) ∧
    Revision.Derives t 0 .safe Γ rep (Bytes.expand k xs) Bytes.bytes :=
  ⟨ListPresentation.restored (display M ctx levels seen xs) (.newer _ _ _ _ _ allowed),
    actual.to_constructor ok⟩

end

end ByteExpansion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
