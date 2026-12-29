module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ListPresentation
public import Mettapedia.Languages.Lean.Spec.Literals
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Earlier strings expand through a list of characters

The source reduction uses the published declaration with its two arguments. The reference types the constructor using the Prelude signatures for the given environment.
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

namespace EarlierText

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

def fromList := Expr.const stringOfListName []
def body := Expr.app fromList (.bvar 0)

def literal (env : Scope (Names N) Ω) (string : String) := env.literalAt (.strVal string)

/-- All references here are to the same signatures used to spell
the constructor application. The element type is Char. -/
structure Source (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (owner h : T (Names N) Ω head) : Prop where
  numbers : NumericImport.Family old env hs h
  operations : Operations old env hs charName charOfNatName
  ofList : Compared old env hs fromList fromList (.forallE listCharTy (item stringName))
  strings : ∀ s, literal env s = LiteralSyntax.written owner (StringSpelling.scalars s.toList)
  stated : ∃ P o, env.push.write statement.lift = some P ∧
    env.write (packing charName body) = some o ∧
    From (Issued old) ⟨Ω,hs,headSays owner (textsAt noSorts (earlierAt noSorts) h
      (publicType env stringName) (const (env.constantAt charOfNatName []))
      (atItem env charName listNilName) (atItem env charName listConsName) P o)⟩

variable {owner : T (Names N) Ω head} {book : PublicDirectory.Book N} {U : Nat}

theorem spells (book : PublicDirectory.Book N) (M : Places N) (U : Nat) (s : String) :
    literal (StringSpelling.scopeAt book M U .v436) s =
    LiteralSyntax.written (named book.names.texts) (StringSpelling.scalars s.toList) := rfl

theorem declaration (ctx : Aligned N env hs Γ) (seen : Source old env hs owner h) :
    Declaration old env hs (earlierAt noSorts) owner h charName charOfNatName stringName body := by
  let d := atItem env charName listName
  have domain : env.write listCharTy = some d := rfl
  have arg : Compared old env.push (inside hs d) (.bvar 0) (.bvar 0) listCharTy.lift :=
    (ctx.bind domain).variableAt .zeroC
  have shifted := LiteralWrapper.under_list (K := item stringName) seen.ofList d
  exact ⟨seen.numbers,seen.operations,⟨d,domain,LiteralWrapper.apply shifted arg⟩,seen.stated⟩

theorem constructor (cs : List Char) :
    body.inst (cells charName charOfNatName Char.toNat cs) =
      .app fromList (charListToConstructor cs) := by
  change Expr.app fromList ((cells charName charOfNatName Char.toNat cs).liftN 0) = _
  rw [Expr.liftN_zero]
  rfl

theorem source (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h) (s : String) :
    Compared old env hs (.lit (.strVal s)) (strLitToConstructor s) (item stringName) := by
  have read := ListPresentation.display M ctx levels (declaration ctx seen) Char.toNat s.toList
  rw [LiteralLists.characters,constructor] at read
  obtain ⟨v,w,proof⟩ := ListPresentation.restored read (.old _)
  refine ⟨_,v,_,?_,w,rfl,proof⟩
  rw [Scope.write]
  change some (Scope.literal (literal env s)) = _
  rw [seen.strings]
  rfl

theorem agreement (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (seen : Source old env hs owner h) {E : Env} (support : PreludeLiterals E .safe)
    (pg : ProjGuardPolicy) (laws : Spec.Equation → Prop) (U : Nat) (s : String) :
    Compared old env hs (.lit (.strVal s)) (strLitToConstructor s) (item stringName) ∧
    Revision.Derives (.legacy pg E laws) U .safe Γ
      (.lit (.strVal s)) (strLitToConstructor s) (item stringName) :=
  ⟨source M ctx levels seen s,Revision.Derives.legacy_iff.mpr
    (.strLitDF rfl support.string (support.strLit_typed s).1)⟩

end

end EarlierText
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
