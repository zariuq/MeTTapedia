module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ByteExpansion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a string at the predicate of its actual bytes

The identifier for the string and its byte-array representation select two different declarations. A first projection requires the matching representation and the structure permission.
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

namespace EncodedText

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

open ProjectionInputs (record project)
open ConstructorLookup (eta)
open AppliedFamily (field)
open Elimination (expandAt)
open ListPresentation (publicType)
open IndependentWitnesses (Piece)
open FieldSorting (sort)
open UnseenValues (zeroAt)

variable {j : N} {p : Expr} {z : T (Names N) Ω eta} {str : String}

def builder (env : Scope (Names N) Ω) := const (env.constantAt `String.ofByteArray [])
def test (env : Scope (Names N) Ω) := const (env.constantAt `ByteArray.IsValidUTF8 [])
def property (env : Scope (Names N) Ω) : TermAt N (expr :: Ω) :=
  appAt noSorts (under (test env)) (.var .zero)
def expected (env : Scope (Names N) Ω) (data : TermAt N Ω) := appAt noSorts (test env) data

abbrev text (i : N) (s : String) : TermAt N Ω := ByteExpansion.literal (named i) (Text.utf8 s)

theorem instantiate (env : Scope (Names N) Ω) (data : TermAt N Ω) :
    substitute (property env) data = expected env data := by
  change appAt noSorts (substitute (under (test env)) data) data = _
  rw [ProjectionTrace.dropped]
  rfl

/-- The issued encoding fixes both the constructor and the head
used for the bytes. The two declarations have different names. -/
structure Source (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (i j : N) : Prop where
  strings : ∀ s, env.literalAt (.strVal s) = LiteralSyntax.written (named i) (LiteralSyntax.bytes (Text.utf8 s))
  stated : From (Issued old) ⟨Ω,hs,headSays (named i) (encodedAt noSorts (named j)
    (publicType env stringName) (property env) (builder env))⟩

theorem distinct (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k) : i ≠ j := by
  intro eq
  subst i
  obtain ⟨_,_,_,_,line⟩ := array.stated
  exact RepresentationLink.two_kinds ordered locals line sent.stated

theorem spell (sent : Source old env hs i j) (s : String) :
    env.write (.lit (.strVal s)) = some (text i s) := by
  rw [Scope.write,sent.strings]
  rfl

theorem typed (sent : Source old env hs i j) (s : String) :
    Compared old env hs (.lit (.strVal s)) (.lit (.strVal s)) Text.typeOf :=
  ⟨_,_,_,spell sent s,spell sent s,rfl,WrittenReading.wrapped _ sent.stated⟩

def statedValue (env : Scope (Names N) Ω) (i j : N) (s : String) (q : TermAt N Ω) :=
  representationAt noSorts (text i s) (package noSorts (builder env) (text j s) q)
    (publicType env stringName) (revisedAt noSorts)

theorem needs (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sent : Source old env hs i j) :
    Observation old hs (statedValue env i j str q) ↔
      From (Issued old) ⟨Ω,hs,convert q q (expected env (text j str))⟩ := by
  unfold statedValue text ByteExpansion.literal
  rw [RepresentationLink.encoding M ordered locals sent.stated,instantiate]
  exact ⟨fun h => h.2,fun proof => ⟨rfl,proof⟩⟩

/-- This comparison concerns the literal itself. Its proof has to
use the bytes of this very string even for a data-only projection. -/
theorem wrong_bytes (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sent : Source old env hs i j) {s r : String} (different : s ≠ r) :
    ¬ Observation old hs (representationAt noSorts (text i s)
      (package noSorts (builder env) (text j r) q) (publicType env stringName) (revisedAt noSorts)) :=
  RepresentationLink.encoding_mismatch M ordered locals sent.stated
    (fun same => different ((LiteralSyntax.utf8 s r).mp same))

def Structure (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (z : T (Names N) Ω eta) :=
  From (Issued old) ⟨Ω,hs,record (publicType env stringName) (env.recordAt stringName).1
    (env.recordAt stringName).2 z (builder env)
    (field (publicType env `ByteArray) (field (property env) (under (under (publicType env stringName)))))⟩

abbrev projectData (env : Scope (Names N) Ω) (x : TermAt N Ω) :=
  project (env.recordAt stringName).1 (env.recordAt stringName).2 first x

theorem projection (M : Places N) (locals : Locals hs) (sent : Source old env hs i j)
    (available : Structure old env hs z) (read : Observation old hs (statedValue env i j str q))
    (made : From (Issued old) ⟨Ω,hs,convert (package noSorts (builder env) (text j str) q)
      (package noSorts (builder env) (text j str) q) (publicType env stringName)⟩) :
    From (Issued old) ⟨Ω,hs,convert (projectData env (text i str)) (text j str) (publicType env `ByteArray)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have repr := read.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)
  have self : From (Issued old) ⟨Ω,hs,convert (text i str) (text i str) (publicType env stringName)⟩ :=
    WrittenReading.wrapped _ sent.stated
  have firstStep := LiteralRestoration.data_only self repr available
  have last : From (Issued old) ⟨Ω,hs,convert
      (projectData env (package noSorts (builder env) (text j str) q))
      (text j str) (publicType env `ByteArray)⟩ :=
    FieldSpine.compute_first available (text j str) [q] made
  exact BinderDischarge.compose closed firstStep last

abbrev tailType (env : Scope (Names N) Ω) :=
  field (property env) (under (under (publicType env stringName)))

abbrev ctorType (env : Scope (Names N) Ω) :=
  field (publicType env `ByteArray) (tailType env)

theorem at_bytes (env : Scope (Names N) Ω) (data : TermAt N Ω) :
    substitute (tailType env) data =
      field (expected env data) (under (publicType env stringName)) := by
  let enter : RecursorSubstitution.Map (Names N) (expr :: Ω) Ω := extend data
  change field (substitute (property env) data)
    (RecursorSubstitution.apply (RecursorSubstitution.push enter)
      (under (under (publicType env stringName)))) = _
  rw [instantiate,RecursorSubstitution.under_apply]
  have drop : RecursorSubstitution.apply enter (under (publicType env stringName)) =
      publicType env stringName := ProjectionTrace.dropped data _
  rw [drop]

theorem build (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k)
    (signature : Compared old env hs Text.ctor Text.ctor (.forallE Bytes.bytes Text.body))
    (read : Observation old hs (statedValue env i j str q)) :
    From (Issued old) ⟨Ω,hs,convert (package noSorts (builder env) (text j str) q)
      (package noSorts (builder env) (text j str) q) (publicType env stringName)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  obtain ⟨_,_,_,_,line⟩ := array.stated
  have data : From (Issued old) ⟨Ω,hs,convert (text j str) (text j str) (publicType env `ByteArray)⟩ :=
    WrittenReading.typed _ line
  have head : From (Issued old) ⟨Ω,hs,convert (builder env) (builder env) (ctorType env)⟩ :=
    AdditionImport.at_terms signature rfl rfl rfl
  have fn := ApplicationJudgment.derive closed head data
  change From _ ⟨_,_,convert _ _ (substitute (tailType env) (text j str))⟩ at fn
  rw [at_bytes] at fn
  have made := ApplicationJudgment.derive closed fn ((needs M ordered locals sent).mp read)
  rw [ProjectionTrace.dropped] at made
  exact made

theorem data_only (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k)
    (signature : Compared old env hs Text.ctor Text.ctor (.forallE Bytes.bytes Text.body))
    (available : Structure old env hs z) (read : Observation old hs (statedValue env i j str q)) :
    From (Issued old) ⟨Ω,hs,convert (projectData env (text i str)) (text j str) (publicType env `ByteArray)⟩ :=
  projection M locals sent available read (build M ordered locals sent array signature read)

end

end EncodedText
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
