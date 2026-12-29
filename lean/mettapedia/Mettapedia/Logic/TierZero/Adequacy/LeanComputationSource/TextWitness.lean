module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EncodedText
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# One validity proof at two presentations of the bytes

The array and the string supply independent eta permissions. The array permits transporting an existing proof to the literal. String eta permits using the constructor with that very proof.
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

namespace TextWitness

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

open Elimination (expandAt)
open ConstructorLookup (eta)
open AppliedFamily (field)
open EncodedText (builder test expected Source statedValue projectData Structure)
open ListPresentation (publicType)
open IndependentWitnesses (Piece)
open UnseenValues (sortAt zeroAt)

variable {j : N} {p : Expr} {z : T (Names N) Ω eta} {str : String}

/-- One proof, spelled in the receiving directory. The source asks
about a byte literal and the reference asks about its representation. -/
def Evidence (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (t : Theory) (Γ : List LocalDecl) (i j : N) (k : Bytes.Constructors) (s : String) (p : Expr) :=
  (∃ q, env.write p = some q ∧ Observation old hs (statedValue env i j s q)) ∧
  Revision.Derives t 0 .safe Γ p p (Text.valid (Bytes.expand k (Text.utf8 s)))

abbrev Signature (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) :=
  Compared old env hs Text.ctor Text.ctor (.forallE Bytes.bytes Text.body)

/-- A byte-array comparison can transport validity only through the
typed predicate. This step makes no appeal to string eta. -/
theorem predicate (decl : Compared old env hs Text.predicate Text.predicate (.forallE Bytes.bytes (.sort .zero)))
    (data : From (Issued old) ⟨Ω,hs,convert x v (publicType env `ByteArray)⟩) :
    From (Issued old) ⟨Ω,hs,convert (expected env x) (expected env v)
      (sortAt noSorts (env.universeAt .zero))⟩ := by
  have yes : From (Issued old) ⟨Ω,hs,convert (test env) (test env)
      (field (publicType env `ByteArray) (under (sortAt noSorts (env.universeAt .zero))))⟩ :=
    AdditionImport.at_terms decl rfl rfl rfl
  have opened := ApplicationJudgment.derive (pageOf logicText).derivesBy_closed yes data
  rw [ProjectionTrace.dropped] at opened
  exact opened

theorem from_piece (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k)
    (available : ByteExpansion.Structure old env hs k (expandAt noSorts))
    (ok : Bytes.compareConstructor t k)
    (decl : Compared old env hs Text.predicate Text.predicate (.forallE Bytes.bytes (.sort .zero)))
    (given : Piece M old t 0 .safe env hs Γ p p (Text.valid (Bytes.expand k (Text.utf8 str)))) :
    Evidence old env hs t Γ i j k str p := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have act := (Bytes.payload_sound (Bool.and_eq_true_iff.mp ok).1).realize (Γ := Γ) (Text.utf8 str)
  obtain ⟨⟨data,w,eq⟩,_⟩ := ByteExpansion.restore M ctx levels array available ok act
  obtain ⟨proof,reference⟩ := given.assemble ctx
  have read := proof
  obtain ⟨q,_,_,wq,_⟩ := read
  have atData : From (Issued old) ⟨Ω,hs,convert q q (expected env data)⟩ :=
    AdditionImport.at_terms proof wq wq (ArithmeticContext.app rfl w)
  have change := predicate decl (BinderDischarge.reverse closed eq)
  have atLiteral := FieldSorting.change_type closed change atData
  exact ⟨⟨q,wq,(EncodedText.needs M ordered ctx.locals sent).mpr atLiteral⟩,reference⟩

theorem projection (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (ctx : Aligned N env hs Γ) (sent : Source old env hs i j)
    (array : ByteExpansion.Source old env hs (named j) h k)
    (signature : Signature old env hs) (available : Structure old env hs z)
    (access : Text.Access t) (read : Bytes.payload t k)
    (proof : Evidence old env hs t Γ i j k str p) :
    From (Issued old) ⟨Ω,hs,convert (projectData env (EncodedText.text i str)) (EncodedText.text j str) (publicType env `ByteArray)⟩ ∧
    Text.Observed t k Γ str (Text.mk (Bytes.expand k (Text.utf8 str)) p) (Bytes.expand k (Text.utf8 str)) := by
  obtain ⟨⟨_,_,shown⟩,valid⟩ := proof
  exact ⟨EncodedText.data_only M ordered ctx.locals sent array signature available shown,
    access.realize read valid⟩

/-- Only string eta is needed to restore the enclosing constructor
with the byte literal still intact. -/
theorem restore (M : Places N) (locals : Locals hs) (available : Structure old env hs (expandAt noSorts))
    (read : Observation old hs (statedValue env i j str q)) :
    From (Issued old) ⟨Ω,hs,convert (EncodedText.text i str)
      (package noSorts (builder env) (EncodedText.text j str) q) (publicType env stringName)⟩ :=
  LiteralRestoration.restore
    (read.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)) (.newer _ _ _ _ _ available)

theorem substitute_data (signature : Signature old env hs)
    (same : From (Issued old) ⟨Ω,hs,convert x v (publicType env `ByteArray)⟩)
    (valid : From (Issued old) ⟨Ω,hs,convert q q (expected env x)⟩) :
    From (Issued old) ⟨Ω,hs,convert (package noSorts (builder env) x q)
      (package noSorts (builder env) v q) (publicType env stringName)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  have fn : From (Issued old) ⟨Ω,hs,convert (builder env) (builder env) (EncodedText.ctorType env)⟩ :=
    AdditionImport.at_terms signature rfl rfl rfl
  have pair := ApplicationJudgment.derive closed fn same
  change From _ ⟨_,_,convert _ _ (substitute (EncodedText.tailType env) x)⟩ at pair
  rw [EncodedText.at_bytes] at pair
  have result := ApplicationJudgment.derive closed pair valid
  rw [ProjectionTrace.dropped] at result
  exact result

/-- The selected source compares the literal to the public constructor
applied to the explicit expansion. The typed reference may start from
any string with the observed data. Neither eta check is implicit. -/
theorem full (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k)
    (signature : Signature old env hs)
    (inner : ByteExpansion.Structure old env hs k (expandAt noSorts))
    (outer : Structure old env hs (expandAt noSorts))
    (ok : Text.compareExpanded t k)
    (proof : Evidence old env hs t Γ i j k str p)
    {r raw : Expr} (seen : Text.Observed t k Γ str r raw) :
    Compared old env hs (.lit (.strVal str)) (Text.mk (Bytes.expand k (Text.utf8 str)) p) Text.typeOf ∧
    Revision.Derives t 0 .safe Γ r (Text.mk (Bytes.expand k (Text.utf8 str)) p) Text.typeOf := by
  obtain ⟨⟨q,w,shown⟩,typed⟩ := proof
  have ba := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨⟨v,read,eq⟩,_⟩ := ByteExpansion.restore M ctx levels array inner ba seen.content
  have valid := (EncodedText.needs M ordered ctx.locals sent).mp shown
  have done := BinderDischarge.compose (pageOf logicText).derivesBy_closed
    (restore M ctx.locals outer shown) (substitute_data signature eq valid)
  exact ⟨⟨_,_,_,EncodedText.spell sent str,ArithmeticContext.app (ArithmeticContext.app rfl read) w,rfl,done⟩,
    seen.to_expansion ok typed⟩

theorem checked (M : Places N) (F : SelectedSpine.Host N) (ordered : (old.map Prod.fst).Nodup)
    (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (sent : Source old env hs i j) (array : ByteExpansion.Source old env hs (named j) h k)
    (signature : Signature old env hs)
    (decl : Compared old env hs Text.predicate Text.predicate (.forallE Bytes.bytes (.sort .zero)))
    (inner : ByteExpansion.Structure old env hs k (expandAt noSorts))
    (outer : Structure old env hs (expandAt noSorts))
    (ok : Text.compareExpanded t k)
    (given : Piece M old t 0 .safe env hs Γ p p (Text.valid (Bytes.expand k (Text.utf8 str))))
    {r raw : Expr} (seen : Text.Observed t k Γ str r raw) :
    Spelled env (.lit (.strVal str)) (Text.mk (Bytes.expand k (Text.utf8 str)) p) Text.typeOf
      (fun a b T => ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,convert a b T⟩) ∧
    Revision.Derives t 0 .safe Γ r (Text.mk (Bytes.expand k (Text.utf8 str)) p) Text.typeOf := by
  have use := from_piece M ordered ctx levels sent array inner (Bool.and_eq_true_iff.mp ok).2 decl given
  obtain ⟨compared,typed⟩ := full M ordered ctx levels sent array signature inner outer ok use seen
  exact ⟨compared.receive M F,typed⟩

end

end TextWitness
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
