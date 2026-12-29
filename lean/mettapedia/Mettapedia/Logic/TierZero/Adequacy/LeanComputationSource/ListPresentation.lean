module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralLists
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From a sequence declaration to an explicit constructor

The numeral family, element conversion and constructor operations are held fixed over the entire sequence. Projection and restoration can use the typed result independently.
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

namespace ListPresentation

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
open LiteralWrapper (withEvidence)

variable {α : Type} {X g Y : Name} {body : Expr} {tagName : T (Names N) Ω head}

def publicType (env : Scope (Names N) Ω) (Y : Name) := const (env.constantAt Y [])

def packing (X : Name) (body : Expr) := withEvidence (list X) statement body

/-- All information required of the published scheme. The value in
the last argument is the actual wrapper. The predicate really is
the closed quantified implication in the scope of its extra variable. -/
structure Declaration (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (ed : T (Names N) Ω edition) (tagName h : T (Names N) Ω head) (X g Y : Name) (body : Expr) : Prop where
  numbers : NumericImport.Family old env hs h
  operations : Operations old env hs X g
  constructor : Under old env hs (list X) body body (item Y).lift
  stated : ∃ P o, env.push.write statement.lift = some P ∧ env.write (packing X body) = some o ∧
    From (Issued old) ⟨Ω,hs,headSays tagName (textsAt noSorts ed h (publicType env Y)
      (const (env.constantAt g [])) (atItem env X listNilName) (atItem env X listConsName) P o)⟩

/-- The immediate representation is the application of two
arguments to a wrapper. It reduces in the source logic to the
constructor expression written by the receiving directory. -/
def Displays (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (ed : T (Names N) Ω edition) (lit : TermAt N Ω) (Y : Name) (value : Expr) :=
  From (Issued old) ⟨Ω,hs,convert lit lit (publicType env Y)⟩ ∧
    ∃ repr v, env.write value = some v ∧
      From (Issued old) ⟨Ω,hs,representationAt noSorts lit repr (publicType env Y) ed⟩ ∧
      From (Issued old) ⟨Ω,hs,convert repr v (publicType env Y)⟩

theorem display (M : Places N) (ctx : Aligned N env hs Γ) (levels : LiteralProof.Levels env)
    (given : Declaration old env hs ed tagName h X g Y body)
    (number : α → Nat) (values : List α) :
    Displays old env hs ed (literalAt noSorts tagName (stream number values)) Y
      (body.inst (cells X g number values)) := by
  obtain ⟨P,o,pred,wrap,seen⟩ := given.stated
  have listOK := LiteralLists.typed M ctx.locals given.numbers given.operations number values
  obtain ⟨l,wlist,made⟩ := LiteralLists.spell given.numbers X g number values
  have sub := ScopeSubstitution.plug pred wlist
  rw [Expr.inst_lift_self] at sub
  obtain ⟨dom,proof⟩ := LiteralProof.source (old := old) M levels ctx
  have wf := proof
  obtain ⟨q,_,_,wq,_⟩ := wf
  have checked := AdditionImport.at_terms proof wq wq sub
  have packed := LiteralWrapper.unpack_body given.constructor listOK dom proof
  have whole := ArithmeticContext.app (ArithmeticContext.app wrap wlist) wq
  have extract := packed
  obtain ⟨_,v,_,_,w,_⟩ := extract
  refine ⟨WrittenReading.typed _ seen,package noSorts o l q,v,w,?_,?_⟩
  · exact WrittenReading.exact_steps.generate (pageOf logicText).derivesBy_closed
      (.sequence _ _ _ _ _ _ _ _ _ _ _ _ seen (SequenceReading.derive made) checked)
  · exact AdditionImport.at_terms packed whole w rfl

theorem restored {value : Expr} (shown : Displays old env hs ed x Y value)
    (ok : LiteralRestoration.CanRestore (From (Issued old))
      ⟨Ω,hs,LiteralRestoration.availableAt noSorts ed (publicType env Y)⟩) :
    ∃ v, env.write value = some v ∧ From (Issued old) ⟨Ω,hs,convert x v (publicType env Y)⟩ := by
  obtain ⟨_,_,v,w,step,application⟩ := shown
  exact ⟨v,w,BinderDischarge.compose (pageOf logicText).derivesBy_closed
    (LiteralRestoration.restore step ok) application⟩

end

end ListPresentation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
