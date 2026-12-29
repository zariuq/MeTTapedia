module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The computation rule for a class at a checked partial lift

Every recursive appeal is on a strict subexpression of the redex. The source judgment and the permission-sensitive reference equation follow in their respective scopes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace QuotientComputation

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert headSays saying const sameLevel primitive)
open ContextualAssumptions (Locals)
open ApplicationPath (Synthesizes)
open KernelWords (word)
open PartialApplication (Established Remaining)
open Lean4Lean (VLevel)
open Spec (Revision canonicalQuotLiftType)
open QuotientReduction (specLiftInvType specLiftDomain specLiftPartial specLiftRedex liftPartial liftDomain)
open QuotientMembers (liftType liftHead quotientScheme QuotientScope)
open MotiveReading (reindex)

variable {N : Type} {M : Places N} {old : DeclarationOrder.Library N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {h e : T (Names N) Ω UnseenValues.head} {u' v' : T (Names N) Ω level}
    {α r β fn proof : T (Names N) Ω expr}
    {A R B f p : Spec.Expr} {out : Tree} {u v : VLevel} {rev : Revision}

open QuotientSpine (Inputs)
open QuotientReduction (liftRedex QuotLiftArgs)
open Spec (LocalDecl EnvClosed quotEqn)
open QuotientReduction (EqAllowedAt)
open _root_.Lean (DefinitionSafety)
open QuotientMembers (appExpr)

variable {a : Spec.Expr} {arg : T (Names N) Ω expr}
    {t : Revision.Theory} {Γ : List LocalDecl} {U : Nat} {s : DefinitionSafety}

/-- A local induction step. Only the six strict subexpressions of the
redex will be requested from the induction hypothesis. There is no
hypothesis about the typing of the partial application. -/
def Earlier (scope : Scope (Names N) Ω) (old : DeclarationOrder.Library N)
    (hs : Facts Judged (Names N) Ω) (t : Revision.Theory) (U : Nat)
    (s : DefinitionSafety) (Γ : List LocalDecl) (parent : Spec.Expr) :=
  ∀ ⦃x T⦄, sizeOf x < sizeOf parent → Established scope old hs x T →
    Revision.Derives t U s Γ x x T

theorem arguments
    (earlier : Earlier scope old hs t U s Γ (specLiftRedex u v A R B f p a))
    (five : Inputs scope old hs u v A R B f p)
    (sixth : Established scope old hs a A) :
    QuotLiftArgs t U s Γ u v A R B f p a := by
  refine ⟨earlier ?_ five.domain,earlier ?_ five.relation,earlier ?_ five.target,
    earlier ?_ five.function,earlier ?_ five.respects,earlier ?_ sixth⟩
  all_goals
    simp only [specLiftRedex,specLiftPartial,QuotientReduction.specClassApp,Spec.Expr.app.sizeOf_spec]
    omega

theorem reference
    (earlier : Earlier scope old hs t U s Γ (specLiftRedex u v A R B f p a))
    (five : Inputs scope old hs u v A R B f p) (sixth : Established scope old hs a A)
    (context : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (closed : EnvClosed t.visible t.equations) (inst : t.revision.Installed t.env)
    (eq : EqAllowedAt t s) (law : t.equations quotEqn) :
    Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
      (specLiftDomain u A R B) ∧
    Revision.Derives t U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  have inputs := arguments earlier five sixth
  have sourceLevel := ((inputs.hA.forget (fun _ => closed)).levelScope context).2.2
  have targetLevel := ((inputs.hB.forget (fun _ => closed)).levelScope context).2.2
  exact QuotientReduction.quotient_reduction_derives closed inst eq law sourceLevel targetLevel inputs

/-- The selected synthesis supplies all the original argument questions,
fixes the exact output and justifies the equation in the source logic.
This conclusion needs no induction hypothesis about the reference theory. -/
theorem source (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sc : QuotientScope (reindex scope [u,v]) rev h e u' v')
    (quotient : From (Issued old) ⟨Ω,hs,headSays h (quotientScheme e u' rev)⟩)
    (target : From (Issued old) ⟨Ω,hs,sameLevel v' v'⟩)
    (wA : scope.write A = some α) (wR : scope.write R = some r)
    (wB : scope.write B = some β) (wf : scope.write f = some fn)
    (wp : scope.write p = some proof)
    (synthesis : Synthesizes M F (Issued old) hs (liftPartial h v' α r β fn proof) out)
    (element : From (Issued old) ⟨Ω,hs,convert arg arg α⟩) :
    Inputs scope old hs u v A R B f p ∧ out = word M (liftDomain h α r β) ∧
    From (Issued old) ⟨Ω,hs,convert (liftRedex h v' α r β fn proof arg) (appExpr fn arg) β⟩ := by
  obtain ⟨five,rfl⟩ :=
    QuotientSpine.extracted ordered locals sc quotient target wA wR wB wf wp synthesis
  have lift := ApplicationPath.typed (B := Names N) (Files.declaresOnce M ordered) locals synthesis
  exact ⟨five,rfl,QuotientReduction.liftOfClass_from quotient element lift⟩

/-- Two conclusions from one synthesis. The object language derives the
computation at the supplied class. A reference theory licensing that
equation can extend its induction hypothesis across this redex. -/
theorem computation (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sc : QuotientScope (reindex scope [u,v]) t.revision h e u' v')
    (quotient : From (Issued old) ⟨Ω,hs,headSays h (quotientScheme e u' t.revision)⟩)
    (target : From (Issued old) ⟨Ω,hs,sameLevel v' v'⟩)
    (wA : scope.write A = some α) (wR : scope.write R = some r)
    (wB : scope.write B = some β) (wf : scope.write f = some fn)
    (wp : scope.write p = some proof) (wa : scope.write a = some arg)
    (synthesis : Synthesizes M F (Issued old) hs (liftPartial h v' α r β fn proof) out)
    (element : From (Issued old) ⟨Ω,hs,convert arg arg α⟩)
    (earlier : Earlier scope old hs t U s Γ (specLiftRedex u v A R B f p a))
    (context : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (closed : EnvClosed t.visible t.equations) (inst : t.revision.Installed t.env)
    (eq : EqAllowedAt t s) (law : t.equations quotEqn) :
    From (Issued old) ⟨Ω,hs,convert (liftRedex h v' α r β fn proof arg) (appExpr fn arg) β⟩ ∧
    Revision.Derives t U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  obtain ⟨five,_,equation⟩ :=
    source ordered locals sc quotient target wA wR wB wf wp synthesis element
  exact ⟨equation,(reference earlier five ⟨arg,α,wa,wA,element⟩ context closed inst eq law).2⟩

end QuotientComputation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
