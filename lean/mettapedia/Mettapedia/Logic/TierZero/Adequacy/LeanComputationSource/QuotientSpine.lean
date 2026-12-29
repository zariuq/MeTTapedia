module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PartialApplication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientContexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the arguments of the partial quotient lift

Take the five supplied terms through the actual primitive type at
its two levels. The last argument of the recursor remains to be
supplied. Its type is the domain in the computation equation.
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

namespace QuotientSpine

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

/-- The five questions, in the order of dependence of the primitive
lift. Every answer is a derivation in the original article context. -/
structure Inputs (scope : Scope (Names N) Ω) (old : DeclarationOrder.Library N)
    (hs : Facts Judged (Names N) Ω) (u v : VLevel) (A R B f p : Spec.Expr) : Prop where
  domain : Established scope old hs A (.sort u)
  relation : Established scope old hs R (.forallE A (.forallE A.lift (.sort .zero)))
  target : Established scope old hs B (.sort v)
  function : Established scope old hs f (.forallE A B.lift)
  respects : Established scope old hs p (specLiftInvType v A R B f)

theorem signature (sc : QuotientScope (reindex scope [u,v]) rev h e u' v') :
    scope.write (canonicalQuotLiftType.instL [u,v]) = some (liftType h e u' v') :=
  (MotiveReading.specialization scope _ _).symm.trans (QuotientMembers.write_quotLiftType sc)

theorem begin_lift (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sc : QuotientScope (reindex scope [u,v]) rev h e u' v')
    (quotient : From (Issued old) ⟨Ω,hs,headSays h (quotientScheme e u' rev)⟩)
    (target : From (Issued old) ⟨Ω,hs,sameLevel v' v'⟩)
    (ok : Synthesizes M F (Issued old) hs (liftPartial h v' α r β fn proof) out) :
    Remaining M ordered scope hs (canonicalQuotLiftType.instL [u,v]) [α,r,β,fn,proof] out := by
  have declared := QuotientMembers.liftMember_from hs quotient target
  exact PartialApplication.start (us := [α,r,β,fn,proof]) ordered locals declared
    (signature sc) ok

private theorem close_gap (x y : Spec.Expr) (n i : Nat) (le : i ≤ n) :
    (x.liftN (n + 1)).inst y i = x.liftN n :=
  Spec.Expr.inst_liftN_gap x y n 0 i (Nat.zero_le _) (by omega)

set_option smartUnfolding true in
set_option maxHeartbeats 1000000 in
theorem recover (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (wA : scope.write A = some α) (wR : scope.write R = some r)
    (wB : scope.write B = some β) (wf : scope.write f = some fn)
    (wp : scope.write p = some proof)
    (calls : Remaining M ordered scope hs (canonicalQuotLiftType.instL [u,v])
      [α,r,β,fn,proof] out) :
    Inputs scope old hs u v A R B f p ∧
    ∃ t, scope.write (specLiftDomain u A R B) = some t ∧ out = word M t := by
  simp only [canonicalQuotLiftType,Spec.Expr.instL,VLevel.inst,List.map_cons,List.map_nil] at calls
  obtain ⟨domain,left⟩ := calls.consume locals wA
  simp [Spec.Expr.inst,Spec.Expr.instVar,Spec.Expr.liftN_zero] at left
  obtain ⟨rel,left⟩ := left.consume locals wR
  simp [Spec.Expr.inst,Spec.Expr.instVar,close_gap] at left
  obtain ⟨target,left⟩ := left.consume locals wB
  simp [Spec.Expr.inst,Spec.Expr.instVar,Spec.Expr.liftN_zero,close_gap] at left
  obtain ⟨fn,left⟩ := left.consume locals wf
  simp [Spec.Expr.inst,Spec.Expr.instVar,Spec.Expr.liftN_zero,close_gap] at left
  obtain ⟨proof,left⟩ := left.consume locals wp
  refine ⟨⟨domain,rel,target,fn,proof⟩,?_⟩
  simpa [specLiftDomain,Spec.Expr.inst,Spec.Expr.instVar,Spec.Expr.liftN_zero,
    close_gap,Spec.Expr.inst_lift_self] using left.result


theorem extracted (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (sc : QuotientScope (reindex scope [u,v]) rev h e u' v')
    (quotient : From (Issued old) ⟨Ω,hs,headSays h (quotientScheme e u' rev)⟩)
    (target : From (Issued old) ⟨Ω,hs,sameLevel v' v'⟩)
    (wA : scope.write A = some α) (wR : scope.write R = some r)
    (wB : scope.write B = some β) (wf : scope.write f = some fn)
    (wp : scope.write p = some proof)
    (ok : Synthesizes M F (Issued old) hs (liftPartial h v' α r β fn proof) out) :
    Inputs scope old hs u v A R B f p ∧ out = word M (liftDomain h α r β) := by
  obtain ⟨args,t,written,same⟩ :=
    recover ordered locals wA wR wB wf wp (begin_lift ordered locals sc quotient target ok)
  have quot : scope.constantAt Spec.quotName [u] = QuotientMembers.quotHead h := sc.quotConst
  have domain : scope.write (specLiftDomain u A R B) = some (liftDomain h α r β) := by
    have lifted : scope.push.write B.lift = some (under β) :=
      (ScopeShift.push_write scope B).trans (congrArg (Option.map under) wB)
    rw [specLiftDomain,Scope.write,Scope.write,Scope.write,Scope.write,quot,wA,wR,lifted]
    rfl
  obtain rfl := Option.some.inj (written.symm.trans domain)
  exact ⟨args,same⟩

end QuotientSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
