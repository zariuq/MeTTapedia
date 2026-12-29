module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PieceDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TwiceChoice
import all Init.Data.Repr
import all Lean.Level

/-!
# Closing the two proofs over the standard libraries

The earlier and current histories give the public observations used in the open derivation. Neither of the two closed results can introduce an extra assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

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

namespace ClosedWitnesses

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open GuardedPremises (Query Facts)
open UnseenValues (convert forAll saying proved)
open DeclarationOrder (Library)
open ThreeFamilies (Symbol M Base Host existence)
open UsingChoice (context)
open StandardSession (book Granted)
open StandardInstallation (choiceRecord finalTheory)
open EarlierStandard (afterAssumptions withQuotient)
open Spec (Expr Revision NonemptyInstalled choiceName)
open Lean4Lean (VLevel)
open QuotientAdmission (u0)
open TwiceChoice

noncomputable section

def theory (pg : Spec.ProjGuardPolicy) : Revision → Revision.Theory
  | .v436 => .legacy pg afterAssumptions withQuotient
  | .v438 => finalTheory

/-- Only use names present in a checked history. A historical
environment supplies the earlier conversion judgment directly. -/
theorem ready (F : Host) (pg : Spec.ProjGuardPolicy) (v : Revision) :
    let t := theory pg v
    Installed t ∧
    (v = .v436 → Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
        (afterAssumptions,withQuotient)) ∧
    (v = .v438 → Revision.History .standard t) ∧
    (∀ x y A, Revision.Derives t 0 .safe [] x y A →
      Spec.TypedDefEq true t.guard t.visible t.equations 0 .safe [] x y A) := by
  intro t
  cases v with
  | v436 =>
    have grant := (StandardSession.granted_iff F .v436 u0).mpr rfl
    obtain ⟨_,history,_,_,_,_,ne⟩ := EarlierStandard.linked
      (StandardFormation.three F .v436) grant.1 pg (.refl _)
    have ax : afterAssumptions.lookup choiceName = some choiceRecord := Spec.Env.lookup_extend_self _ _
    exact ⟨installed ne ax,fun _ => history,by nofun,fun _ _ _ d => d.forget (by nofun)⟩
  | v438 =>
    have grant := (StandardSession.granted_iff F .v438 (QuotientAgreement.answer .v438 u0)).mpr rfl
    obtain ⟨_,history,present,_⟩ := StandardSession.revised grant
    have ne : NonemptyInstalled finalTheory.env := by
      constructor
      all_goals
        apply present.read.mpr
        refine ⟨?_,rfl⟩
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
    have ax : finalTheory.env.lookup choiceName = some choiceRecord := present.read.mpr ⟨List.mem_cons_self,rfl⟩
    exact ⟨installed ne ax,by nofun,fun _ => history,fun _ _ _ d => history.typed d⟩

abbrev spelling (base : Scope Base []) (v : Revision) (e : Expr) :=
  ∃ A b, (start base).write target = some A ∧ (start base).write e = some b ∧
    ∀ F : Host, Execution.Checks F .sealed (context v) [.require (forAll 0 (saying A (proved b)))]

variable {base : Scope Base []} {v : Revision} {t : Revision.Theory}

theorem close {e : Expr} (i : Installed t) (wf : e.LevelWF 0)
    (value : Work t (context v) (start base) [] [] e e target) :
    spelling base v e ∧ Revision.Single .standard t (.thmInfo `Relay.twice 0 target e) := by
  have req : PieceDeclaration.Request (U := 0) M (context v) t (start base) target e resultSort := by
    refine ⟨fun _ => rfl,?_,wf,(ask (base := base) i v).1,value⟩
    simp [z,Spec.Expr.LevelWF,VLevel.WF]
  obtain ⟨⟨A,b,x,y,uses⟩,admitted⟩ := req.theoremAt `Relay.twice .standard rfl
    (by decide) (VLevel.equiv_def.mpr fun _ => rfl)
  refine ⟨⟨A,b,x,y,fun F => .require ?_ (uses F .sealed) .empty⟩,admitted⟩
  intro c absent
  change c ∉ ([6,5,4,3,2,1,0] : List Symbol) at absent
  fin_cases c <;> exact (absent (by decide +kernel)).elim

theorem redex_wf : (answer redex).LevelWF 0 := by
  simp [z,Spec.Expr.LevelWF,VLevel.WF]

theorem applied_wf : (answer applied).LevelWF 0 := by
  change (answer (selectAt witness (.bvar 1) (selectAt witness (has (.bvar 1)) (.bvar 0)))).LevelWF 0
  simp [z,Spec.Expr.LevelWF,VLevel.WF]

/-- Either representation can fill the request. The source program
also compares the distinct proofs, and the receiving revision admits
that comparison at the same dependent statement. -/
theorem checked (base : Scope Base []) (F : Host) (release : Spec.Release)
    (pg : Spec.ProjGuardPolicy) :
    let v := release.revision
    let t := theory pg v
    Granted F v (QuotientAgreement.answer v u0) ∧
    (v = .v436 → Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
        (afterAssumptions,withQuotient)) ∧
    (v = .v438 → Revision.History .standard t) ∧
    (spelling base v (answer redex) ∧ Revision.Single .standard t (.thmInfo `Relay.twice 0 target (answer redex))) ∧
    (spelling base v (answer applied) ∧ Revision.Single .standard t (.thmInfo `Relay.twice 0 target (answer applied))) ∧
    MixedAnswers.Spelled (start base) (answer redex) (answer applied) target (fun l r T =>
      ∀ G : Host, ContextualAnswer.Selected G (Files.Issued (context v)) ⟨[],[],convert l r T⟩) ∧
    Spec.TypedDefEq true t.guard t.visible t.equations 0 .safe [] (answer redex) (answer applied) target := by
  intro v t
  obtain ⟨i,before,after,forget⟩ := ready F pg v
  obtain ⟨_,left,right⟩ := ask (base := base) i v
  obtain ⟨source,typed⟩ := receive base i v
  exact ⟨(StandardSession.editions F release).1,before,after,close i redex_wf left,
    close i applied_wf right,source,forget _ _ _ typed⟩

end

end ClosedWitnesses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
