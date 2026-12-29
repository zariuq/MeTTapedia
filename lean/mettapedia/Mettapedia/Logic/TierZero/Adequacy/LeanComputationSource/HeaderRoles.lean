module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderContributions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryPermissions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardRoles

/-!
# Rechecking the standard roles without computational equations

The standard whitelist and the stored name fix the declaration
of each permitted assumption. Its type can be formed again from
the previous public records. The same records support the quotient
admission rule even after the preceding equations are forgotten.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace IndependentSignatures

open QuotientAdmission (SafeEqDecl)
open LeanDeclarations.Revised (constant_iff quotient_iff)

variable {t : Theory} {n : Name} {U : Nat} {T : Expr} {risk : Bool}
    (history : Revision.History .standard t)
include history

theorem equality_safe (installed : EqInstalled t.env) : SafeEqDecl t.env := by
  obtain ⟨np,ni,nn,all,c,recFlag,reflFlag,risk,head,ctor⟩ := installed
  have seen : t.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType np ni nn all [c] recFlag reflFlag risk) := by
    rw [Theory.visible,history.valid.revision]
    exact Env.lookup_hideProofs head
  have safe := NameCoverage.visible_allowed rfl rfl history seen
  have no : risk = false := Bool.eq_false_iff.mpr (fun bad => nomatch safe.1 bad)
  subst risk
  exact ⟨_,_,_,_,_,_,_,head,ctor⟩

theorem assumption_type (old : Revision.Single .standard t (.axiomInfo n U T risk)) :
    RevisionProducts.Formed (headers t) .safe U [] T := by
  cases old with
  | assumption allowed condition _ _ =>
    have name : n ∈ [propextName,quotSoundName,choiceName] := allowed.2.2
    have canonical := condition rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at name
    rcases name with rfl | rfl | rfl
    · have separate : propextName ≠ quotSoundName := by simp [propextName,quotSoundName]
      rw [Revision.canonical,ite_eq_right separate] at canonical
      obtain ⟨rfl,rfl,eq,iff⟩ := propext_canonical_iff.mp canonical
      exact ⟨_,PropextAdmission.propextType_typed (equality_safe (t := t) history eq) iff⟩
    · rw [Revision.canonical,ite_eq_left rfl] at canonical
      obtain ⟨rfl,rfl,installed⟩ := canonical
      have right := TypeFormation.Protected.of_history rfl history
      exact QuotientAdmission.soundType_typed (t := headers t) installed (right installed)
    · have separate : choiceName ≠ quotSoundName := by simp [choiceName,quotSoundName]
      rw [Revision.canonical,ite_eq_right separate] at canonical
      obtain ⟨rfl,rfl,ne⟩ := choice_canonical_iff.mp canonical
      exact ⟨_,ChoiceAdmission.choiceType_typed ne⟩

theorem assumption_without_equations (old : Revision.Single .standard t (.axiomInfo n U T risk)) :
    Revision.Single .standard (headers t) (.axiomInfo n U T risk) := by
  obtain ⟨_,typed⟩ := assumption_type history old
  cases old with
  | assumption allowed condition scope _ =>
    have safe : risk = false := Bool.eq_false_iff.mpr (fun bad => nomatch allowed.2.1 bad)
    subst risk
    exact .assumption allowed condition scope typed

theorem header_assumption (step : Admits .standard t (.constant (.axiomInfo n U T risk))) :
    Admits .standard (headers t) (.constant (.axiomInfo n U T risk)) := by
  obtain ⟨free,named,old⟩ := constant_iff.mp step
  exact constant_iff.mpr ⟨free,named,assumption_without_equations history old⟩

theorem header_install (step : Admits .standard t .quotient) :
    Admits .standard (headers t) .quotient := by
  obtain ⟨empty,equality,free⟩ := (quotient_iff.mp step).1
  obtain ⟨ready,_,_,law,_⟩ := QuotientAdmission.quotient_step_v438 (headers_valid history.valid)
    (equality_safe (t := t) history equality) empty free
  exact quotient_iff.mpr ⟨ready,law⟩

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
