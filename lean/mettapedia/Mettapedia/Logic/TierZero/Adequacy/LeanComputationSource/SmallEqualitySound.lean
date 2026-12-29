module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualitySource
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardInstallation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelativeSelection

/-!
# The quotient soundness statement over small equality

The soundness declaration needs the quotient installation along
with an axiom permission. It contributes no extra computation.
The authored line still distinguishes the two answer universes
after replacing the equality recursor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open UnseenValues (level declared)
open QuotientAdmission (u0 nameConst)
open QuotientAgreement (answer)
open ThreeFamilies (Symbol M Base Host)
open StandardInstallation (soundRecord)
open StandardQuestions (sound)
open Ordinary (params)
open Execution (Checks)

noncomputable section

theorem unused_sound : quotient.env.lookup quotSoundName = none := by
  have names : (request.records.map ConstInfo.name ++
      signature.revision.quotientConstants.map ConstInfo.name ++ [quotSoundName]).Nodup :=
    nodup_of_namesNodupB (by decide +kernel)
  have miss : quotSoundName ∉ (request.records.map ConstInfo.name ++
      signature.revision.quotientConstants.map ConstInfo.name) :=
    fun m => (List.nodup_append.mp names).2.2 _ m _ List.mem_cons_self rfl
  change (signature.revision.quotientConstants.foldl Env.extend
    (request.records.foldl Env.extend Env.empty)).lookup quotSoundName = none
  rw [Env.lookup_foldl_extend_of_not_mem (fun m => miss (List.mem_append_right _ m)),
      Env.lookup_foldl_extend_of_not_mem (fun m => miss (List.mem_append_left _ m))]
  rfl

theorem sound_admission {p : AxiomPolicy} :
    Admits p quotient (.constant soundRecord) ↔ axiomAllowed p quotSoundName false := by
  constructor
  · intro step
    cases (LeanDeclarations.Revised.constant_iff.mp step).2.2 with
    | assumption permitted _ _ _ => exact permitted
  · intro permitted
    exact LeanDeclarations.Revised.constant_iff.mpr ⟨unused_sound,permitted.1,
      (QuotientAdmission.quotSound_step_v438 history.valid installed rfl free unused_sound permitted).1⟩

theorem sound_standard : Admits .standard quotient (.constant soundRecord) :=
  sound_admission.mpr ⟨by
    simp [isQuotFamily,quotSoundName,quotName,quotMkName,quotLiftName,quotIndName],
    by nofun,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem sound_sequence :
    Sequence .standard .empty [.family request,.quotient,.constant soundRecord] :=
  .next equality (.next install.1 (.next sound_standard .empty))

abbrev withSound := quotient.append [soundRecord]

theorem sound_history : Revision.History .standard withSound :=
  .step quotient_history sound_standard.step

theorem sound_equations (df : Equation) : withSound.equations df ↔ df = quotEqn := by
  obtain ⟨more,_⟩ := sound_standard.step.preserves quotient_history.valid
  rw [← only_quotient]
  refine ⟨?_,fun h => more.laws h⟩
  rintro ⟨o,seen,_⟩
  exact ⟨o,seen,quotient_history.valid.active seen⟩

def installedLines : DeclarationOrder.Library Symbol :=
  [(3,StandardQuestions.quotient .v438),(0,line)]

theorem sound_iff (F : Host) (l : T Base (params 1) level) :
    Execution.Uses F .sound installedLines (sound l) ↔ l = answer .v438 u0 := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation Base
  have order : (installedLines.map Prod.fst).Nodup := by
    change ([3,0] : List Symbol).Nodup
    decide +kernel
  rw [ProgramSelection.admission_iff M C F order]
  exact QuotientAdmission.equalClasses_for_published_quotient M C order 3
    (declared (nameConst 0)) .v438 List.mem_cons_self l

theorem article_iff (F : Host) (l : T Base (params 1) level) :
    Checks F .sound [] (article .sound ++ [.publish 5 (sound l)]) ↔ l = answer .v438 u0 := by
  constructor
  · intro good
    have last := (RelativeSelection.split M (old := []) List.nodup_nil good).2
    cases last with
    | publish _ _ ran _ _ => exact (sound_iff F l).mp ran
  · rintro rfl
    apply RelativeSelection.splice M (G := F) (old := []) List.nodup_nil (selected F .sound)
    refine .publish ?_ ?_ ((sound_iff F _).mpr rfl) (.same _) .empty
    · change (5 : Symbol) ∉ [3,0]
      decide +kernel
    · intro i miss
      apply StandardDirectory.local_sound .sound
      intro used
      apply miss
      change i ∈ [3,0]
      exact (List.Perm.swap _ _ []).mem_iff.mp used

theorem wrong_answer (F : Host) :
    ¬ Checks F .sound [] (article .sound ++ [.publish 5 (sound (answer .v436 u0))]) :=
  fun hit => nomatch (article_iff F _).mp hit

end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
