module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualityHeaders
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SourceInterleaving
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardAssumptions

/-!
# The alternative equality article in any application vocabulary

The declared equality mode is irrelevant to formation of the
quotient soundness statement. All three prefixes can be used
under the open policy. Their names are precisely those assigned
to the corresponding standard topics in the larger vocabulary.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace SmallEquality

open Mettapedia.GSLT.Compilation.Correctness
open JudgmentsWithProofs (exists_interpretation movedFrame)
open CodedDerivations (Places)
open OriginalArticle (Steps)
open ThreeFamilies (Symbol M Base modeAt)
open QuotientAdmission (u0)
open FamilyFormation.WrittenOut (noSorts)
open DeclaredFeatures (simpleAt)
open NameTransport (Across move)
open Execution (Checks)
open SelectedSpine (Host)
open Independent (writes)
open BranchSchedule

noncomputable section

namespace Stage

variable {N : Type} [DecidableEq N] {f : Key → N} {xs : List Command}

def sentence := StandardQuestions.sound (QuotientAgreement.answer .v438 (u0 (N := Symbol)))

def original : Stage → Steps Symbol .open
  | .equality => [.publish 0 SmallEquality.line]
  | .classes => SmallEquality.article .open
  | .sound => SmallEquality.article .open ++ [.publish 5 sentence]

theorem open_sound (F : ThreeFamilies.Host) :
    Execution.Uses F .open installedLines sentence := by
  apply StandardAssumptions.sound_open_at_scheme F (v := .v438)
    (mode := modeAt .v438 0 flags) (recursion := simpleAt noSorts)
  · rw [← SmallEquality.scheme]
    exact .tail _ List.mem_cons_self
  exact List.mem_cons_self

theorem checked (s : Stage) (F : ThreeFamilies.Host) : Checks F .open [] s.original := by
  cases s with
  | equality =>
    exact (RelativeSelection.split M (old := []) List.nodup_nil
      (xs := [.publish 0 SmallEquality.line]) (ys := [.publish 3 (StandardQuestions.quotient .v438)])
      (selected F .open)).1
  | classes => exact selected F .open
  | sound =>
    apply RelativeSelection.splice M (G := F) (old := []) List.nodup_nil (selected F .open)
    refine .publish ?_ ?_ (open_sound F) (.same _) .empty
    · change (5 : Symbol) ∉ [3,0]
      decide +kernel
    · intro i miss
      apply StandardDirectory.local_sound .open
      intro used
      apply miss
      change i ∈ [3,0]
      exact (List.Perm.swap _ _ []).mem_iff.mp used

def component (s : Stage) (f : Symbol → N) : Steps N .open :=
  let eq := f 0
  let first := move f SmallEquality.line
  let group := move f (StandardQuestions.quotient .v438)
  match s with
  | .equality => [.publish eq first]
  | .classes => [.publish eq first,.publish (f 3) group]
  | .sound => [.publish eq first,.publish (f 3) group,.publish (f 5) (move f sentence)]

theorem change_names (s : Stage) (f : Symbol → N) : Across f s.original (s.component f) := by
  cases s with
  | equality => exact .publish _ _ .empty
  | classes => exact .publish _ _ (.publish _ _ .empty)
  | sound => exact .publish _ _ (.publish _ _ (.publish _ _ .empty))

omit [DecidableEq N] in
theorem injective (one : Distinct f xs) : Function.Injective (alphabet f) := by
  have act (i : Symbol) : alphabet f i = usual f (CanonicalSchedule.alphabet id i) := by
    fin_cases i <;> rfl
  intro i j same
  rw [act,act] at same
  have hit := usual_injective one same
  fin_cases i <;> fin_cases j <;> first | rfl | cases hit

theorem source (s : Stage) (L : Places N) (one : Distinct f xs) (F : Host N) :
    Checks F .open [] (s.component (alphabet f)) := by
  obtain ⟨G⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  obtain ⟨_,mapped,run,_⟩ := NameTransport.transfer M L (injective one) F
    (old := []) List.nodup_nil (s.checked G)
  exact NameTransport.unique mapped (s.change_names _) ▸ run

theorem labels (s : Stage) (f : Key → N) :
    writes (s.component (alphabet f)) = s.sources.map (f ∘ key) := by
  cases s <;> rfl

end Stage
end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
