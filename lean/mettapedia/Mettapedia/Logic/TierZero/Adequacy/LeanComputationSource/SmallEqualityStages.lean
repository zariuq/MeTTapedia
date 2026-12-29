module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualitySound
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityComputation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleInterleaving

/-!
# The three cuts of the alternative equality article

Each cut has the exact published prefix of records. Quotient
installation activates precisely one equation. The soundness
declaration preserves it. None of these declarations contributes
a field projection, a reducible body or a natural number type.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open IndependentFamilies (Sequence)
open _root_.Lean (Name)

namespace SmallEquality

open Revision.Core (result)
open StandardInstallation (soundRecord)
open LeanDeclarations.Revised (records)
open BranchSchedule

noncomputable section

inductive Stage
  | equality
  | classes
  | sound

namespace Stage

def events : Stage → List Event
  | .equality => [.family request]
  | .classes => [.family request,.quotient]
  | .sound => [.family request,.quotient,.constant soundRecord]

def sources : Stage → List Entry
  | .equality => [.standard .equality]
  | .classes => [.standard .equality,.standard .quotient]
  | .sound => [.standard .equality,.standard .quotient,.standard .classes]

def theory (s : Stage) : Theory := result .empty s.events

theorem eq_cut : Stage.equality.theory = signature := by
  simp only [theory,events,result,List.foldl_cons,Event.next_eq,List.foldl_nil]
  rfl

theorem quotient_cut : Stage.classes.theory = quotient := by
  simp only [theory,events,result,List.foldl_cons,Event.next_eq,List.foldl_nil]
  rfl

theorem sound_cut : Stage.sound.theory = withSound := by
  simp only [theory,events,result,List.foldl_cons,Event.next_eq,List.foldl_nil]
  rfl

variable (s : Stage)

theorem sequence : Sequence .standard .empty s.events := by
  cases s with
  | equality => exact .next SmallEquality.equality .empty
  | classes => exact declarations
  | sound => exact sound_sequence

theorem history : Revision.History .standard s.theory :=
  (s.sequence.builds .empty).exact_library.1

theorem names : IndependentFamilies.names .empty s.events = s.sources.flatMap exports := by
  cases s <;> rfl

theorem laws (df : Equation) :
    s.theory.equations df ↔ s ≠ .equality ∧ df = quotEqn := by
  cases s with
  | equality =>
    rw [eq_cut]
    exact iff_of_false (fun h => Revision.HistoryControls.no_computation inactive ⟨df,h⟩)
      (fun h => h.1 rfl)
  | classes => rw [quotient_cut,only_quotient, and_iff_right (by nofun)]
  | sound => rw [sound_cut,sound_equations, and_iff_right (by nofun)]

theorem installed (hasQuot : s ≠ .equality) : Revision.v438.Installed s.theory.env := by
  have found := (s.history.valid.active (o := .quotient)
    (show s.theory.registered .quotient quotEqn by
      cases s with
      | equality => exact (hasQuot rfl).elim
      | classes => rw [quotient_cut]; exact .inr ⟨rfl,List.mem_cons_self⟩
      | sound => rw [sound_cut]; exact .inr ⟨rfl,List.mem_cons_self⟩))
  have ok := found.2.1
  rwa [s.history.valid.revision] at ok

theorem flags_at (n : Name) :
    s.theory.index n = if nameEqB eqName n then some flags else none := by
  have common : s.theory.index = signature.index := by
    cases s with
    | equality => rw [eq_cut]
    | classes => rw [quotient_cut]; rfl
    | sound => rw [sound_cut]; rfl
  rw [common]
  change ((List.find? (fun p => nameEqB p.1.name n)
    [(eqDecl.types[0],flags)]).map Prod.snd).orElse (fun _ => none) = _
  simp only [List.find?]
  change (Option.map Prod.snd (match nameEqB eqName n with
    | true => some (eqDecl.types[0],flags)
    | false => none)).orElse (fun _ => none) = _
  cases nameEqB eqName n <;> rfl

theorem no_projections : ProjectionFree.Inactive s.theory := by
  intro n _ _ _ _ _ _ _ _ _ _ _ grant
  rw [Theory.allow,s.history.valid.revision,s.flags_at] at grant
  split at grant <;> cases grant

theorem no_bodies {n : Name} {ci : ConstInfo} (hit : s.theory.visible.lookup n = some ci) :
    ci.deltaValue? = none := by
  rw [Theory.visible,s.history.valid.revision] at hit
  change ((result .empty s.events).env.lookup n).map ConstInfo.hideProof = some ci at hit
  obtain ⟨original,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
  rcases (NameCoverage.lookup Theory.init s.sequence).mp seen with ⟨given,_⟩ | impossible
  · have all : (s.events.flatMap (records .empty)).all
        (fun c => c.hideProof.deltaValue?.isNone) = true := by cases s <;> rfl
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all original given)
  · cases impossible

end Stage

end

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
