module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FinalGroup
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CollectedFamilies

/-!
# Publication after an arbitrary ordinary prefix

The printed group may omit the levels of its fields. A successful
article supplies a single labeling of all constructors and a genuine
sequence of revised declarations. The resulting library contains
exactly the records and equations of the submitted commitments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Core (Event result)
open Revision.Layout (Request)
open _root_.Lean (Name)
open FamilyControls (Directory)
open OrdinaryPrefix (active)
open OrdinaryAgreement (Distinct)
open Articles (Policy)
open OriginalArticle (Steps)
open OrdinaryArticleAgreement (Action Encoding publications)
open Execution (Checks)
open SelectedSpine (Host)
open FamilyReading (Display Format line Indexing)
open Ordinary (params)
open Files (Names)
open InductiveFiles (Family)
open FormationSpine (Header)
open RowPermissions (marker)
open PublicationOrder (Vacant)
open FieldUniverses (Assignment)
open FamilyRecords (annotateRequest)
open FamilyDomains (InhabitedSort)
open LeanDeclarations.Revised (Admits Builds collect)
open IndependentFamilies (Sequence)
open CollectedFamilies (Justified)

namespace FinalGroup

noncomputable section

def values (xs : List Action) := (publications xs).map Event.constant

def commitments (xs : List Action) (r : Request) := values xs ++ [.family r]

variable {r : Request} {xs : List Action}

theorem prior (xs : List Action) : result .empty (values xs) = theory xs := by
  rw [values,← ArticleJoining.issued,ArticleJoining.outcome]

theorem unused (separate : List.Disjoint (r.records.map ConstInfo.name)
    ((publications xs).map ConstInfo.name)) : Vacant (theory xs) (.family r) := by
  refine ⟨?_,by nofun⟩
  intro c mem
  have clear : c.name ∉ (publications xs).map ConstInfo.name :=
    separate (List.mem_map_of_mem mem)
  exact Env.lookup_foldl_extend_of_not_mem (E := Env.empty) clear

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N}
    {a : Features} {flags : List Features} {refer : N → Name} {p : Policy}
    {α : AxiomPolicy} {i : Option N} {ss : Steps N p}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)}

variable (input : Encoding M d refer α p ss xs) (labels : Distinct d (active d refer))
    (display : Display (current M d refer ss xs r.d.uvars) r.d (marker r) h ms)
    (fmt : Format r a flags) (vacant : Vacant (theory xs) (.family r))
    (seed : 1 < r.d.norig → InhabitedSort (theory xs) .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (index : Indexing (theory xs) r.d)
include input labels display fmt vacant seed index

theorem restore (yes : Earlier α xs) (tests : ∀ q ∈ PublicArticle.family r a, q.holds (theory xs)) :
    ∃ pick : Assignment, Admits α (theory xs) (.family (annotateRequest pick r)) := by
  obtain ⟨before,run,_⟩ := prefix_data input yes
  have q := (PublicArticle.at_family (r := r)
    (R := current M d refer ss xs r.d.uvars) rfl a).mp tests
  obtain ⟨pick,basis⟩ := FamilyReading.recover display (.ordinary (before.exactBook labels _))
    rfl fmt vacant yes.prior seed index q α
  exact ⟨pick,(FamilyAdmission.admissible run.valid).mpr basis⟩

theorem answered (name : ∀ j, i = some j → refer j = r.d.typeName 0)
    (F : Host N) (run : Checks F p []
      (ss ++ last p i (line r (current M d refer ss xs r.d.uvars) a h ms))) :
    Sequence α .empty (values xs) ∧
      ∃ pick : Assignment, Admits α (theory xs) (.family (annotateRequest pick r)) := by
  obtain ⟨yes,tests⟩ := (comparison input labels display fmt vacant name F).mp run
  exact ⟨PrintedNames.constants.mpr yes.1,restore input labels display fmt vacant seed index yes tests⟩

variable {j : N} (name : refer j = r.d.typeName 0)
    (F : Host N) (run : Checks F p []
      (ss ++ [.publish j (line r (current M d refer ss xs r.d.uvars) a h ms)]))
include name F run

theorem publication :
    ∃ pick : Assignment, Sequence α .empty (commitments xs (annotateRequest pick r)) := by
  obtain ⟨first,pick,step⟩ := answered input labels display fmt vacant seed index
    (i := some j) (by intro k eq; cases eq; exact name) F run
  rw [← prior] at step
  exact ⟨pick,Sequence.split.mpr ⟨first,.next step .empty⟩⟩

theorem library :
    Builds α (result .empty (commitments xs r)) (collect .empty .empty (commitments xs r)) ∧
    History α (result .empty (commitments xs r)) ∧
    (collect .empty .empty (commitments xs r)).Exact (result .empty (commitments xs r)) := by
  obtain ⟨pick,issued⟩ := publication input labels display fmt vacant seed index name F run
  have done : Justified α .empty (commitments xs r) :=
    ⟨_,CollectedFamilies.append (CollectedFamilies.original (values xs)) (.cons (.fields pick r) .nil),issued⟩
  have built := done.builds .empty
  exact ⟨built,built.exact_library⟩

end
end FinalGroup
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
