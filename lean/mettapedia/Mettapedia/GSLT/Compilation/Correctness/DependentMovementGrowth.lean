module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementStages
public import Mettapedia.GSLT.Compilation.Correctness.FilteredSequents

/-!
# Filtered growth of authored dependent movement theories

Each stage can have different declarations, types and movement rules.
A positive answer in the colimit has a subsequent stage at which the
syntax, type choices and complete proof are all witnessed by finite
data. A map need only realize inferences from the images of their
premises. In particular it need not be injective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Consequences

open Hosting.Premises CallReturn
open _root_.CategoryTheory



open ModuleGrammar (Files Reader)
open Motion.Listing (Witness Observation)
open Mettapedia.CategoryTheory (IndDiagram)

open _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom Represents)
open Stage (systems)


noncomputable section

abbrev outputs (X : IndDiagram Stage) := mapDiagram systems X
abbrev realization (X : IndDiagram Stage) := InferenceTheory.ambient (outputs X).F

variable (X : IndDiagram Stage)

abbrev judgment (i : X.I) (q : (X.F.obj i).Judgment) :=
  InferenceTheory.inject (outputs X).F i q

abbrev Holds (i : X.I) (q : (X.F.obj i).Judgment) := (realization X).Holds (judgment X i q)

theorem later {i : X.I} (q : (X.F.obj i).Judgment) :
    Holds X i q ↔ ∃ (j : X.I) (f : i ⟶ j),
      (X.F.obj j).FromFiles (((outputs X).F.map f).map q) := by
  refine (InferenceTheory.holds_iff (outputs X).F (i := i) q).trans ?_
  exact exists_congr fun j => exists_congr fun f =>
    ((X.F.obj j).from_files_iff (((outputs X).F.map f).map q)).symm

theorem certificate {i : X.I} (q : (X.F.obj i).Judgment) :
    Holds X i q ↔ ∃ (j : X.I) (f : i ⟶ j), ∃ n proof,
      (X.F.obj j).issue (((outputs X).F.map f).map q) n = some proof := by
  refine (InferenceTheory.holds_iff (outputs X).F (i := i) q).trans ?_
  refine exists_congr fun j => exists_congr fun f => ?_
  simpa only [Option.isSome_iff_exists] using!
    ((X.F.obj j).search_iff (((outputs X).F.map f).map q)).symm

theorem finite_hypotheses (Γ : (realization X).Judgment → Prop)
    {i : X.I} (q : (X.F.obj i).Judgment) :
    (realization X).Derives Γ (judgment X i q) ↔
      ∃ (j : X.I) (f : i ⟶ j) (ps : List (X.F.obj j).Judgment),
        (∀ p ∈ ps, Γ (judgment X j p)) ∧
        Consequence (X.F.obj j).theory (· ∈ ps) (((outputs X).F.map f).map q).val := by
  refine (InferenceTheory.derives_iff (outputs X).F Γ (i := i) q).trans ?_
  unfold InferenceTheory.Later
  refine exists_congr fun j => exists_congr fun f => ?_
  rw [InferenceTheory.Local,InferenceTheory.finite_hypotheses]
  exact exists_congr fun ps => and_congr_right fun _ => open_iff _ _ _

variable {X Y : IndDiagram Stage}

theorem transport {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (represented : Represents f i j a)
    {q : (X.F.obj i).Judgment} (yes : Holds X i q) :
    Holds Y j ((systems.map a).map q) := by
  have reached := (InferenceTheory.transport (mapHom systems f)).holds yes
  erw [InferenceTheory.transport_inject (represented.map systems) q] at reached
  exact reached

theorem transport_iff {e : X.value ≅ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (represented : Represents e.hom i j a)
    (q : (X.F.obj i).Judgment) : Holds Y j ((systems.map a).map q) ↔ Holds X i q := by
  have p := InferenceTheory.transport_iff (IndDiagram.mapHomIso systems e)
    (fun _ => False) (judgment X i q)
  change (realization Y).Holds ((InferenceTheory.transport (mapHom systems e.hom)).map
    (judgment X i q)) ↔ _ at p
  erw [InferenceTheory.transport_inject (represented.map systems) q] at p
  exact p

theorem reindex_iff {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (q : (X.F.obj (p.obj j)).Judgment) :
    Holds (X.reindex p) j q ↔ Holds X (p.obj j) q :=
  (transport_iff (e := X.reindexIso p) (X.reindex_rep p j) q).symm

end

end Consequences

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.later
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.finite_hypotheses
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.reindex_iff
