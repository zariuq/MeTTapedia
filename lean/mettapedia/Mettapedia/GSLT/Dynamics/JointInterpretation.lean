module

public import Mettapedia.GraphTheory.Representation.SourceCollage
public import Mettapedia.GSLT.Dynamics.RevocableIdentifications
public import Mettapedia.TypeTheory.JointObservationDependentDescent

/-!
# The shared record for a family of interpretations

Keep the common refinement of the *consequences* of the identifications,
not merely the consequences of the common generators. This is the coarsest
receiver from which every declared interpretation can be projected,
preserving the original records. It need not preserve enough information
for a future interpretation outside the family.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.JointInterpretation

open _root_.CategoryTheory
open Mettapedia.GraphTheory.Representation SourceAmalgamation
open Mettapedia.TypeTheory.JointObservationDependentDescent
open Mettapedia.TypeTheory.UniversalDependentFamilyDescent

universe u v f
variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  {K : ∀ i, A i ⥤ B} {X : ∀ i, A i ⥤ Type u}
  {W : Type v} (L : W → Links K X) {b : B}

def common : Links K X := fun _ p q => ∀ w, position (L w) p = position (L w) q

/-- The arrow between archives must preserve the originals. -/
def Projects (M N : Links K X) : Prop :=
  ∃ h : SourceCollage.archive M ⟶ SourceCollage.archive N,
    SourceCollage.localPart M h = fun i => (SourceCollage.original N i).hom

theorem minimal (M : Links K X) :
    (∀ w, Projects M (L w)) ↔ M ≤ common L := by
  simp only [Projects, SourceCollage.update_iff]
  exact ⟨fun h a p q e w => h w a p q e, fun h w a p q e => h a p q e w⟩

theorem profile (p q : Ref K X b) :
    position (common L) p = position (common L) q ↔
      ∀ w, position (L w) p = position (L w) q := by
  constructor
  · intro eq w
    have comp : Compatible (common L) (includeSource (L w)) := by
      intro c r s e
      rw [read_inclusion,read_inclusion]
      exact e w
    have h := (forced_iff (common L) p q).mpr
      ((eq_iff _ _ _).mp eq) _ _ comp
    rwa [read_inclusion,read_inclusion] at h
  · intro all
    exact Quot.sound (by
      simpa using Equation.share (L := common L) (p := p) (q := q) all (𝟙 b))

theorem coarsest (M : Links K X) :
    (∀ w, Projects M (L w)) ↔ Projects M (common L) := by
  rw [minimal,Projects,SourceCollage.update_iff]
  simp only [profile]
  exact Iff.rfl

def localViews (i : I) (a : A i) : ObservationFamily.{u,u,v} ((X i).obj a) where
  Index := W
  Target w := Carrier (L w) ((K i).obj a)
  observe w := (includeSource (L w) i).app a

/-- When *all* source-indexed fibres are promised, the combined image of
the views suffices iff not one pair of local records is lost everywhere.
This is fibrewise descent, not substitution coherence for free. -/
theorem dependent_iff :
    (∀ i a, AllFamiliesDescend.{u,max u v,f} (localViews L i a).compatibleReadout) ↔
      Separated (common L) := by
  simp_rw [ObservationFamily.allFamiliesDescend_iff_jointlySeparating]
  rw [← faithful_iff]
  constructor
  · intro joint i a x y eq
    apply joint i a
    exact funext ((profile L (origin K X i a x) (origin K X i a y)).mp eq)
  · intro sep i a x y eq
    apply sep i a
    exact (profile L (origin K X i a x) (origin K X i a y)).mpr (congrFun eq)

/-- Add one reader. A lossless update without rebuilding is possible
exactly when no previously shared pair is separated by the newcomer. -/
theorem extend_iff (new : Links K X) :
    Projects (common L) new ↔
      ∀ b (p q : Ref K X b), (∀ w, position (L w) p = position (L w) q) →
        position new p = position new q :=
  SourceCollage.update_iff _ _

namespace Examples

open PortIncidence PortIncidence.Controls

/-- A faulty field identification collapses two owners at the receiver.
It cannot affect the source, nor be undone by mapping merged records to
a receiver that keeps those owners distinct. -/
theorem cannot_repair_in_place :
    Function.Bijective ((SourceCollage.original crossed false).hom.app SortName.node) ∧
    ¬ Projects crossed agree ∧ Projects (⊥ : Links (here Schema) sourceTables) agree := by
  refine ⟨SourceCollage.at_home .., SourceCollage.no_recovery _ crossed_collapses ok, ?_⟩
  exact (SourceCollage.rebuild agree).exists

open RevocableIdentifications RevocableIdentifications.TwoSources
open Mettapedia.Logic.TheoryModel.LiveSupports

def stages (n : ℕ) := active translators (Translators.live n)

/-- An infinite supply of alternative justifications need not provide
one justification surviving the same worlds. A reader who demands such a
justification cannot be added to the common receiver in place. -/
theorem provenance_matters :
    Separated (common stages) ∧
    ¬ Projects (common stages) (active translators (core (Set.range Translators.live))) := by
  constructor
  · apply (faithful_iff (common stages)).mp
    intro i a x y eq
    exact (faithful_iff _).mpr (always_safe (Translators.live 0)) i a
      ((profile stages (origin (here Schema) sourceTables i a x) (origin (here Schema) sourceTables i a y)).mp eq 0)
  · intro fit
    exact finite_at_every_cut.2 ((extend_iff stages _).mp fit _
      (ref true false) (ref false false) finite_at_every_cut.1)

end Examples
end Mettapedia.GSLT.Dynamics.JointInterpretation
