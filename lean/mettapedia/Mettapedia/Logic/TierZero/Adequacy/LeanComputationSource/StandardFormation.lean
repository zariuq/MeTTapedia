module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardMethods
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductJudgment
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Formation of the three public headers and their constructors

The sort and product proofs use the actual local contexts. The membership of the equality index comes from a selected type synthesis.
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

namespace StandardFormation

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host env equalityFlags)
open ThreeFamilies (modeAt)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (zeroAt sortAt convert sameLevel prop)
open DeclaredFeatures (simpleAt)
open Spec.Revision.Controls (dataRecord propOnly)
open QuotientAdmission (eqHeader eqFamily u0)
open ChoiceAdmission (nonemptyHeader nonemptyFamily)
open PropextAdmission (iffHeader iffFamily)
open FormationSpine (enter)
open InductiveFiles (Family body)
open GuardedPremises (Query Facts)
open Elimination (inside)
open AppliedFamily (field)
open scoped UnseenValues
open Lean4Lean (VLevel)

noncomputable section

abbrev D : Query Judged Base → Prop := From (Issued [])
abbrev zero {Ω} : T Base Ω level := zeroAt noSorts

variable {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}

theorem closed : (pageOf logicText).Closed Base D := (pageOf logicText).derivesBy_closed

theorem level_zero : D ⟨Ω,hs,sameLevel zero zero⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ closed (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr ⟨show VLevel.zero.WF 0 from trivial,
      show VLevel.zero.WF 0 from trivial,rfl⟩)

theorem upper :
    D ⟨Ω,hs,sameLevel (FieldLevels.sup (ProjectionInputs.productAt noSorts zero zero) zero) zero⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ closed (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr
      ⟨show (VLevel.max (.imax .zero .zero) .zero).WF 0 from by decide,
        show VLevel.zero.WF 0 from trivial,VLevel.equiv_def.mpr (fun _ => rfl)⟩)

theorem sort_valid {u : T Base Ω level} (same : D ⟨Ω,hs,sameLevel u u⟩) :
    D ⟨Ω,hs,convert (sortAt noSorts u) (sortAt noSorts u)
      (sortAt noSorts (FieldSorting.riseAt noSorts u))⟩ := by
  obtain ⟨C⟩ := exists_interpretation Base
  exact (FieldSorting.sort_use hs noSorts (two (kernel! u) (kernel! u))).mp
    ((FieldSorting.rules closed C).1 _ _ _ hs) same

theorem parameter_level :
    D ⟨params 1,Ordinary.context Symbol 1,sameLevel u0 u0⟩ :=
  closed.hypothesis List.mem_cons_self

theorem eq_header :
    FormationSpine.Ready (Issued []) eqHeader (Ordinary.context Symbol 1) zero := by
  refine ⟨⟨_,sort_valid parameter_level⟩,⟨under u0,?_⟩,
    ⟨ProjectionInputs.productAt noSorts (under (under u0)) (FieldSorting.riseAt noSorts zero),?_⟩,?_,trivial⟩
  · exact LocalBinding.lookup (t := sortAt noSorts (under u0)) List.mem_cons_self
  · refine ProductJudgment.derive closed
      (u := under (under u0)) (v := FieldSorting.riseAt noSorts zero) ?_ ?_
    · exact LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact sort_valid level_zero
  · exact (FieldFormation.introduces closed).bindIndex _ ((FieldFormation.introduces closed).sort level_zero)

theorem iff_header :
    FormationSpine.Ready (Issued []) iffHeader (Ordinary.context Symbol 0) zero :=
  ⟨⟨_,sort_valid level_zero⟩,⟨_,sort_valid level_zero⟩,⟨_,sort_valid level_zero⟩,
    (FieldFormation.introduces closed).sort level_zero,trivial⟩

theorem ne_header :
    FormationSpine.Ready (Issued []) nonemptyHeader (Ordinary.context Symbol 1) zero :=
  ⟨⟨_,sort_valid parameter_level⟩,⟨_,sort_valid level_zero⟩,
    (FieldFormation.introduces closed).sort level_zero,trivial⟩


theorem eq_fields (v : Spec.Revision) :
    (eqFamily (N := Symbol)).Checks (Issued []) (enter eqHeader (Ordinary.context Symbol 1))
      zero (modeAt v 1 equalityFlags |> FormationSpine.lift eqHeader) := by
  refine ⟨by nofun,?_⟩
  intro τ present
  obtain rfl := List.mem_singleton.mp present
  refine ⟨List.mem_cons_self,?_⟩
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  have read := ApplicationControls.single_application M F []
  rw [← KernelWords.sort_word] at read
  exact ApplicationPath.typed (B := Base) (Files.declaresOnce M (before := []) List.nodup_nil)
    (ApplicationControls.localFacts Symbol) read

abbrev iffFacts := enter (iffHeader (N := Symbol)) (Ordinary.context Symbol 0)
abbrev iffLocal := inside (inside (inside (Ordinary.context Symbol 0) prop) prop) prop

private theorem next_lookup (t : T Base Ω expr) {x : T Base Ω expr}
    (m : Elimination.bindsAt noSorts x prop ∈ hs) :
    Elimination.bindsAt noSorts (under x) prop ∈ inside hs t := by
  refine List.mem_cons_of_mem _ ?_
  exact List.mem_map_of_mem m
abbrev forward : T Base [expr,expr,expr] expr :=
  field (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero)))
abbrev backward : T Base [expr,expr,expr,expr] expr :=
  field (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))

/-- Both arrows of the equivalence have sort Prop. Their contexts
differ by the first constructor argument. -/
theorem implications {hs : Facts Judged Base [expr, expr, expr]}
    (p : Elimination.bindsAt noSorts (.var (.succ (.succ .zero))) prop ∈ hs)
    (q : Elimination.bindsAt noSorts (.var (.succ .zero)) prop ∈ hs) :
    D ⟨_,hs,convert forward forward (sortAt noSorts (ProjectionInputs.productAt noSorts zero zero))⟩ ∧
    D ⟨_,inside hs forward,
      convert backward backward (sortAt noSorts (ProjectionInputs.productAt noSorts zero zero))⟩ := by
  constructor
  · exact ProductJudgment.derive closed (u := zero) (v := zero)
      (LocalBinding.lookup p) (LocalBinding.lookup (next_lookup _ q))
  · exact ProductJudgment.derive closed (u := zero) (v := zero)
      (LocalBinding.lookup (next_lookup _ q)) (LocalBinding.lookup (next_lookup _ (next_lookup _ p)))

theorem product_zero : D ⟨Ω,hs,sameLevel (ProjectionInputs.productAt noSorts zero zero) zero⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ closed (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr
      ⟨show (VLevel.imax .zero .zero).WF 0 from by decide,
        show VLevel.zero.WF 0 from trivial,VLevel.equiv_def.mpr (fun _ => rfl)⟩)

theorem iff_fields (v : Spec.Revision) :
    (iffFamily (N := Symbol) true).Checks (Issued []) (enter iffHeader (Ordinary.context Symbol 0))
      zero (modeAt v 0 dataRecord |> FormationSpine.lift iffHeader) := by
  refine ⟨fun _ => ?_,?_⟩
  · have tags := EliminationTags.available noParameters M closed iffFacts
    cases v
    · exact tags.old _ tags.data
    · exact tags.data
  intro τ present
  obtain rfl := List.mem_singleton.mp present
  let imp := fun {Ω : List (Ty H Empty)} =>
    ProjectionInputs.productAt noSorts (zero (Ω := Ω)) zero
  have arrows := implications (hs := iffFacts)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨List.mem_cons_self,⟨imp,arrows.1,FieldLevels.introduces closed (.lower upper)⟩,
    ⟨imp,arrows.2,FieldLevels.introduces closed (.lower upper)⟩,?_⟩
  · exact LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem ne_fields (v : Spec.Revision) :
    (nonemptyFamily (N := Symbol)).Checks (Issued []) (enter nonemptyHeader (Ordinary.context Symbol 1))
      zero (modeAt v 1 propOnly |> FormationSpine.lift nonemptyHeader) := by
  refine ⟨by nofun,?_⟩
  intro τ present
  obtain rfl := List.mem_singleton.mp present
  refine ⟨List.mem_cons_self,⟨under (under u0),?_,?_⟩,?_⟩
  · exact LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · cases v
    · exact FieldLevels.introduces closed (.historical level_zero (closed.hypothesis
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact FieldLevels.introduces closed (.free (closed.hypothesis (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · exact LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))


theorem eq_checks (v : Spec.Revision) : InductiveFiles.Checks [] zero (modeAt v 1 equalityFlags)
    (simpleAt noSorts) eqHeader [eqFamily] := by
  refine ⟨eq_header,?_,level_zero,?_,StandardMethods.eq_method⟩
  · intro f m; obtain rfl := List.mem_singleton.mp m; exact eq_fields v
  · apply Elimination.introduces closed
    apply Elimination.Requires.parameter
    apply Elimination.introduces closed
    apply Elimination.Requires.parameter
    apply Elimination.introduces closed
    apply Elimination.Requires.constant level_zero
    exact (AppliedFamily.introduces closed).next (i := .var .zero)
      (AppliedFamily.introduces closed).root

theorem iff_checks (v : Spec.Revision) : InductiveFiles.Checks [] zero (modeAt v 0 dataRecord)
    (simpleAt noSorts) iffHeader [iffFamily true] := by
  refine ⟨iff_header,?_,level_zero,?_,StandardMethods.iff_method⟩
  · intro f m; obtain rfl := List.mem_singleton.mp m; exact iff_fields v
  · apply Elimination.introduces closed
    apply Elimination.Requires.parameter
    apply Elimination.introduces closed
    apply Elimination.Requires.parameter
    cases v
    · apply Elimination.introduces closed
      apply Elimination.Requires.record (w := ConstructorLookup.flag true)
      have arrows := implications (hs := iffLocal)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self)
      change D ⟨_,iffLocal,Determined.ask (.var .zero)
        (field forward (field backward (.var (.succ (.succ .zero)))))⟩
      apply Determined.introduces closed
      apply Determined.Requires.proof (FieldSorting.change_level closed product_zero arrows.1)
      apply Determined.introduces closed
      apply Determined.Requires.proof (FieldSorting.change_level closed product_zero arrows.2)
      exact Determined.introduces closed .head
    · exact Elimination.introduces closed .expand

theorem ne_checks (v : Spec.Revision) : InductiveFiles.Checks [] zero (modeAt v 1 propOnly)
    (simpleAt noSorts) nonemptyHeader [nonemptyFamily] := by
  refine ⟨ne_header,?_,level_zero,?_,StandardMethods.ne_method⟩
  · intro f m; obtain rfl := List.mem_singleton.mp m; exact ne_fields v
  · cases v
    · exact Elimination.introduces closed (.prop true level_zero)
    · exact Elimination.introduces closed (.prop false level_zero)

open Articles (publishing)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open FormationSpine (Header)
open Files (Says)

theorem one (F : Host) (name : Symbol)
    {n : Nat} {Δ : List (Ty H Empty)} {l : T Base (params n) level}
    {e : T Base (params n) elimination} {r : T Base (params n) recTy}
    {h : Header Base (params n) Δ} {fs : List (Family Base Δ)}
    (answers : InductiveFiles.Checks [] l e r h fs)
    (inScope : (publishing Symbol .sealed).Over [] (s := (publishing Symbol .sealed).entry)
      (HeaderArticle.block l e r h fs)) :
    Execution.Checks F .sealed [] [.publish name (HeaderArticle.block l e r h fs)] := by
  obtain ⟨C⟩ := exists_interpretation Base
  have yes : DeclarationOrder.Allows C .sealed [] (HeaderArticle.block l e r h fs) :=
    (TelescopePublication.allows C _).mpr ((InductiveFiles.checks_iff C l e r h fs).mpr answers)
  exact .publish (by nofun) inScope (ProgramSelection.uses M C F yes) (.same _) .empty

theorem three (F : Host) (v : Spec.Revision) : ThreeFamilies.Checked F v := by
  refine ⟨one F 0 (eq_checks v) ?_,one F 1 (iff_checks v) ?_,one F 2 (ne_checks v) ?_⟩
  all_goals cases v <;> intro _ _ <;> rfl

theorem checked (F : Host) :
    Spec.Revision.History .standard StandardInstallation.finalTheory ∧
    (StandardInstallation.library ThreeFamilies.groups StandardInstallation.assumptions).Exact
      StandardInstallation.finalTheory ∧
    StandardInstallation.finalTheory.equations Spec.quotEqn :=
  StandardInstallation.history (three F .v438)


/-- A closed construction. No external acceptance or reference
checking hypothesis is needed. The two lists may be scheduled in
any order on either side of the quotient declaration. -/
theorem end_to_end :
    (∃ F : Host, ThreeFamilies.Checked F .v438 ∧
      StandardQuestions.Roles F .v438 (QuotientAgreement.answer .v438 u0)) ∧
    Spec.Revision.History .standard StandardInstallation.finalTheory ∧
    StandardInstallation.finalTheory.equations Spec.quotEqn ∧
    ∀ Y xs, ThreeFamilies.groups.Perm Y → StandardInstallation.assumptions.Perm xs →
      LeanDeclarations.Revised.Builds .standard StandardInstallation.finalTheory
        (StandardInstallation.library Y xs) ∧
      Spec.Revision.Core.result StandardInstallation.extended xs = StandardInstallation.finalTheory := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  have built := checked F
  exact ⟨⟨F,three F .v438,StandardQuestions.roles F .v438⟩,built.1,built.2.2,
    fun _ _ first last => StandardInstallation.scheduled (three F .v438) first last⟩

end

end StandardFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
