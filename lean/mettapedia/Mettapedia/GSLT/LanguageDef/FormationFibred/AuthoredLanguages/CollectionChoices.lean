module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SortedFramedAt
public import Mettapedia.GSLT.Compilation.Uniform.CollectionChoiceControls

/-!
# Two carriers of one kind at one sort

A whole is a bag of left items or a bag of right items: two bare bag constructors build a `Whole`,
with different element sorts, so the grammar is not deterministic (`choice_is_nondeterministic`).
The search guard finds the first of them whatever the elements are. The checked guard finds the one
whose element sort types the elements, and the declarations a checked source term gives read that
sort at the item. A bag whose items have both sorts has two typed occurrences, one per carrier, and a
witness may name either. The declaration is sorted, so along a firing at an item the checked frames
give the hole its sort, the one the witness reads, with no determinism.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.CollectionChoices

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
open Mettapedia.GSLT.Compilation.Uniform.CollectionChoiceControls (language emptyItems source rightBag
  unitName items outer)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (bareKind)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take)

/-- The whole sort. -/
def whole : Index := (FreeTypeContext.empty, .base "Whole")

def leftUnit : Pattern := .apply (unitName false) []
def rightUnit : Pattern := .apply (unitName true) []
def leftBag : Pattern := .collection .hashBag [leftUnit] none

/-! ## The guards -/

/-- **Positive control**: on a bag of left units, both guards read `Left`, where the unit is formed. -/
theorem left_bag_guards :
    (elementSort language whole .hashBag).map Prod.snd = some (.base "Left") ∧
      (elementSortChecked language whole .hashBag [leftUnit]).map Prod.snd = some (.base "Left") ∧
      Formed language (FreeTypeContext.empty, .base "Left") leftUnit :=
  ⟨by decide +kernel, by decide +kernel, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **Negative control**: on a bag of right units, the search guard reads `Left`, where the unit is
not formed, while the checked guard reads `Right`, where it is. -/
theorem right_bag_guards :
    (elementSort language whole .hashBag).map Prod.snd = some (.base "Left") ∧
      ¬ Formed language (FreeTypeContext.empty, .base "Left") rightUnit ∧
      (elementSortChecked language whole .hashBag [rightUnit]).map Prod.snd = some (.base "Right") ∧
      Formed language (FreeTypeContext.empty, .base "Right") rightUnit :=
  ⟨by decide +kernel,
    fun formed => absurd (checkOpenPatternWellSorted_complete formed) (by decide +kernel),
    by decide +kernel, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-! ## The readings along an address -/

/-- The congruence into any element of a bag. -/
def bagCongruence : RewriteRule where
  name := "BagCong"
  typeContext := []
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection .hashBag [.fvar "S"] (some "rest")
  right := .collection .hashBag [.fvar "T"] (some "rest")

/-- The grammar's two carriers, with the congruence into the elements of a bag. -/
def choices : LanguageDef.Source := { language with rewrites := [bagCongruence] }

/-- **Positive control**: at the item of a bag of left units, the head-only reading, the
declarations read from the checked source term (the left carrier) and the type they read all say
`Left`. -/
theorem left_bag_reading :
    typeAt choices (.base "Whole") leftBag [.consume 0] = some (.base "Left") ∧
      viaChecked choices FreeTypeContext.empty [] (.base "Whole") leftBag [.consume 0] =
        some [.authoredCollection 2] ∧
      typeAtVia choices (.base "Whole") leftBag [.consume 0] [.authoredCollection 2] =
        some (.base "Left") := by
  decide +kernel

/-- **Negative control**: at the item of a bag of right units, the head-only reading says `Left`.
The checked source term names the right carrier, and the type read from it is `Right`, the sort
where the item is formed. -/
theorem right_bag_reading :
    typeAt choices (.base "Whole") rightBag [.consume 0] = some (.base "Left") ∧
      viaChecked choices FreeTypeContext.empty [] (.base "Whole") rightBag [.consume 0] =
        some [.authoredCollection 3] ∧
      typeAtVia choices (.base "Whole") rightBag [.consume 0] [.authoredCollection 3] =
        some (.base "Right") := by
  decide +kernel

/-- **Two typed occurrences.** Empty item bags have both item sorts, so a bag of them has two
carriers. The checked source term names the first, reading `Left`; a witness naming the second reads
`Right`. Each is the type of a typed occurrence: the item is formed at both. -/
theorem source_two_witnesses :
    viaChecked choices FreeTypeContext.empty [] (.base "Whole") source [.consume 0] =
        some [.authoredCollection 2] ∧
      typeAtVia choices (.base "Whole") source [.consume 0] [.authoredCollection 2] =
        some (.base "Left") ∧
      typeAtVia choices (.base "Whole") source [.consume 0] [.authoredCollection 3] =
        some (.base "Right") ∧
      Formed choices (FreeTypeContext.empty, .base "Left") emptyItems ∧
      Formed choices (FreeTypeContext.empty, .base "Right") emptyItems :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    checkOpenPatternWellSorted_sound (by decide +kernel),
    checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **A witness naming a declaration of another sort reads nothing**: the left items' constructor
builds a `Left`, not a `Whole`, and an application frame is not a carrier. -/
theorem foreign_witness_refused :
    typeAtVia choices (.base "Whole") rightBag [.consume 0] [.authoredCollection 0] = none ∧
      typeAtVia choices (.base "Whole") rightBag [.consume 0] [.application 3 0] = none := by
  decide +kernel

/-- **The declaration is sorted**: it declares no cuts, and every bare carrier has a base element
type. So the firing theorems apply to this grammar, which is not deterministic. -/
theorem choices_sorted :
    Mettapedia.GSLT.Control.FrameSet.cutUnit choices .hashBag = none ∧
      declaredSortedCheck choices = true := by
  decide +kernel

theorem rightBag_formed : Formed choices whole rightBag :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- A firing at the item of a bag of right units, with any contraction there. -/
theorem right_item_firing {root : Pattern → Pattern → Prop} {y : Pattern} (contracts : root rightUnit y) :
    Mettapedia.GSLT.Control.FramedAt (Mettapedia.GSLT.Control.FrameSet.declared choices) root rightBag
      [.consume 0] (.collection .hashBag [y] none) :=
  .consume (by decide +kernel) rfl (.root contracts)

/-- **Along the firing, the hole is at `Right`**, the sort the witness reads, with no determinism.
The head-only reading says `Left`; its theorem needs a deterministic grammar, and this one is not. -/
theorem right_item_hole {root : Pattern → Pattern → Prop} {y : Pattern} (contracts : root rightUnit y) :
    ∃ t, HoleAt choices (framesChecked choices) whole rightBag [.consume 0] t ∧ t = .base "Right" ∧
      typeAt choices (.base "Whole") rightBag [.consume 0] ≠ some t := by
  obtain ⟨via, t, readVia, readType, -, hole⟩ :=
    typeAtVia_of_framedAt choices_sorted.2 (right_item_firing contracts) ⟨"Whole", rfl⟩ rightBag_formed
  obtain ⟨headOnly, viaIs, readsRight⟩ := right_bag_reading
  have viaIs' : viaChecked choices whole.1 [] whole.2 rightBag [.consume 0] =
      some [.authoredCollection 3] := viaIs
  rw [viaIs'] at readVia
  cases readVia
  have readsRight' : typeAtVia choices whole.2 rightBag [.consume 0] [.authoredCollection 3] =
      some (.base "Right") := readsRight
  rw [readsRight'] at readType
  cases readType
  refine ⟨_, hole, rfl, ?_⟩
  rw [headOnly]
  decide

/-! ## Each carrier cuts with its own unit; the kind-level erasure refuses -/

def leftSort : Index := (FreeTypeContext.empty, .base "Left")
def rightSort : Index := (FreeTypeContext.empty, .base "Right")
def leftPair : Pattern := .collection .hashBag [leftUnit, leftUnit] none
def rightPair : Pattern := .collection .hashBag [rightUnit, rightUnit] none

/-- **The two item carriers flatten with different units**, and the kind-level unit refuses: both
are bare bag constructors. -/
theorem item_units :
    carrierUnit choices (.authoredCollection 0) = some (some (unitName false)) ∧
      carrierUnit choices (.authoredCollection 1) = some (some (unitName true)) ∧
      Mettapedia.GSLT.Control.FrameSet.cutUnit choices .hashBag = none :=
  ⟨by decide +kernel, by decide +kernel,
    cutUnit_refuses (rule₁ := items false) (rule₂ := items true) (by decide +kernel) (by decide +kernel)
      rfl rfl (by decide +kernel)⟩

theorem leftUnit_formed : Formed choices leftSort leftUnit :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem rightUnit_formed : Formed choices rightSort rightUnit :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **The witnessed step cuts both item carriers**, each with its own unit: the empty part of a left
bag packs as the left unit, that of a right bag as the right unit. The declared frames grant no cut of
a bag at all, since the kind-level unit refuses. -/
theorem item_cuts :
    (∃ b, SortedFramedAt choices (fun _ a b => a = b) leftSort leftPair [.group [.stay, .stay]]
        [.authoredCollection 0] b) ∧
      (∃ b, SortedFramedAt choices (fun _ a b => a = b) rightSort rightPair [.group [.stay, .stay]]
        [.authoredCollection 1] b) ∧
      Mettapedia.GSLT.Control.packPart .hashBag (some (unitName true)) [] = rightUnit ∧
      (Mettapedia.GSLT.Control.FrameSet.declared choices).group () .hashBag [leftUnit, leftUnit] none =
        none := by
  refine ⟨⟨_, .group (unit := some (unitName false)) ⟨⟨items false, "items", rfl, rfl, rfl⟩, fun e member => ?_, rfl⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, "Left", rfl, by decide +kernel⟩
      (by decide) ⟨rfl, by decide, by decide, by decide⟩ rfl⟩,
    ⟨_, .group (unit := some (unitName true)) ⟨⟨items true, "items", rfl, rfl, rfl⟩, fun e member => ?_, rfl⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, "Right", rfl, by decide +kernel⟩
      (by decide) ⟨rfl, by decide, by decide, by decide⟩ rfl⟩, rfl, by decide +kernel⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
    subst member
    exact leftUnit_formed
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
    subst member
    exact rightUnit_formed

/-- **Exactness of the erasure is decided.** Without a congruence into bag elements nothing is cut, and
the erasure is exact. With it, the item carriers' cuts are lost, and it is not. -/
theorem erasure_exact_controls : ErasureExact language ∧ ¬ ErasureExact choices :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Each typed occurrence is a step at its own sort -/

/-- The unit law of each item algebra, at its sort: an empty item bag is the left unit at `Left` and
the right unit at `Right`. -/
def unitLaw (s : Index) (a b : Pattern) : Prop :=
  a = emptyItems ∧ ((s.2 = .base "Left" ∧ b = leftUnit) ∨ (s.2 = .base "Right" ∧ b = rightUnit))

def oneEmpty : Pattern := .collection .hashBag [emptyItems] none

theorem emptyItems_left : Formed choices (FreeTypeContext.empty, .base "Left") emptyItems :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem emptyItems_right : Formed choices (FreeTypeContext.empty, .base "Right") emptyItems :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **Positive control: both typed occurrences are steps.** Read through the left whole carrier, the
item is at `Left` and becomes the left unit; read through the right one, it is at `Right` and becomes
the right unit. -/
theorem both_occurrences :
    SortedFramedAt choices unitLaw whole oneEmpty [.consume 0] [.authoredCollection 2]
        (.collection .hashBag [leftUnit] none) ∧
      SortedFramedAt choices unitLaw whole oneEmpty [.consume 0] [.authoredCollection 3]
        (.collection .hashBag [rightUnit] none) := by
  refine ⟨.consume ⟨⟨outer false, "items", rfl, rfl, rfl⟩, fun e member => ?_, rfl⟩ (by decide +kernel)
      rfl (.root ⟨rfl, .inl ⟨rfl, rfl⟩⟩),
    .consume ⟨⟨outer true, "items", rfl, rfl, rfl⟩, fun e member => ?_, rfl⟩ (by decide +kernel)
      rfl (.root ⟨rfl, .inr ⟨rfl, rfl⟩⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact emptyItems_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact emptyItems_right

/-- **Negative control: an occurrence keeps its own sort.** Read through the left whole carrier, the
item cannot become the right unit. -/
theorem left_occurrence_keeps_left :
    ¬ SortedFramedAt choices unitLaw whole oneEmpty [.consume 0] [.authoredCollection 2]
      (.collection .hashBag [rightUnit] none) := by
  intro step
  cases step with
  | consume carrier _ at' inner =>
      cases at'
      cases inner with
      | root contracts =>
          obtain ⟨rule, parameter, at'', -, shape⟩ := carrier.1
          cases at''
          cases shape
          obtain ⟨-, (⟨-, same⟩ | ⟨sort, -⟩)⟩ := contracts
          · exact absurd same (by decide)
          · exact absurd sort (by decide)

/-- **Negative control: the checked guard reads the first occurrence only.** -/
theorem checked_reads_left :
    (elementSortChecked choices whole .hashBag [emptyItems]).map Prod.snd = some (.base "Left") := by
  decide +kernel

/-! ## Axiom audit -/

#print axioms left_bag_guards
#print axioms right_bag_guards
#print axioms left_bag_reading
#print axioms right_bag_reading
#print axioms source_two_witnesses
#print axioms foreign_witness_refused
#print axioms choices_sorted
#print axioms right_item_hole
#print axioms item_units
#print axioms item_cuts
#print axioms erasure_exact_controls
#print axioms both_occurrences
#print axioms left_occurrence_keeps_left
#print axioms checked_reads_left

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.CollectionChoices
