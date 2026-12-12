module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullStructuralComparison
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedOpenCallControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastChecked

@[expose] public section

/-!
# Open compound type comparisons at reached calls

The nonlinear formal `(Pair $t $t)` first sees an incompatible type
in the current space, then a compatible type in an imported space.
A later declaration and an untyped route are also present.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullOpenCompoundControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type (TypeMatchRel)
open Spec.Match.Merge
open Mettapedia.Machines.ReadOnlyQuery
open HEImportedPullControls (a b f x source thread)
open HEImportedOpenCallControls (decl)
open HEPullApplicability (PlanResult)
open HEPullStructuralComparison (Limits family comparison)

def pair (left right : Atom) : Atom := .expression [.symbol "Pair", left, right]
def repeated : Atom := pair (.var "t") (.var "t")
def bad : Atom := pair a b
def good : Atom := pair b b

def limits : Limits := ⟨8,8,8⟩
def uncovered : Limits := ⟨0,8,8⟩

abbrev matcher := Spec.Match.Merge.equalityGroundedSemantic

def assigned (type : Atom) : Bindings := Bindings.empty.assign "t" type

private theorem empty_merge (before : Bindings) : MergeRel matcher before Bindings.empty before :=
  .mk (.refl []) .nil

private theorem scalar_match (name : String) :
    MatchRel matcher (.var "t") (.symbol name) (assigned (.symbol name)) := by
  apply MatchRel.varNonVar rfl
  exact semanticLoopFree_single_assignment (by intro occurs; cases occurs)

private theorem add_to_empty (name : String) :
    MergeRel matcher Bindings.empty (assigned (.symbol name)) (assigned (.symbol name)) := by
  refine .mk ?_ (MergeConstraintsRel.value (.fresh rfl) .nil)
  simp [assigned, constraints, Bindings.assign, Bindings.empty, Bindings.isBound, Bindings.lookup,
    List.eraseDups_cons]

private theorem scalar_update {before after : Bindings} (name : String)
    (undefined : Atom.symbol name ≠ Atom.undefinedType) (top : Atom.symbol name ≠ Atom.atomType)
    (merged : MergeRel matcher before (assigned (.symbol name)) after)
    (coherent : ∀ first later, before.classValues "t" = first :: later →
      ClassTypeComparison.Closed first ∧ ValuesAgree (first :: later)) :
    after ∈ ClassTypeComparison.compare before "t" (.symbol name) := by
  apply ((ClassTypeComparison.source_iff before "t" (.symbol name) rfl undefined top coherent after).1).mp
  exact .structural (by decide) (by decide) undefined top (scalar_match name) merged

/-- Even the raw judgment rejects unequal symbols at the two occurrences of
the pattern variable. This is stronger than absence of a finite model. -/
theorem nonlinear_mismatch_excludes_every_raw_record (before output : Bindings) :
    ¬ TypeMatchRel repeated bad before output := by
  intro typed
  obtain ⟨matched, walked, _⟩ := typed.structural_of_nonWildcard
    (by decide) (by decide) (by decide) (by decide)
  change MatchRel matcher (.expression [.symbol "Pair", .var "t", .var "t"])
    (.expression [.symbol "Pair", .symbol "A", .symbol "B"]) matched at walked
  cases walked with
  | expression items _ =>
    cases items with
    | cons head merged tail =>
      cases head with
      | symSym =>
        cases mergeRel_empty_right_eq merged
        cases tail with
        | cons left first remaining =>
          cases left with
          | varNonVar _ _ =>
            have seeds := scalar_update "A" (by decide) (by decide) first (by
              intro old later same
              change [] = old :: later at same
              cases same)
            have firstWord : ClassTypeComparison.compare Bindings.empty "t" (.symbol "A") = [assigned a] := by
              decide
            rw [firstWord] at seeds
            obtain rfl := List.mem_singleton.mp seeds
            cases remaining with
            | cons right second _ =>
              cases right with
              | varNonVar _ _ =>
                have no : ∀ head rest, (assigned a).classValues "t" = head :: rest →
                    ClassTypeComparison.Closed head ∧ ValuesAgree (head :: rest) := by
                  intro head rest same
                  change [a] = head :: rest at same
                  obtain ⟨rfl,rfl⟩ := List.cons.inj same
                  exact ⟨rfl,by simp [ValuesAgree]⟩
                have impossible := scalar_update "B" (by decide) (by decide) second no
                have unequal : b ≠ a := by decide
                change _ ∈ (if b = a then [assigned a] else []) at impossible
                simp [unequal] at impossible

theorem repeated_record_is_permitted :
    TypeMatchRel repeated good Frame.empty.bindings (assigned b) := by
  have stable : MergeRel matcher (assigned b) (assigned b) (assigned b) := by
    refine .mk (order := [.value "t" b]) ?_
      (.value (.same (first := b) (rest := []) ?_ (by simp [ValuesAgree]) rfl) .nil)
    · simp [assigned, b, constraints, Bindings.assign, Bindings.empty, Bindings.isBound, Bindings.lookup,
        List.eraseDups_cons]
    · decide
  have witnessed : MatchRel matcher repeated good (assigned b) := MatchRel.expression
    (MatchListAccRel.cons (.symSym "Pair" semanticLoopFree_empty) (empty_merge _)
      (.cons (scalar_match "B") (add_to_empty "B") (.cons (scalar_match "B") stable .nil)))
    (semanticLoopFree_single_assignment (by intro occurs; cases occurs))
  exact .structural (by decide) (by decide) (by decide) (by decide) witnessed (add_to_empty "B")

def winningEnvironment : Entry.Value.Environment := [("t", .symbol "B")]

theorem repeated_annotated_match :
    Entry.Value.UnifyRel Policy.ready.rebuilding Frame.empty.environment (.ofAtom repeated) (.ofAtom good)
      winningEnvironment := by
  apply CheckedAnnotatedUnification.solve_sound (fuel := 8)
  cbv

def winningFrame : Frame :=
  (HEPullApplicability.checkedStructuralFrame Policy.ready Frame.empty repeated good (assigned b)
    winningEnvironment repeated_record_is_permitted (by decide) repeated_annotated_match).val

theorem winning_frame_exact :
    winningFrame.bindings = assigned b ∧ (winningFrame.read .ready (.var "t")).erase = b ∧
      Frame.TypeRenewRel .ready repeated good Frame.empty winningFrame := by
  refine ⟨rfl,?_,(HEPullApplicability.checkedStructuralFrame Policy.ready Frame.empty repeated good (assigned b)
    winningEnvironment repeated_record_is_permitted (by decide) repeated_annotated_match).property.1⟩
  simp [winningFrame, HEPullApplicability.checkedStructuralFrame, Frame.read, winningEnvironment,
    Entry.Value.substitute, Entry.Value.resolve, Entry.Value.erase, b]

/-- These actual covered words are realized simultaneously by sufficiently
large source-checking and renewal budgets. The negative word is licensed
independently of the executable structural matcher's emptiness. -/
theorem reached_nonlinear_comparisons :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      family ⟨8,d,n⟩ .ready Frame.empty repeated bad = some [] ∧
      family ⟨8,d,n⟩ .ready Frame.empty repeated good = some [winningFrame] := by
  have emptyWord : matchTypes repeated bad Frame.empty.bindings 8 = [] := by decide +kernel
  have goodWord : matchTypes repeated good Frame.empty.bindings 8 = [assigned b] := by decide +kernel
  let negative : HEPullStructuralComparison.Verdict .ready Frame.empty repeated bad
      (matchTypes repeated bad Frame.empty.bindings 8) :=
    ⟨[], emptyWord.symm ▸ List.Forall₂.nil,
      fun _ out allowed => nonlinear_mismatch_excludes_every_raw_record _ out allowed.source⟩
  let positive : HEPullStructuralComparison.Verdict .ready Frame.empty repeated good
      (matchTypes repeated good Frame.empty.bindings 8) :=
    ⟨[winningFrame], goodWord.symm ▸ List.Forall₂.cons ⟨winning_frame_exact.1, winning_frame_exact.2.2⟩ .nil,
      fun impossible => by cases impossible⟩
  obtain ⟨missingDepth,missingWork,missing⟩ :=
    HEPullStructuralComparison.check_eventually (by decide +kernel) negative
  obtain ⟨chosenDepth,chosenWork,chosen⟩ :=
    HEPullStructuralComparison.check_eventually (by decide +kernel) positive
  refine ⟨max missingDepth chosenDepth, max missingWork chosenWork, fun d n depthOK workOK => ?_⟩
  obtain ⟨badRead,badChecked,badFrames⟩ := missing d n
    ((Nat.le_max_left ..).trans depthOK) ((Nat.le_max_left ..).trans workOK)
  obtain ⟨goodRead,goodChecked,goodFrames⟩ := chosen d n
    ((Nat.le_max_right ..).trans depthOK) ((Nat.le_max_right ..).trans workOK)
  have earlier : HEPullClassComparison.family .ready Frame.empty repeated bad = none := by cbv
  have accepted : HEPullClassComparison.family .ready Frame.empty repeated good = none := by cbv
  simp only [family, earlier, accepted, Option.orElse, HEPullStructuralComparison.structuralFamily,
    badChecked, goodChecked, Option.map_some, badFrames, goodFrames, negative, positive]
  exact ⟨trivial,trivial⟩

theorem raw_conflict_still_has_no_comparison_verdict (budget : Limits) :
    family budget Policy.ready HEImportedOpenCallControls.indirectFrame HEImportedOpenCallControls.param b =
      none :=
  HEPullStructuralComparison.unfinished_without_a_source_verdict
    HEImportedOpenCallControls.raw_comparison_cannot_treat_the_conflict_as_an_answer_or_rejection.2 budget

def openLeft : Atom := pair (.var "t") a
def openRight : Atom := pair b (.var "u")
def orderedRecord : Bindings := ⟨[("t", b), ("u", a)], []⟩
def swappedRecord : Bindings := ⟨[("u", a), ("t", b)], []⟩

private theorem open_pair_matches : MatchRel matcher openLeft openRight orderedRecord := by
  have right : MatchRel matcher a (.var "u") (Bindings.empty.assign "u" a) :=
    .nonVarVar rfl (semanticLoopFree_single_assignment (by intro occurs; cases occurs))
  have combine : MergeRel matcher (assigned b) (Bindings.empty.assign "u" a) orderedRecord :=
    .mk (order := [.value "u" a]) (by decide) (.value (.fresh (by decide)) .nil)
  exact .expression (.cons (.symSym "Pair" semanticLoopFree_empty) (empty_merge _)
    (.cons (scalar_match "B") (add_to_empty "B") (.cons right combine .nil)))
    ((hasLoop_eq_false_iff_semanticLoopFree (bindings := orderedRecord)).mp (by decide))

theorem open_pair_raw_in_order : TypeMatchRel openLeft openRight Frame.empty.bindings orderedRecord :=
  .structural (by decide) (by decide) (by decide) (by decide) open_pair_matches
    (.mk (order := [.value "t" b, .value "u" a]) (by decide)
      (.value (.fresh (by decide)) (.value (.fresh (by decide)) .nil)))

private theorem open_pair_raw_swapped : TypeMatchRel openLeft openRight Frame.empty.bindings swappedRecord :=
  .structural (by decide) (by decide) (by decide) (by decide) open_pair_matches
    (.mk (order := [.value "u" a, .value "t" b]) (by decide)
      (.value (.fresh (by decide)) (.value (.fresh (by decide)) .nil)))

/-- A real open comparison gives two permitted presentations of the same
constraint theory, even though the ordered matcher returns just one. -/
theorem record_agreement_does_not_choose_the_matcher_order :
    TypeMatchRel openLeft openRight Frame.empty.bindings orderedRecord ∧
    TypeMatchRel openLeft openRight Frame.empty.bindings swappedRecord ∧
    BindingSourceAgreement orderedRecord swappedRecord ∧ orderedRecord ≠ swappedRecord := by
  exact ⟨open_pair_raw_in_order, open_pair_raw_swapped,
    Spec.Type.MatchModels.same_source open_pair_raw_in_order open_pair_raw_swapped, by decide⟩

def openEnvironment : Entry.Value.Environment :=
  Entry.Value.bind .preserve winningEnvironment "u" (.symbol "A")

theorem open_annotated_match :
    Entry.Value.UnifyRel Policy.ready.rebuilding Frame.empty.environment (.ofAtom openLeft) (.ofAtom openRight)
      openEnvironment := by
  apply CheckedAnnotatedUnification.solve_sound (fuel := 8)
  cbv

def openFrame : Frame :=
  (HEPullApplicability.checkedStructuralFrame .ready Frame.empty openLeft openRight orderedRecord
    openEnvironment open_pair_raw_in_order (by decide) open_annotated_match).val

theorem open_pair_fallback_selects_the_literal_record :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      family ⟨8,d,n⟩ .ready Frame.empty openLeft openRight = some [openFrame] ∧
      openFrame.bindings = orderedRecord ∧ openFrame.bindings ≠ swappedRecord := by
  have fixed : matchTypes openLeft openRight Frame.empty.bindings 8 = [orderedRecord] := by decide +kernel
  have reached : Frame.TypeRenewRel .ready openLeft openRight Frame.empty openFrame :=
    (HEPullApplicability.checkedStructuralFrame .ready Frame.empty openLeft openRight orderedRecord
      openEnvironment open_pair_raw_in_order (by decide) open_annotated_match).property.1
  let source : HEPullStructuralComparison.Verdict .ready Frame.empty openLeft openRight
      (matchTypes openLeft openRight Frame.empty.bindings 8) :=
    ⟨[openFrame], fixed.symm ▸ List.Forall₂.cons ⟨rfl, reached⟩ .nil,
      fun impossible => by cases impossible⟩
  obtain ⟨depth, work, checks⟩ := HEPullStructuralComparison.check_eventually (by decide +kernel) source
  refine ⟨depth,work,fun d n enough budget => ⟨?_,rfl,?_⟩⟩
  · obtain ⟨checked, fromWord, same⟩ := checks d n enough budget
    have declined : HEPullClassComparison.family .ready Frame.empty openLeft openRight = none := by cbv
    simp only [family, declined, Option.orElse, HEPullStructuralComparison.structuralFamily,
      fromWord, Option.map_some, same, source]
  · exact record_agreement_does_not_choose_the_matcher_order.2.2.2

def arrow (parameter range : Atom) : Atom := .expression [.symbol "->", parameter, range]
def preferred := arrow repeated (.var "t")
def later := arrow Atom.atomType b

def snapshot (includeGood : Bool := true) (includeLater : Bool := true) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList ([decl f preferred, decl x bad] ++
      (if includeLater then [decl f later, decl f (.symbol "TupleHead")] else [])), [7]⟩,
    fun _ => Space.ofList (if includeGood then [decl x good] else [])⟩, 1⟩

def site : CallSite :=
  ⟨[], ["t"], .ofAtom f, [.ofAtom x], b, Frame.empty⟩

def planned (budget : Limits) (visible : HEImportedSymbolTypes.Snapshot) : PlanResult :=
  let ports := HEImportedPullApplicability.ports source site (comparison budget Policy.ready)
  (run visible.read (HEPullApplicability.plan Policy.ready site ports 48 thread)).answer.1

theorem unfinished_matching_does_not_try_later_or_tuple :
    planned uncovered (snapshot true true) = .unavailable := by
  cbv

#print axioms nonlinear_mismatch_excludes_every_raw_record
#print axioms winning_frame_exact
#print axioms reached_nonlinear_comparisons
#print axioms raw_conflict_still_has_no_comparison_verdict
#print axioms record_agreement_does_not_choose_the_matcher_order
#print axioms open_pair_fallback_selects_the_literal_record
#print axioms unfinished_matching_does_not_try_later_or_tuple

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullOpenCompoundControls

end
