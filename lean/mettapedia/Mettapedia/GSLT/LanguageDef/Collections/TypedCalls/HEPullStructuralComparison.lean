module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison
public import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceReplies

@[expose] public section

/-!
# Ordered structural comparisons for HE type reads

The executable matcher determines the word of occurrences. Independent
checks justify each record and compute its contextual renewal in place.
A projected raw table can justify absence, but never supplies a positive
record or changes the order of the measured word. A bounded or unmodelled
comparison is allowed to suspend; it does not report a type error.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullStructuralComparison

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Completed
open HEImportedPullApplicability (Comparison)

structure Limits where
  orderedDepth : Nat
  sourceDepth : Nat
  renewal : Nat

abbrev OrderedRenewal (p : Policy) (before : Frame) (left right : Atom)
    (records : List Bindings) (frames : List Frame) : Prop :=
  List.Forall₂
    (fun record frame => frame.bindings = record ∧ Frame.TypeRenewRel p left right before frame)
    records frames

theorem OrderedRenewal.bindings {p : Policy} {before : Frame} {left right : Atom}
    {records : List Bindings} {frames : List Frame}
    (typed : OrderedRenewal p before left right records frames) :
    frames.map Frame.bindings = records := by
  induction typed with
  | nil => rfl
  | cons first _ ih => exact congrArg₂ List.cons first.1 ih

theorem OrderedRenewal.typed {p : Policy} {before : Frame} {left right : Atom}
    {records : List Bindings} {frames : List Frame}
    (family : OrderedRenewal p before left right records frames)
    {frame : Frame} (present : frame ∈ frames) : Frame.TypeRenewRel p left right before frame := by
  induction family with
  | nil => cases present
  | cons first _ ih =>
      rcases List.mem_cons.mp present with rfl | later
      · exact first.2
      · exact ih later

/-- The empty word has a separate exclusion witness. In particular a list
of checked successes cannot be filtered down to a claimed mismatch. -/
structure Verdict (p : Policy) (before : Frame) (left right : Atom) (records : List Bindings) where
  frames : List Frame
  ordered : OrderedRenewal p before left right records frames
  negative : frames = [] → ∀ record, ¬ p.matching.Rel left right before.bindings record

def renewWord (p : Policy) (before : Frame) (left right : Atom) (sourceDepth renewal : Nat) :
    (records : List Bindings) → Option {frames : List Frame // OrderedRenewal p before left right records frames}
  | [] => some ⟨[], .nil⟩
  | first :: later => do
      let firstFrame ← CheckedTypeChoices.select p before left right sourceDepth renewal first
      let laterFrames ← renewWord p before left right sourceDepth renewal later
      return ⟨firstFrame.val :: laterFrames.val, .cons firstFrame.property laterFrames.property⟩

def checkWord (p : Policy) (before : Frame) (left right : Atom) (sourceDepth renewal : Nat) :
    (records : List Bindings) → Option (Verdict p before left right records)
  | [] => do
      let checked ← CheckedTypeChoices.compare p.matching before left right sourceDepth renewal
      if empty : checked.permitted.values = [] then
        some ⟨[], .nil, fun _ record permitted => by
          have member := (checked.permitted.exact record).mpr permitted
          rw [empty] at member
          cases member⟩
      else none
  | first :: later => do
      let kept ← renewWord p before left right sourceDepth renewal (first :: later)
      return ⟨kept.val, kept.property, fun empty => by
        have impossible := kept.property.bindings
        rw [empty] at impossible
        cases impossible⟩

def check (limits : Limits) (p : Policy) (before : Frame) (left right : Atom) :
    Option (Verdict p before left right (matchTypes left right before.bindings limits.orderedDepth)) :=
  if matchTypesCovered left right before.bindings limits.orderedDepth then
    checkWord p before left right limits.sourceDepth limits.renewal
      (matchTypes left right before.bindings limits.orderedDepth)
  else none

theorem renewWord_eventually {p : Policy} {before : Frame} {left right : Atom}
    {records : List Bindings} {frames : List Frame} (source : OrderedRenewal p before left right records frames) :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      ∃ renewed, renewWord p before left right d n records = some renewed ∧ renewed.val = frames := by
  induction source with
  | nil => exact ⟨0,0,fun _ _ _ _ => ⟨_,rfl,rfl⟩⟩
  | @cons record frame tail results first _ ih =>
      obtain ⟨depth, work, select⟩ := CheckedTypeChoices.select_eventually p before frame left right first.2
      obtain ⟨laterDepth,laterWork,later⟩ := ih
      refine ⟨max depth laterDepth, max work laterWork, fun d n depthOK workOK => ?_⟩
      obtain ⟨checked, chosen, frameExact⟩ := select d n
        ((Nat.le_max_left ..).trans depthOK) ((Nat.le_max_left ..).trans workOK)
      obtain ⟨rest, remains, restExact⟩ := later d n
        ((Nat.le_max_right ..).trans depthOK) ((Nat.le_max_right ..).trans workOK)
      have choosesRecord : CheckedTypeChoices.select p before left right d n record =
          some ⟨checked.val, first.1 ▸ checked.property⟩ := by
        cases first.1
        exact chosen
      simp only [renewWord, choosesRecord, remains, bind, Option.bind_some]
      exact ⟨_, rfl, congrArg₂ List.cons frameExact restExact⟩

theorem checkWord_eventually {p : Policy} {before : Frame} {left right : Atom}
    {records : List Bindings} (source : Verdict p before left right records) :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      ∃ checked, checkWord p before left right d n records = some checked ∧ checked.frames = source.frames := by
  cases records with
  | nil =>
      have empty : source.frames = [] := by simpa using source.ordered.bindings
      obtain ⟨depth,work,done⟩ := CheckedTypeChoices.compare_eventually_empty p.matching before left right
        (source.negative empty)
      refine ⟨depth,work,fun d n low enough => ?_⟩
      obtain ⟨comparison,result,excluded⟩ := done d n low enough
      simp only [checkWord, result, bind, Option.bind_some, dite_eq_left excluded]
      exact ⟨_,rfl,empty.symm⟩
  | cons first rest =>
      obtain ⟨depth,work,done⟩ := renewWord_eventually source.ordered
      refine ⟨depth,work,fun d n low enough => ?_⟩
      obtain ⟨renewed,result,frames⟩ := done d n low enough
      simp only [checkWord, result, bind, Option.bind_some]
      exact ⟨_,rfl,frames⟩

/-- A covered word with source renewals, or with a genuine proof of
absence when empty, is an eventual answer of the executable checker. -/
theorem check_eventually {p : Policy} {before : Frame} {left right : Atom} {orderedDepth : Nat}
    (covered : matchTypesCovered left right before.bindings orderedDepth = true)
    (source : Verdict p before left right (matchTypes left right before.bindings orderedDepth)) :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      ∃ checked, check ⟨orderedDepth,d,n⟩ p before left right = some checked ∧
        checked.frames = source.frames := by
  simpa only [check, covered, ite_true] using checkWord_eventually source

theorem check_covered {limits : Limits} {p : Policy} {before : Frame} {left right : Atom}
    {answer : Verdict p before left right (matchTypes left right before.bindings limits.orderedDepth)}
    (found : check limits p before left right = some answer) :
    matchTypesCovered left right before.bindings limits.orderedDepth = true := by
  unfold check at found
  split at found
  · assumption
  · cases found

/-- Once a comparison publishes a word, raising the ordered matcher's
depth does not change even the literal binding records of that word. -/
theorem check_ordered {limits : Limits} {p : Policy} {before : Frame} {left right : Atom}
    {answer : Verdict p before left right (matchTypes left right before.bindings limits.orderedDepth)}
    (found : check limits p before left right = some answer) (extra : Nat) :
    answer.frames.map Frame.bindings = matchTypes left right before.bindings (limits.orderedDepth + extra) :=
  answer.ordered.bindings.trans
    (matchTypesCovered_stable left right before.bindings limits.orderedDepth extra (check_covered found)).symm

def structuralFamily (limits : Limits) (p : Policy) (before : Frame) (left right : Atom) :
    Option (List Frame) :=
  (check limits p before left right).map Verdict.frames

/-- Keep the already proved closed and class comparisons. All other
shapes use the ordered matcher with independent source checks. -/
def family (limits : Limits) (p : Policy) (before : Frame) (left right : Atom) :
    Option (List Frame) :=
  (HEPullClassComparison.family p before left right).orElse fun _ =>
    structuralFamily limits p before left right

theorem family_negative {limits : Limits} {p : Policy} {before : Frame} {left right : Atom}
    (found : family limits p before left right = some []) :
    ∀ record, ¬ p.matching.Rel left right before.bindings record := by
  cases fast : HEPullClassComparison.family p before left right with
  | none =>
      simp only [family, fast, Option.orElse, structuralFamily] at found
      cases checked : check limits p before left right with
      | none => simp [checked] at found
      | some answer =>
          simp only [checked, Option.map_some, Option.some.injEq] at found
          exact answer.negative found
  | some frames =>
      simp only [family, fast, Option.orElse, Option.some.injEq] at found
      subst frames
      obtain ⟨answer, licensed, shape⟩ := HEPullClassComparison.checked_family p before left right [] fast
      cases licensed with
      | rejected absent => exact absent
      | accepted _ => simp [checkedFrames] at shape

theorem family_positive {limits : Limits} {p : Policy} {before frame : Frame} {left right : Atom}
    {frames : List Frame} (found : family limits p before left right = some frames)
    (present : frame ∈ frames) : Frame.TypeRenewRel p left right before frame := by
  cases fast : HEPullClassComparison.family p before left right with
  | none =>
      simp only [family, fast, Option.orElse, structuralFamily] at found
      cases checked : check limits p before left right with
      | none => simp [checked] at found
      | some answer =>
          simp only [checked, Option.map_some, Option.some.injEq] at found
          exact answer.ordered.typed (found.symm ▸ present)
  | some first =>
      simp only [family, fast, Option.orElse, Option.some.injEq] at found
      subst frames
      obtain ⟨answer, licensed, shape⟩ := HEPullClassComparison.checked_family p before left right first fast
      cases licensed with
      | rejected _ => simp [shape, checkedFrames] at present
      | accepted renewed =>
          have same := List.mem_singleton.mp (by simpa [shape, checkedFrames] using present)
          subst frame
          exact renewed

theorem fallback_ordered {limits : Limits} {p : Policy} {before : Frame} {left right : Atom}
    {frames : List Frame} (unserved : HEPullClassComparison.family p before left right = none)
    (returned : family limits p before left right = some frames) (extra : Nat) :
    frames.map Frame.bindings = matchTypes left right before.bindings (limits.orderedDepth + extra) := by
  simp only [family, unserved, Option.orElse, structuralFamily] at returned
  cases checked : check limits p before left right with
  | none => simp [checked] at returned
  | some answer =>
      simp only [checked, Option.map_some, Option.some.injEq] at returned
      rw [← returned]
      exact check_ordered checked extra

/-- For this executable matcher, a returned nonempty word has one frame.
The pull interface itself is not restricted to singleton comparisons. -/
theorem family_checked {limits : Limits} {p : Policy} {before : Frame} {left right : Atom}
    {frames : List Frame} (found : family limits p before left right = some frames) :
    ∃ answer, TypeCheckRel p left before right answer ∧ frames = checkedFrames [answer] := by
  cases fast : HEPullClassComparison.family p before left right with
  | some accepted =>
      simp only [family, fast, Option.orElse, Option.some.injEq] at found
      subst frames
      exact HEPullClassComparison.checked_family p before left right accepted fast
  | none =>
      have aligned := fallback_ordered fast found 0
      have count := FirstSuccessSourceReplies.matchTypes_length_le_one left right before.bindings
        (limits.orderedDepth + 0)
      rw [← aligned, List.length_map] at count
      cases frames with
      | nil => exact ⟨.inl right,.rejected (family_negative found),rfl⟩
      | cons first later =>
          cases later with
          | nil => exact ⟨.inr first,.accepted (family_positive found List.mem_cons_self),rfl⟩
          | cons _ _ => simp at count

theorem unfinished_without_a_source_verdict {p : Policy} {before : Frame} {left right : Atom}
    (noVerdict : ¬ ∃ answer, TypeCheckRel p left before right answer) (limits : Limits) :
    family limits p before left right = none := by
  cases result : family limits p before left right with
  | none => rfl
  | some frames =>
      obtain ⟨answer,judged,_⟩ := family_checked result
      exact (noVerdict ⟨answer,judged⟩).elim

def comparison (limits : Limits) (p : Policy) : Comparison (List Frame) :=
  Comparison.ofFamily fun thread before left right => .pure (family limits p before left right, thread)

def readings (limits : Limits) (p : Policy) (operator operand : HEOrderedApplicability.Lookup) :
    HEOrderedApplicability.Readings p where
  operator := operator
  infer := operand
  compare := fun left right before frames => family limits p before left right = some frames
  negative := fun {_ _ _} returned => family_negative returned
  positive := fun {_ _ _ _} returned _ member => family_positive returned member

#print axioms check_ordered
#print axioms check_eventually
#print axioms family_negative
#print axioms family_positive
#print axioms fallback_ordered
#print axioms family_checked
#print axioms unfinished_without_a_source_verdict

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullStructuralComparison

end
