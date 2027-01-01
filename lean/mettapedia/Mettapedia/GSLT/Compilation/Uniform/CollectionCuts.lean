module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SortedFramedAt
public import Mathlib.Data.List.Count

/-!
# Positions of a collection cut

A cut gives each source occurrence a disposition. Its selected positions
list the consumed and retained occurrences in source order. The position is
always measured in the source collection, before any member is removed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CollectionCuts

open Mettapedia.GSLT.Control (FrameSet packPart)
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
  (Index CollectionVia CutCarrier SortedFramedAt carrierUnit ownSortCarriers unitFormedAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut Segment partOf restOf)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source CollType Pattern)

/-- Source ordinals with a flag for retention. -/
def positions : List Take → (first : Nat := 0) → List (Nat × Bool)
  | [], _ => []
  | .stay :: rest, first => positions rest (first + 1)
  | .consume :: rest, first => (first, false) :: positions rest (first + 1)
  | .retain :: rest, first => (first, true) :: positions rest (first + 1)

/-- Recover the full dispositions from a list of selected source ordinals. -/
def takes? : Nat → List (Nat × Bool) → (first : Nat := 0) → Option (List Take)
  | 0, [], _ => some []
  | 0, _ :: _, _ => none
  | members + 1, [], first => (takes? members [] (first + 1)).map (.stay :: ·)
  | members + 1, selected@((index, retained) :: rest), first =>
      if index = first then
        (takes? members rest (first + 1)).map ((if retained then .retain else .consume) :: ·)
      else if first < index then
        (takes? members selected (first + 1)).map (.stay :: ·)
      else none

private theorem position_ge {first : Nat} {codes : List Take} {index : Nat} {retained : Bool}
    (member : (index, retained) ∈ positions codes first) : first ≤ index := by
  induction codes generalizing first with
  | nil => cases member
  | cons code codes ih =>
      cases code
      · exact Nat.le_trans (Nat.le_succ _) (ih member)
      all_goals
        rcases List.mem_cons.mp member with same | below
        · exact Nat.le_of_eq (congrArg Prod.fst same).symm
        · exact Nat.le_trans (Nat.le_succ _) (ih below)

private theorem takes?_positions (first : Nat) (codes : List Take) :
    takes? codes.length (positions codes first) first = some codes := by
  induction codes generalizing first with
  | nil => rfl
  | cons code codes ih =>
      cases code with
      | stay =>
          have decoded := ih (first + 1)
          cases selected : positions codes (first + 1) with
          | nil =>
              rw [selected] at decoded
              simp [positions, selected, takes?, decoded]
          | cons position rest =>
              obtain ⟨index, retained⟩ := position
              have member : (index, retained) ∈ positions codes (first + 1) := by simp [selected]
              have before : first < index := position_ge member
              rw [selected] at decoded
              simp [positions, selected, takes?, Nat.ne_of_gt before, before, decoded]
      | consume | retain => simp [positions, takes?, ih]

private theorem takes?_sound {first members : Nat} {selected : List (Nat × Bool)} {codes : List Take}
    (read : takes? members selected first = some codes) :
    codes.length = members ∧ positions codes first = selected := by
  induction members generalizing first selected codes with
  | zero =>
      cases selected with
      | nil =>
          simp [takes?] at read
          subst codes
          exact ⟨rfl, rfl⟩
      | cons _ _ => simp [takes?] at read
  | succ members ih =>
      cases selected with
      | nil =>
          obtain ⟨rest, accepted, rfl⟩ := Option.map_eq_some_iff.mp read
          obtain ⟨length, positionsRead⟩ := ih accepted
          simp [positions, length, positionsRead]
      | cons position selected =>
          obtain ⟨index, retained⟩ := position
          by_cases atFirst : index = first
          · subst index
            simp only [takes?, ↓reduceIte] at read
            obtain ⟨rest, accepted, rfl⟩ := Option.map_eq_some_iff.mp read
            obtain ⟨length, positionsRead⟩ := ih accepted
            cases retained <;> simp [positions, length, positionsRead]
          · by_cases before : first < index
            · simp only [takes?, atFirst, before, ↓reduceIte] at read
              obtain ⟨rest, accepted, rfl⟩ := Option.map_eq_some_iff.mp read
              obtain ⟨length, positionsRead⟩ := ih accepted
              simp [positions, length, positionsRead]
            · simp [takes?, atFirst, before] at read

/-- The sparse witness reads exactly the dispositions of the given source
length whose selected positions it lists. -/
theorem takes?_eq_some_iff {members first : Nat} {selected : List (Nat × Bool)} {codes : List Take} :
    takes? members selected first = some codes ↔ codes.length = members ∧ positions codes first = selected := by
  constructor
  · exact takes?_sound
  · rintro ⟨length, rfl⟩
    rw [← length]
    exact takes?_positions first codes

private theorem cut_lengths {α : Type} {codes : List Take} {members : List α}
    (aligned : codes.length = members.length) :
    (partOf codes members).length = codes.count .consume + codes.count .retain ∧
      (restOf codes members).length + codes.count .consume = members.length := by
  induction codes generalizing members with
  | nil =>
      cases members with
      | nil => simp [partOf, restOf]
      | cons _ _ => simp at aligned
  | cons code codes ih =>
      cases members with
      | nil => simp at aligned
      | cons member members =>
          obtain ⟨partLength, restLength⟩ := ih (Nat.succ.inj aligned)
          cases code <;> simp [partOf, restOf, partLength] <;> omega

/-- A group leaves members in its carrier. A one-member part that consumes
that member uses the occurrence address. -/
theorem cut_iff_part_and_rest {α : Type} {set : Bool} {codes : List Take} (members : List α) :
    Cut set codes members.length ↔
      codes.length = members.length ∧ (∀ k ∈ codes, k = .retain → set = true) ∧
      0 < (restOf codes members).length ∧
      ¬ ((partOf codes members).length = 1 ∧ (restOf codes members).length + 1 = members.length) := by
  constructor
  · intro cut
    have aligned := cut.length
    obtain ⟨partLength, restLength⟩ := cut_lengths aligned
    have stays := List.count_lt_length_iff.mpr cut.stays
    refine ⟨aligned, cut.retain, by omega, ?_⟩
    rintro ⟨one, consumesOne⟩
    exact cut.notOccurrence ⟨by omega, by omega⟩
  · rintro ⟨length, retain, stays, genuine⟩
    obtain ⟨partLength, restLength⟩ := cut_lengths length
    refine ⟨length, retain, List.count_lt_length_iff.mp (by omega), ?_⟩
    rintro ⟨one, keepsNone⟩
    exact genuine ⟨by omega, by omega⟩

/-- A vector segment selects a contiguous part and leaves a prefix and suffix
in their original order. Its size excludes the occurrence and the whole. -/
theorem segment_iff_part_and_rest {α : Type} {start len : Nat} (members : List α) :
    Segment start len members.length ↔ start + len ≤ members.length ∧
      ((members.drop start).take len).length ≠ 1 ∧
      0 < (members.take start ++ members.drop (start + len)).length := by
  have partLength (inside : start + len ≤ members.length) :
      ((members.drop start).take len).length = len := by
    have enough : len ≤ members.length - start := by omega
    rw [List.length_take, List.length_drop, Nat.min_eq_left enough]
  have restLength (inside : start + len ≤ members.length) :
      (members.take start ++ members.drop (start + len)).length + len = members.length := by
    have startsInside : start ≤ members.length := by omega
    rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left startsInside]
    omega
  constructor
  · intro segment
    have remains := restLength segment.inside
    have notWhole := segment.notWhole
    exact ⟨segment.inside, by simpa [partLength segment.inside] using segment.notOccurrence, by omega⟩
  · rintro ⟨inside, apart, stays⟩
    have remains := restLength inside
    exact ⟨inside, by simpa [partLength inside] using apart, by omega⟩

/-- Read the unit of the declared carrier at which the cut is to fire. -/
def unitAt? (language : LanguageDef.Source) (site : Index) (kind : CollType)
    (frame : TypingFrame) : Option (Option String) :=
  match site.2 with
  | .base category =>
      (carrierUnit language frame).filter fun unit =>
        CollectionCarrier.elementType? language.terms kind site.2 frame == some site.2 &&
          language.rewrites.any (FrameSet.elementRule · kind) &&
          unitFormedAt language site unit && ownSortCarriers language category kind
  | _ => none

theorem unitAt?_eq_some_iff {language : LanguageDef.Source} {site : Index} {kind : CollType}
    {frame : TypingFrame} {unit : Option String} :
    unitAt? language site kind frame = some unit ↔
      CollectionCarrier.Declares language.terms kind site.2 frame site.2 ∧
        CutCarrier language site kind frame unit := by
  cases sort : site.2 <;>
    simp [unitAt?, sort, CutCarrier, ← CollectionCarrier.elementType?_eq_some_iff,
      Option.filter_eq_some_iff, Bool.and_eq_true, beq_iff_eq, and_assoc, and_left_comm, and_comm]

private theorem cut_unit_eq {language : LanguageDef.Source} {site : Index} {kind : CollType}
    {frame : TypingFrame} {unit actual : Option String}
    (read : unitAt? language site kind frame = some unit)
    (cut : CutCarrier language site kind frame actual) : actual = unit :=
  Option.some.inj (cut.2.1.symm.trans (unitAt?_eq_some_iff.mp read).2.2.1)

/-- A group at the decoded positions fires on their part and refills the same
carrier beside the members that stay. -/
theorem group_positions_iff {language : LanguageDef.Source} {root : Index → Pattern → Pattern → Prop}
    {site : Index} {kind : CollType} {members : List Pattern} {rest unit : Option String}
    {frame : TypingFrame} {codes : List Take} {selected : List (Nat × Bool)} {result : Pattern}
    (formed : CollectionVia language site kind members rest frame site.2)
    (unitRead : unitAt? language site kind frame = some unit) (notVector : kind ≠ .vec)
    (selection : takes? members.length selected = some codes) :
    SortedFramedAt language root site (.collection kind members rest) [.group codes] [frame] result ↔
      ((∀ k ∈ codes, k = .retain → (kind == .hashSet) = true) ∧
        0 < (restOf codes members).length ∧
        ¬ ((partOf codes members).length = 1 ∧ (restOf codes members).length + 1 = members.length)) ∧
      ∃ target, root site (packPart kind unit (partOf codes members)) target ∧
        result = .collection kind (splice ⟨kind, unit⟩ target ++ restOf codes members) rest := by
  constructor
  · intro step
    cases step with
    | group _ cut _ genuine firing =>
        obtain rfl := cut_unit_eq unitRead cut
        exact ⟨((cut_iff_part_and_rest members).mp genuine).2, _, firing, rfl⟩
  · rintro ⟨shape, target, firing, rfl⟩
    exact .group formed (unitAt?_eq_some_iff.mp unitRead).2 notVector
      ((cut_iff_part_and_rest members).mpr ⟨(takes?_eq_some_iff.mp selection).1, shape⟩) firing

/-- A vector segment fires on its contiguous part and refills the carrier
between the original prefix and suffix. -/
theorem segment_step_iff {language : LanguageDef.Source} {root : Index → Pattern → Pattern → Prop}
    {site : Index} {members : List Pattern} {rest unit : Option String} {frame : TypingFrame}
    {start len : Nat} {result : Pattern}
    (formed : CollectionVia language site .vec members rest frame site.2)
    (unitRead : unitAt? language site .vec frame = some unit) :
    SortedFramedAt language root site (.collection .vec members rest) [.segment start len] [frame] result ↔
      (start + len ≤ members.length ∧ ((members.drop start).take len).length ≠ 1 ∧
        0 < (members.take start ++ members.drop (start + len)).length) ∧
      ∃ target, root site (packPart .vec unit ((members.drop start).take len)) target ∧
        result = .collection .vec (members.take start ++ splice ⟨.vec, unit⟩ target ++
          members.drop (start + len)) rest := by
  constructor
  · intro step
    cases step with
    | segment _ cut genuine firing =>
        obtain rfl := cut_unit_eq unitRead cut
        exact ⟨(segment_iff_part_and_rest members).mp genuine, _, firing, rfl⟩
  · rintro ⟨shape, target, firing, rfl⟩
    exact .segment formed (unitAt?_eq_some_iff.mp unitRead).2
      ((segment_iff_part_and_rest members).mpr shape) firing

#print axioms takes?_eq_some_iff
#print axioms cut_iff_part_and_rest
#print axioms segment_iff_part_and_rest
#print axioms unitAt?_eq_some_iff
#print axioms group_positions_iff
#print axioms segment_step_iff

end Mettapedia.GSLT.Compilation.Uniform.CollectionCuts
