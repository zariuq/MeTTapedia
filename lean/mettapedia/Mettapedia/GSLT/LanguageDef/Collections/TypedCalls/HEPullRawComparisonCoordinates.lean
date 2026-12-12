module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison
public import Mettapedia.Languages.MeTTa.HE.MatchingCoordinates

@[expose] public section

/-!
# Coordinates of checked raw type comparisons

The ordered comparison depth is invariant under renaming. Validation
of its exact records is a separate search. A successful validation
transports to sufficient validation depths in the new coordinates,
without requiring a finite model of a returned record.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type (TypeMatchRel)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_perm_inverse renameTypeVars_perm_inverse)
open MatchDepth (renameWord match_types_renamed type_coverage_renamed)

theorem Evidence.rename (p : Equiv.Perm String) {before : Bindings} {left right : Atom}
    {records : List Bindings} (valid : Evidence before left right records) :
    Evidence (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right) (renameWord p records) := by
  constructor
  · intro record present
    obtain ⟨prior,known,rfl⟩ := List.mem_map.mp present
    exact (valid.occurrence prior known).rename p
  · intro empty record impossible
    apply valid.absent (List.map_eq_nil_iff.mp empty) (renameBindings p.symm record)
    simpa only [renameBindings_perm_inverse,renameTypeVars_perm_inverse] using impossible.rename p.symm

theorem covered_of_compared {before : Bindings} {left right : Atom} {orderedDepth sourceDepth : Nat}
    {word : Word before left right} (found : compare before left right orderedDepth sourceDepth = some word) :
    matchTypesCovered left right before orderedDepth = true := by
  unfold compare at found
  split at found
  · assumption
  · cases found

/-- Two validations of corresponding inputs select identical ordered raw
words in their respective coordinates, even at different validation depths. -/
theorem completed_words_renamed (p : Equiv.Perm String) {before : Bindings} {left right : Atom}
    {orderedDepth sourceDepth otherDepth : Nat} {first : Word before left right}
    {second : Word (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right)}
    (found : compare before left right orderedDepth sourceDepth = some first)
    (moved : compare (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right) orderedDepth otherDepth =
      some second) :
    second.records = renameWord p first.records := by
  rw [ordered moved 0, ordered found 0, match_types_renamed]

theorem compared_renamed_at_enough_depth (p : Equiv.Perm String) {before : Bindings} {left right : Atom}
    {orderedDepth sourceDepth : Nat} {word : Word before left right}
    (found : compare before left right orderedDepth sourceDepth = some word) :
    ∃ needed, ∀ otherDepth, needed ≤ otherDepth →
      ∃ compared : Word (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right),
        compare (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right) orderedDepth otherDepth =
          some compared ∧ compared.records = renameWord p word.records := by
  have covered := covered_of_compared found
  have orderedThere : matchTypesCovered (renameTypeVars p left) (renameTypeVars p right) (renameBindings p before)
      orderedDepth = true := (type_coverage_renamed p left right before orderedDepth).trans covered
  have transported := word.source.rename p
  rw [show word.records = matchTypes left right before orderedDepth from ordered found 0, ← match_types_renamed] at transported
  obtain ⟨needed, ready⟩ := eventually orderedThere transported
  refine ⟨needed,fun depth enough => ?_⟩
  obtain ⟨record,success,_⟩ := ready depth enough
  exact ⟨record,success,completed_words_renamed p found success⟩

/-- A truncated matching phase is unavailable in both coordinates,
regardless of how much validation the caller permits. -/
theorem renamed_truncation (p : Equiv.Perm String) {before : Bindings} {left right : Atom}
    {orderedDepth : Nat} (unfinished : matchTypesCovered left right before orderedDepth = false)
    (sourceDepth : Nat) :
    compare (renameBindings p before) (renameTypeVars p left) (renameTypeVars p right) orderedDepth sourceDepth = none := by
  simp [compare,type_coverage_renamed,unfinished]

#print axioms Evidence.rename
#print axioms completed_words_renamed
#print axioms compared_renamed_at_enough_depth
#print axioms renamed_truncation

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison

end
