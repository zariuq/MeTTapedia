import Mettapedia.Languages.MeTTa.HE.RawReducedTypes

/-!
# Controls for the raw reduced type match

Exercise the grounded undefined object, ordered matching occurrences,
and the distinction between the standalone and reached binding frames.
-/

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1600000

namespace Mettapedia.Languages.MeTTa.HE.RawReducedTypes.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Profile structural collectWords looping newlyAssigned)

private def hidden : UndefinedObject := ⟨"type-inference"⟩
private def red : Atom := .symbol "Red"
private def blue : Atom := .symbol "Blue"
private def box (child : Atom) : Atom := .expression [.symbol "Box",child]
private def slot : Atom := .var "t"

theorem below_the_root_undefined_is_a_matcher_but_atom_is_not :
    compare hidden structural 18 [] (box Atom.undefinedType) (box red) = some [[]] ∧
      compare hidden structural 18 [] (box Atom.atomType) (box red) = some [] ∧
      compare hidden structural 18 [] Atom.atomType red = some [] := by cbv

theorem a_variable_captures_the_grounded_object_before_its_hook_runs :
    (compare hidden structural 20 [] (box slot) (box Atom.undefinedType)).map
      (List.map fun frame => readRange frame slot) = some [.grounded hidden.token] ∧
    prepare hidden (.grounded hidden.token) ≠ .symbol "%Undefined%" := by
  constructor
  · cbv
  · intro different
    cases different

theorem a_displayed_undefined_name_does_not_make_another_object_a_wildcard :
    compare hidden structural 18 [] (box (.grounded (.custom "Type" "%Undefined%"))) (box red) = some [] := by cbv

theorem cutoff_and_completed_rejection_differ :
    compare hidden structural 0 [] red blue = none ∧
      compare hidden structural 8 [] red blue = some [] := by cbv

private def incoming : Frame := [newlyAssigned "t" (.symbol "Red")]
private def unreadEquality : Profile := {structural with sameAtom := fun _ _ => none}

theorem a_reached_merge_must_also_complete :
    (compare hidden structural 20 incoming red slot).map (List.map fun frame => readRange frame slot) = some [red] ∧
      compare hidden unreadEquality 20 incoming red slot = none := by cbv

private def bindingWith (name : String) : Frame := [newlyAssigned "t" (.symbol name)]
private def repeated : GroundedValue := .custom "Fixture" "three-occurrences"
private def choices : Profile :=
  { structural with
    matchGrounded := fun token _ =>
      if token = repeated then some [bindingWith "Red",bindingWith "Blue",bindingWith "Red"]
      else none }

theorem the_ordered_match_word_keeps_duplicate_occurrences :
    (compare hidden choices 20 [] (.grounded repeated) blue).map
      (List.map fun frame => readRange frame slot) = some [red,blue,red] := by cbv

private def pair (first second : Atom) : Atom := .expression [.symbol "Pair",first,second]
private def application (head name : String) : Atom := .expression [.symbol head,.var name]
private def firstActual : Atom := pair (application "F" "u") (.var "u")
private def secondActual : Atom := pair (application "G" "v") (.var "v")
private def firstFormal : Atom := pair (.var "x") (.var "y")
private def secondFormal : Atom := pair (.var "y") (.var "x")

private def twoMatches : Option (List Frame) :=
  (compare hidden structural 30 [] firstActual firstFormal).bind fun earlier =>
    collectWords earlier (fun caller => compare hidden structural 30 caller secondActual secondFormal)

theorem a_cycle_created_only_by_the_second_merge_is_not_filtered :
    (compare hidden structural 30 [] firstActual firstFormal).map (List.map looping) = some [false] ∧
      (compare hidden structural 30 [] secondActual secondFormal).map (List.map looping) = some [false] ∧
      twoMatches.map (List.map looping) = some [true] ∧
      twoMatches.map (List.map fun frame => readRange frame (.var "x")) = some [.var "x"] := by cbv

#print axioms below_the_root_undefined_is_a_matcher_but_atom_is_not
#print axioms a_variable_captures_the_grounded_object_before_its_hook_runs
#print axioms a_displayed_undefined_name_does_not_make_another_object_a_wildcard
#print axioms cutoff_and_completed_rejection_differ
#print axioms a_reached_merge_must_also_complete
#print axioms the_ordered_match_word_keeps_duplicate_occurrences
#print axioms a_cycle_created_only_by_the_second_merge_is_not_filtered

end Mettapedia.Languages.MeTTa.HE.RawReducedTypes.Controls
