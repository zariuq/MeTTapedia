module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeConservation
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeProgress

/-! Executable source-clause controls for the binding-producing type query. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeControls

open Mettapedia.Logic.LP
open IntrinsicTypeFacts (signature TypeTerm named undefinedType)
open MainlineOpenTypeGuard (Annotation Offers)
open MainlineRecursiveTypeQuery (Issue Frame answers)
open IndependentTypeOutput (row)

def arrow (domain : List TypeTerm) (result : TypeTerm) : TypeTerm := row ([named "->"] ++ domain ++ [result])
def number : TypeTerm := named "Number"
def string : TypeTerm := named "String"
def tag : TypeTerm := named "Tag"
def seven : TypeTerm := .const (.number "7")
def nine : TypeTerm := .const (.number "9")
def bee : TypeTerm := .const (.string "bee")
def pick (value : TypeTerm) := row [named "pick", value]
def leaf (kind : TypeTerm) := row [named "leaf", kind]
def x : TypeTerm := .var 0
def out : TypeTerm := .var 1
def schemeVariable : TypeTerm := .var 4

def declarations : List Annotation :=
  [⟨0, named "g", arrow [leaf schemeVariable, schemeVariable] schemeVariable⟩,
   ⟨1, pick seven, leaf number⟩,
   ⟨2, pick bee, leaf string⟩,
   ⟨3, row [named "g", pick seven, nine], named "Bonus"⟩,
   ⟨4, named "f", arrow [number] tag⟩,
   ⟨5, named "withhole", arrow [named "_"] tag⟩,
   ⟨6, named "withundef", arrow [undefinedType] tag⟩]

def values (source : List Annotation) (subject wanted : TypeTerm) : List TypeTerm :=
  (answers 128 8 source [] subject wanted).answers.map (·.applyTerm wanted)

def combined := answers 1024 12 declarations [] (row [named "g", pick x, nine]) out

theorem recursive_argument_refines_subject_and_result :
    combined.answers.map (fun bindings => (bindings.applyTerm x, bindings.applyTerm out)) =
      [(seven, number), (seven, named "Bonus")] := by cbv

theorem shared_output_is_not_bound_before_an_independent_query :
    values declarations (row [named "f", x]) x = [tag] := by cbv

/-- The same expression has a function type at a different result. A
bound list request cannot justify the structural branch by forgetting it. -/
theorem request_mismatch_does_not_enable_list_typing :
    values declarations (row [named "f", seven]) (row [arrow [number] tag, number]) = [] := by cbv

theorem hole_and_literal_undefined_are_different_at_recursive_query :
    values [⟨5, named "withhole", arrow [named "_"] tag⟩] (row [named "withhole", seven]) tag = [] ∧
      values [⟨6, named "withundef", arrow [undefinedType] tag⟩] (row [named "withundef", seven]) tag = [tag] := by cbv

def listOffer := answers 128 8 [] [] (row [seven, bee]) (row [number, string])

theorem structural_list_checks_both_fields :
    listOffer.answers.length = 1 ∧ listOffer.terminalFault.isNone = true := by cbv

theorem explicit_undefined_asks_for_global_absence :
    values [] (named "untyped-symbol") undefinedType = [undefinedType] ∧
      values [] seven undefinedType = [] := by cbv

/-- Although the annotations are finite, this subject match equates a
variable with a list containing itself. The graph unifier succeeds; the
finite view stops instead of publishing absence on that route. -/
def repeatedFact : List Annotation := [⟨0, row [named "pair", .var 2, row [.var 2]], tag⟩]
def rationalOffer := answers 1024 12 repeatedFact [] (row [named "pair", x, x]) tag

def graphReadback (trace : Offers Issue) : Bool :=
  match trace.terminalFault with
  | some (.unification .graphReadbackNeeded) => true
  | _ => false

theorem rational_solution_is_not_a_completed_refusal :
    rationalOffer.answers.length = 0 ∧ graphReadback rationalOffer = true := by cbv

def pendingOffer := answers 1024 1 declarations [] (row [named "f", seven]) out

theorem depth_limit_does_not_produce_undefined :
    pendingOffer.answers.length = 0 ∧ pendingOffer.terminalFault.isSome = true := by cbv

def unconstrainedAnnotation : List Annotation := [⟨0, named "wafer", .var 0⟩]

theorem live_coordinates_are_needed_even_when_absent_from_the_request :
    (answers 128 4 unconstrainedAnnotation [.var 2] (named "wafer") x).answers.map
        (fun bindings => bindings.applyTerm (.var 2)) = [.var 2] ∧
      (answers 128 4 unconstrainedAnnotation [] (named "wafer") x).answers.map
        (fun bindings => bindings.applyTerm (.var 2)) = [.var 1] := by cbv

def refinementInventory : List Annotation :=
  [⟨0, named "frontier", arrow [undefinedType] tag⟩,
   ⟨1, named "frontier", arrow [number] (named "Later")⟩]

def frontierSubject : TypeTerm := row [named "frontier", seven]
def frontierFrame : Frame := Frame.start [] frontierSubject out

theorem depth_increase_extends_a_real_answer_prefix :
    (answers 128 1 refinementInventory [] frontierSubject out).answers.map (·.applyTerm out) = [tag] ∧
    (answers 128 1 refinementInventory [] frontierSubject out).terminalFault.isSome = true ∧
    (answers 128 2 refinementInventory [] frontierSubject out).answers.map (·.applyTerm out) = [tag, named "Later"] := by
  cbv

theorem a_completed_recursive_query_has_the_same_reached_frames_at_more_depth :
    MainlineRecursiveTypeQuery.run 128 refinementInventory 2 frontierFrame frontierSubject out =
      MainlineRecursiveTypeQuery.run 128 refinementInventory 9 frontierFrame frontierSubject out := by
  apply MainlineRecursiveTypeQuery.completed_query_is_stable 128 refinementInventory (by decide)
  cbv

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeControls
