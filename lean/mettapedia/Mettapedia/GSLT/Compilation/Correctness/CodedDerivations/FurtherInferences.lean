module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionsAtTerms
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts

/-!
# A text with further inferences

Further inferences in the vocabulary of a text are read after those of the text, and neither part changes how the other
one is read (`readings_more`). So what has been computed for the two parts holds for the longer text: its inferences in
numbers are those of the two parts (`codes_more`, `textTable_more`), and it fits if both of them fit (`fits_more`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode (Declarations)
open FamilyFormation (Reading reading readings)
open JudgmentsWithProofs (fits fitting)

variable {K : Sorts} {d : Declarations K} {more : List (Scheme K ParametricDecode.Rule)}

section
variable (accepted : (readings d).isOk = true) (further : (readings (withRules d more)).isOk = true)
include accepted further

/-- **The inferences of a text with further ones** are read as those of the text and as the further ones. -/
theorem readings_more : readings (withRules d (d.rules ++ more)) =
    .ok ((found d).map (Reading.within (k := d) (is := d.rules) (d.rules ++ more)) ++
      (found (withRules d more)).map (Reading.within (d.rules ++ more))) := by
  have count : (found d).length = d.rules.length := found_length accepted
  have others : (found (withRules d more)).length = more.length := found_length further
  refine List.mapM_eq_ok_iff_forall₂.mpr (List.forall₂_iff_get.mpr ⟨?_, fun j here there => ?_⟩)
  · refine List.length_finRange.trans (List.length_append.trans ?_)
    rw [List.length_append, List.length_map, List.length_map, count, others]
  · rw [List.length_finRange] at here
    have here : j < (d.rules ++ more).length := here
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk]
    rcases Nat.lt_or_ge j d.rules.length with first | second
    · have inside : j < (found d).length := by rw [count]; exact first
      obtain ⟨_, same⟩ := reading_found accepted (List.getElem?_eq_getElem inside)
      rw [List.getElem_append_left (by rw [List.length_map]; exact inside), List.getElem_map]
      exact (reading_within (k := d) (is := d.rules) (i := ⟨j, first⟩) (j := ⟨j, here⟩)
        (List.getElem_append_left first).symm).trans (congrArg (Except.map _) same)
    · have inside : j - d.rules.length < (found (withRules d more)).length := by
        rw [List.length_append] at here
        omega
      obtain ⟨place, same⟩ := reading_found further (List.getElem?_eq_getElem inside)
      rw [List.getElem_append_right (by rw [List.length_map, count]; exact second)]
      simp only [List.length_map, count, List.getElem_map]
      exact (reading_within (k := d) (is := more) (i := ⟨j - d.rules.length, place⟩) (j := ⟨j, here⟩)
        (List.getElem_append_right second).symm).trans (congrArg (Except.map _) same)

theorem found_more : found (withRules d (d.rules ++ more)) =
    (found d).map (Reading.within (k := d) (is := d.rules) (d.rules ++ more)) ++
      (found (withRules d more)).map (Reading.within (d.rules ++ more)) := by
  rw [found, readings_more accepted further]
  rfl

/-- **They have the same codes.** -/
theorem codes_more (F : FormerPlaces K) : (found (withRules d (d.rules ++ more))).map (codeProved F) =
    (found d).map (clauseOf F) ++ (found (withRules d more)).map (codeProved F) := by
  rw [found_more accepted further, List.map_append, List.map_map, List.map_map]
  rfl

/-- The inferences of the longer text as a table. -/
theorem textTable_more (F : FormerPlaces K) : textTable F (found (withRules d (d.rules ++ more))) =
    tableOf (provedNumbers F d.constructors d.judgments)
      ((found d).map (clauseOf F) ++ (found (withRules d more)).map (codeProved F)) [] :=
  congrArg (tableOf (provedNumbers F d.constructors d.judgments) · []) (codes_more accepted further F)
end

/-- Every inference of a text that fits asks only for declared judgments and equations. -/
theorem fitting_of_fits (fit : fits d = true) : ∀ r ∈ found d, fitting r = true := by
  have read := readings_found (accepted_of_fits fit)
  unfold fits at fit
  rw [read] at fit
  exact List.all_eq_true.mp fit

/-- Whether an inference fits does not depend on the other inferences. -/
theorem fitting_within {is rs : List (Scheme K ParametricDecode.Rule)} (r : Reading (withRules d is)) :
    fitting (r.within rs) = fitting r := by kernel_rfl

/-- **A text with further inferences fits**, if the text and the further inferences do. -/
theorem fits_more (first : fits d = true) (second : fits (withRules d more) = true) :
    fits (withRules d (d.rules ++ more)) = true := by
  have accepted := accepted_of_fits first
  have further := accepted_of_fits second
  refine fits_of_found (by rw [readings_more accepted further]; rfl) ?_
  rw [found_more accepted further]
  exact List.forall_mem_append.mpr
    ⟨List.forall_mem_map.mpr fun r mem =>
      (fitting_within (d := d) (is := d.rules) r).trans (fitting_of_fits first r mem),
    List.forall_mem_map.mpr fun r mem => (fitting_within r).trans (fitting_of_fits second r mem)⟩

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
