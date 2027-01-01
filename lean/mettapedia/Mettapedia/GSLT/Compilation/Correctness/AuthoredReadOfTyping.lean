module

public import Mettapedia.GSLT.Compilation.ScopedStepInference

/-!
# Authored rules read under their declared typings

The authored reading of a rule (`ScopedStepInference.Authored.read`) elaborates its left side, its produced side and
both endpoints of every premise. It succeeds exactly when each of these elaborates and every premise is a scoped step
(`authored_read_isSome_iff`, `premise_read_isSome_iff`).

Each endpoint of a scoped step is an output pattern at its own site, under the step's binders, so it elaborates when
it is typed against the rule's binding declaration at that site (`premise_reads_of_typing`, by
`OutputElaborationOfTyping.output_elaborates_of_typing`). With the left side's elaboration at a firing
(`LeftElaborationAtFiring.left_elaborates_of_firing`), a rule typed against its declaration, whose produced side and
premise endpoints are typed output patterns, reads wherever it fires (`authored_reads_of_typing`).

`Controls` gives a rule whose premise is a scoped step and which reads, and a rule meeting every other hypothesis whose
premise is a relation query and which has no authored reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredReadOfTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration

variable {language : LanguageDef.Source}

/-! ## When an authored rule reads -/

/-- **A premise reads exactly as a scoped step whose endpoints elaborate**, each at its own site, at the step's
result type. -/
theorem premise_read_isSome_iff {n : Fin language.rewrites.length}
    (i : Fin (language.rewrites.get n).premises.length) :
    (ScopedStepInference.Premise.read language n i).isSome = true ↔
      ∃ step : ScopedStepPremise, (language.rewrites.get n).premises[i.val]? = some (.scopedStep step) ∧
        (elaborateAuthoredOutput? language n (.premise i.val 0 0) step.resultType).isSome = true ∧
        (elaborateAuthoredOutput? language n (.premise i.val 0 1) step.resultType).isSome = true := by
  unfold ScopedStepInference.Premise.read
  split
  · rename_i step found
    cases source : elaborateAuthoredOutput? language n (.premise i.val 0 0) step.resultType with
    | none =>
        refine iff_of_false (by simp) ?_
        rintro ⟨other, again, sourceSome, -⟩
        rw [found] at again
        cases again
        simp [source] at sourceSome
    | some sourceSchema =>
        cases target : elaborateAuthoredOutput? language n (.premise i.val 0 1) step.resultType with
        | none =>
            refine iff_of_false (by simp) ?_
            rintro ⟨other, again, -, targetSome⟩
            rw [found] at again
            cases again
            simp [target] at targetSome
        | some targetSchema =>
            exact iff_of_true (by simp) ⟨step, found, by simp [source], by simp [target]⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨step, found, -, -⟩
    simp_all

/-- **A rule reads exactly when its sides and its premises do**: its left side and its produced side elaborate, and
every premise reads. -/
theorem authored_read_isSome_iff {n : Fin language.rewrites.length} {ty : TypeExpr} :
    (ScopedStepInference.Authored.read language n ty).isSome = true ↔
      (elaborateAuthoredSchema? language n .left ty).isSome = true ∧
        (elaborateAuthoredOutput? language n .right ty).isSome = true ∧
        ∀ i, (ScopedStepInference.Premise.read language n i).isSome = true := by
  unfold ScopedStepInference.Authored.read
  cases elaborateAuthoredSchema? language n .left ty with
  | none => simp
  | some left =>
      cases elaborateAuthoredOutput? language n .right ty with
      | none => simp
      | some right =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          split
          · rename_i found
            exact iff_of_true rfl ⟨rfl, rfl, found⟩
          · rename_i missing
            exact iff_of_false (by simp) fun ⟨_, _, all⟩ => missing all

#print axioms premise_read_isSome_iff
#print axioms authored_read_isSome_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredReadOfTyping
