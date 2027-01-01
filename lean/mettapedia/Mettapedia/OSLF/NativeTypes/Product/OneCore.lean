module

public import Mettapedia.OSLF.NativeTypes.Product.Query
public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows

@[expose] public section

/-!
# One core for every reading of a file

The module reader keeps the checked core. A modal observer uses the
certified language selected by the full sorted declaration when one
exists. Otherwise it uses the core's resolved presentation. The
observation retains exactly the file's core (`ModuleReading.reissue`).
The proof uses three facts.
- the direct reading reduces the rows with named binders as the core reduction does, and keeps the others, which the
  core reduction then reduces in the same signature (`reduce_directReading`);
- the certified language a direct reading presents is one whose rows, sorted by elaboration, are the reading, and
  every certified language has the core of its sorted rows (`certified_core`, checked by evaluation in the kernel);
- the core of a core is itself (`CoreReduction.reduce_reduce`).

So whichever reading the executable answers over, its core is the file's core (`readingOf_core`).
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction

/-- Rows that a first mapping sends to rows with the same image under a second have the same images. -/
theorem mapM_images_eq {α β ε : Type} (first : α → Except ε α) (second : α → Except ε β)
    (same : ∀ row result, first row = .ok result → second result = second row) :
    ∀ (rows results : List α), rows.mapM first = .ok results → results.mapM second = rows.mapM second
  | [], results, mapped => by
      simp only [List.mapM_nil] at mapped
      cases mapped
      rfl
  | row :: rows, results, mapped => by
      simp only [List.mapM_cons] at mapped
      cases head : first row with
      | error problem => simp only [head, bind, Except.bind] at mapped; cases mapped
      | ok result =>
          cases tail : rows.mapM first with
          | error problem => simp only [head, tail, bind, Except.bind] at mapped; cases mapped
          | ok rest =>
              simp only [head, tail, bind, Except.bind, pure, Except.pure] at mapped
              cases mapped
              simp only [List.mapM_cons, same row result head, mapM_images_eq first second same rows rest tail]

/-- A rewrite the direct reading reads has the core of the rewrite written. -/
theorem reduceRewrite_directRow (grammar : LanguageDef.Source) (row result : RewriteRule)
    (read : (if namesBinders row.left row.right row.premises then reduceRewrite grammar row else pure row) =
      .ok result) :
    reduceRewrite grammar result = reduceRewrite grammar row := by
  split at read
  · rw [reduceRewrite_of_core grammar (reduceRewrite_core grammar read), read]
  · cases read
    rfl

/-- An equation the direct reading reads has the core of the equation written. -/
theorem reduceEquation_directRow (grammar : LanguageDef.Source) (row result : Equation)
    (read : (if namesBinders row.left row.right row.premises then reduceEquation grammar row else pure row) =
      .ok result) :
    reduceEquation grammar result = reduceEquation grammar row := by
  split at read
  · rw [reduceEquation_of_core grammar (reduceEquation_core grammar read), read]
  · cases read
    rfl

/-- The direct reading keeps the language's name, sorts and constructors, and reads its rows. -/
theorem directReading_rows {language direct : LanguageDef.Source} (read : directReading language = .ok direct) :
    ∃ equations rewrites,
      language.equations.mapM (fun row =>
          if namesBinders row.left row.right row.premises then reduceEquation (canonicalGrammar language) row
          else pure row) = .ok equations ∧
        language.rewrites.mapM (fun row =>
          if namesBinders row.left row.right row.premises then reduceRewrite (canonicalGrammar language) row
          else pure row) = .ok rewrites ∧
        direct = withRows language equations rewrites := by
  unfold directReading at read
  dsimp only at read
  cases equated : language.equations.mapM (fun row =>
      if namesBinders row.left row.right row.premises then reduceEquation (canonicalGrammar language) row
      else pure row) with
  | error problem => rw [equated] at read; cases read
  | ok equations =>
      cases rewritten : language.rewrites.mapM (fun row =>
          if namesBinders row.left row.right row.premises then reduceRewrite (canonicalGrammar language) row
          else pure row) with
      | error problem => rw [equated, rewritten] at read; cases read
      | ok rewrites =>
          rw [equated, rewritten] at read
          cases read
          exact ⟨equations, rewrites, rfl, rfl, rfl⟩

/-- **The direct reading of a language has its core.** -/
theorem reduce_directReading {language direct : LanguageDef.Source} (read : directReading language = .ok direct) :
    reduce direct = reduce language := by
  obtain ⟨equations, rewrites, equated, rewritten, rfl⟩ := directReading_rows read
  rw [reduce_withRows]
  have sameRewrites := mapM_images_eq _ (reduceRewrite (canonicalGrammar language))
    (reduceRewrite_directRow (canonicalGrammar language)) _ _ rewritten
  have sameEquations := mapM_images_eq _ (reduceEquation (canonicalGrammar language))
    (reduceEquation_directRow (canonicalGrammar language)) _ _ equated
  rw [sameRewrites, sameEquations]
  exact (reduce_eq language).symm

/-- Whether sorting the variables of a language's rows, as elaboration does (`ModuleSource.inferSorts`), keeps its
core. -/
def sortingKeepsCore (language : LanguageDef.Source) : Bool :=
  match Mettapedia.GSLT.LanguageDef.ModuleSource.inferSorts language with
  | .ok total => decide (reduce total.1 = reduce language)
  | .error _ => true

/-- The certified languages, by name. -/
theorem certifiedLanguages_eq : certifiedLanguages =
    [Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance.piCalc,
      Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance.piParallelFragment,
      Mettapedia.Languages.ProcessCalculi.Ambient.Full.ambientNuCalc,
      Mettapedia.Languages.ProcessCalculi.Ambient.Comm.ambientCommCalc,
      Mettapedia.Languages.ProcessCalculi.CCS.ccsCalc, Mettapedia.Languages.ProcessCalculi.CCS.Replicated.ccsRepCalc,
      rhoCalc, Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegionControls.aliased,
      Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalUnwrapControls.wrapped,
      Mettapedia.Languages.ProcessCalculi.CCS.Recursive.ccsRecCalc,
      Mettapedia.OSLF.NativeTypes.Executable.FiniteModelControls.fullLambda] := rfl

set_option maxHeartbeats 1000000 in
/-- **Every certified language has the core of its sorted rows**: sorting the variables of its rows, as elaboration
does, keeps its core. -/
theorem certified_core : ∀ language ∈ certifiedLanguages, ∀ total,
    Mettapedia.GSLT.LanguageDef.ModuleSource.inferSorts language = .ok total → reduce total.1 = reduce language := by
  have kept : ∀ language ∈ certifiedLanguages, sortingKeepsCore language = true := by
    intro language member
    rw [certifiedLanguages_eq] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide_cbv
  intro language member total sorted
  have held := kept language member
  simp only [sortingKeepsCore, sorted] at held
  exact of_decide_eq_true held

/-- A profile is selected by the full sorted declaration. A label alone
cannot authorize a specialized reading. -/
theorem selected_core {language profile : LanguageDef.Source}
    (selected : (directReading language).toOption.bind certifiedPresentation = some profile) :
    profile ∈ certifiedLanguages ∧ reduce profile = reduce language := by
  cases directly : directReading language with
  | error _ => simp [directly, Except.toOption] at selected
  | ok direct =>
    simp only [directly, Except.toOption, Option.bind_some] at selected
    have member := List.mem_of_find?_eq_some selected
    have matched := List.find?_some selected
    simp only [beq_iff_eq, Option.map_eq_some_iff] at matched
    obtain ⟨total, sorted, rfl⟩ := matched
    have elaborated : Mettapedia.GSLT.LanguageDef.ModuleSource.inferSorts profile = .ok total := by
      revert sorted
      cases Mettapedia.GSLT.LanguageDef.ModuleSource.inferSorts profile <;> simp [Except.toOption]
    exact ⟨member, (certified_core profile member total elaborated).symm.trans
      (reduce_directReading directly)⟩

theorem issued_of_reduce {language : LanguageDef.Source} {core : CoreLanguageDef}
    (reduced : reduce language = .ok core.presentation) : language.toCore = .ok core := by
  simp only [LanguageDef.Source.toCore, reduced, bind, Except.bind, core.checked, ↓reduceDIte]
  exact congrArg Except.ok core.reissue

theorem ModuleReading.reduces (reading : ModuleReading) :
    reduce reading.presentation = .ok reading.core.presentation := by
  obtain ⟨source,issued,selected⟩ := reading.origin
  have reduced := reduce_of_toCore issued
  unfold presentation
  rw [← selected]
  cases h : (directReading source).toOption.bind certifiedPresentation with
  | none => exact reduce_reduce reduced
  | some _ => exact (selected_core h).2.trans reduced

/-- Rechecking an observed presentation yields the same clauses and
namespace as the installation, including certified spellings. -/
theorem ModuleReading.reissue (reading : ModuleReading) :
    reading.presentation.toCore = .ok reading.core :=
  issued_of_reduce reading.reduces

theorem issueModule_core {language : LanguageDef.Source} {reading : ModuleReading}
    (read : issueModule (.ok language) = .ok reading) :
    language.toCore = .ok reading.core := by
  simp only [issueModule] at read
  split at read <;> cases read
  assumption

/-- Every modal reading of a file has the file's core. -/
theorem readingOf_core {language reading : LanguageDef.Source} (read : readingOf (.ok language) = .ok reading) :
    reduce reading = reduce language := by
  cases issued : issueModule (.ok language) with
  | error e => simp [readingOf, issued, Except.map] at read
  | ok file =>
    simp only [readingOf, issued, Except.map, Except.ok.injEq] at read
    subst reading
    exact file.reduces.trans (reduce_of_toCore (issueModule_core issued)).symm

set_option maxHeartbeats 1500000 in
/-- The extra check loses none of the established certified languages. -/
theorem certified_issued : ∀ language ∈ certifiedLanguages, language.toCore.toOption.isSome = true := by
  intro language member
  rw [certifiedLanguages_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide_cbv

theorem readingOf_certified {language profile : LanguageDef.Source}
    (selected : (directReading language).toOption.bind certifiedPresentation = some profile) :
    readingOf (.ok language) = .ok profile := by
  obtain ⟨member,eq⟩ := selected_core selected
  have existsCore := certified_issued profile member
  cases checked : profile.toCore with
  | error _ => simp [checked, Except.toOption] at existsCore
  | ok core =>
    have same := issued_of_reduce (eq.symm.trans (reduce_of_toCore checked))
    simp only [readingOf, issueModule]
    split
    · rename_i _ h
      rw [same] at h
      contradiction
    · simp [Except.map, ModuleReading.presentation, selected]

end Mettapedia.OSLF.NativeTypes.Product

end
