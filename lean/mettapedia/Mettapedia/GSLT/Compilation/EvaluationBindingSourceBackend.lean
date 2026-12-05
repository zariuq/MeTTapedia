import Mettapedia.GSLT.Compilation.EvaluationBindingSourceDirections
import Mettapedia.GSLT.Compilation.EvaluationBindingQueries

/-! # The backend selected by a directional source presentation

Every successful uniform guest compilation reads all right sides by capture.
A genuine forward use therefore forces the dedicated backend and excludes
the older capture-only binding preparation for the same source entry.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Uniform.DeclaredRewriteRules (compileAt?)
open ReferenceStep (readsByCapture)

private theorem capture_of_uniform {l : LanguageDef} {supply clauses}
    (ok : Uniform.EquationRules.clausesOf l supply = .ok clauses) {r : RewriteRule}
    (member : r ∈ l.rewrites) : readsByCapture r = true := by
  obtain ⟨_,_,lowered,_,_⟩ := Uniform.EquationRules.clausesOf_eq ok
  have capture := ((Uniform.DemandRules.ruleClauses_spec lowered).1 r member).1
  exact (Bool.and_eq_true_iff.mp capture).2

/-- On every name supply the public installer selects the directional
backend when a source has a genuine forward declaration and satisfies the
source occurrence conditions. -/
theorem selects_directional (e : ModuleProgram.Entry) (sort : String) (supply : List String)
    (valid : e.language.eraseBinderMetadata.validate = [])
    (free : e.language.eraseBinderMetadata.isEquationFree = true) (present : sort ∈ e.language.eraseBinderMetadata.typeNames)
    (rows : ∀ r ∈ e.language.eraseBinderMetadata.rewrites, DirectionalRow r)
    (genuine : ∃ r ∈ e.language.eraseBinderMetadata.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false) :
    ∃ installed, DerivedEvaluator.install e (.base sort) supply = .ok installed ∧
      installed.backend = .forwardDeclarations ∧ compileAt? e (.base sort) = some installed.target := by
  obtain ⟨out,forward,_⟩ := directional_coverage e sort valid free present rows genuine
  obtain ⟨r,mem,_,different⟩ := genuine
  unfold DerivedEvaluator.install
  split
  · rename_i result accepted
    unfold ModuleProgram.Entry.compileAt at accepted
    dsimp only at accepted
    split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · cases computed : Uniform.EquationRules.clausesOf e.language.eraseBinderMetadata supply with
        | error reason => simp [computed] at accepted
        | ok cs =>
          have cap := capture_of_uniform computed mem
          rw [different] at cap
          contradiction
  · split
    · rename_i out' found
      exact ⟨_,rfl,rfl,found⟩
    · rename_i h; rw [forward] at h; contradiction

/-- A proof that the capture-only preparation cannot cover the directional
source. This holds irrespective of the selected strategy, root and supply. -/
theorem capture_profile_excludes {lib : ModuleProgram.Library} {src : LanguageDef.ModuleSource.Module}
    {policy : LanguageDef.ModuleSource.ApplicationPolicy} (text sort : String) (supply : List String)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read lib src policy = .ok e)
    {r : RewriteRule} (member : r ∈ e.language.eraseBinderMetadata.rewrites) (different : readsByCapture r = false) :
    ¬Nonempty (BindingExecution.Prepared lib src text sort supply policy) := by
  rintro ⟨p⟩
  obtain ⟨same,_,compiled⟩ := (ModuleProgram.compileAt_iff lib src (.base sort) supply p.guest policy).mp p.checkedGuest
  obtain eq := Except.ok.inj (same.symm.trans read)
  rw [eq] at compiled
  rw [capture_of_uniform compiled member] at different
  contradiction

#print axioms selects_directional
#print axioms capture_profile_excludes
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
