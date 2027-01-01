module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInstantiation
public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaObjectAssignment

/-! # Closed object-valued assignments through the authored scoped runner -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF
open Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.BindingSyntax
open ScopedElaboration (metaArities)
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open EvaluationScopedSchemaTerms
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

theorem Program.side_supports (c : Program l n ty) :
    ContextualFamily.support (toFamily c.input.compiled.term) = [c.generated.identity] ∧
    ContextualFamily.support (toFamily (outputTerm c.input c.output)) = [c.generated.identity] := by
  obtain ⟨x,p,q,a,b,L,R,_,_,_,_,same⟩ := EvaluationScopedExtraction.extract_iff.mp c.extraction
  rw [←EvaluationScopedExtraction.sites_support [],←EvaluationScopedExtraction.sites_support [],L,R,same]
  exact ⟨rfl,rfl⟩

private theorem single_body {S : Signature} {M : List (MetaArity S)} {A : Ctx S} {k : S.Srt}
    (σ : Bodies S M) (j : Fin M.length) (t : Term (withMetas S M) A k)
    (one : ContextualFamily.support (toFamily t) = [j]) :
    ContextualFamily.instantiate (ContextualBinding.answer j (object (σ j))) (toFamily t) =
      object (Binding.instantiate σ t) := by
  refine (ContextualFamily.instantiate_congr _ (objectAssignment σ) _ ?_).trans (instantiate_objects σ t)
  intro x mem
  obtain rfl : x = j := by simpa [one] using mem
  exact ContextualBinding.answer_same _ _

/-- All canonical closed input instances are accepted. Both input and result
are independently built by ordinary substitution into the original two
reader terms. Only the input must have a canonical representation. -/
theorem Program.run_objects (c : Program l n ty)
    (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    (canonical : CanonicalObject (Binding.instantiate σ c.input.compiled.term)) :
    c.run? (erase (Binding.instantiate σ c.input.compiled.term)) =
      some (erase (Binding.instantiate σ (outputTerm c.input c.output))) := by
  let src := Binding.instantiate σ c.input.compiled.term
  have yes := (reifyTarget?_canonical_iff l (l.rewrites.get n) c.input.spec [] (erase src) ty).mpr ⟨src,canonical,rfl⟩
  obtain ⟨z,entered⟩ := Option.isSome_iff_exists.mp yes
  have same : z.term = src := CanonicalObject.erase_injective (l.rewrites.get n) c.input.spec z.canonical canonical z.readback
  have input : object src = toFamily z.compiled.term := by
    change toFamily (embed src) = _
    exact (congrArg (fun t => toFamily (embed t)) same.symm).trans (congrArg toFamily z.projection.embedding)
  let j := c.generated.identity
  apply (c.run_schema_iff ..).mpr
  refine ⟨z,entered,object (σ j),by simp [object_no_metas],(single_body σ j _ c.side_supports.1).trans input,?_⟩
  rw [single_body σ j _ c.side_supports.2]
  change readback (toListSchema (toFamily (embed _))) = _
  rw [list_roundtrip,readback_embed]

#print axioms Program.run_objects
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
