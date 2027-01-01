module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaInstantiation

/-! # The public scoped runner agrees with both original reader terms

The output term is the reader's elaborated term. Its reader may already
have performed an explicit substitution authored on the right endpoint.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open EvaluationScopedSchemaTerms (toFamily toListSchema)
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

/-- On the runner's empty ambient context, the returned pattern is the
readback of one assignment applied to the output schema. Applying the very
same assignment to the input schema gives the reified starting term. -/
theorem Program.run_schema_iff (c : Program l n ty) (s v : Pattern) :
    c.run? s = some v ↔ ∃ z, ScopedElaboration.TargetReification.reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty = some z ∧
      ∃ B, c.generated.identity ∉ ContextualFamily.support B ∧
        ContextualFamily.instantiate (ContextualBinding.answer c.generated.identity B) (toFamily c.input.compiled.term) = toFamily z.compiled.term ∧
        readback (toListSchema (ContextualFamily.instantiate (ContextualBinding.answer c.generated.identity B)
          (toFamily (outputTerm c.input c.output)))) = v := by
  rw [c.run_exact]
  constructor
  · rintro ⟨z,reified,u,step,value⟩
    obtain ⟨B,fresh,start,rfl⟩ := (EvaluationScopedSchemaInstantiation.contracts_iff c.extraction ..).mp step
    exact ⟨z,reified,B,fresh,start,value⟩
  · rintro ⟨z,reified,B,fresh,start,value⟩
    exact ⟨z,reified,_,(EvaluationScopedSchemaInstantiation.contracts_iff c.extraction ..).mpr ⟨B,fresh,start,rfl⟩,value⟩

#print axioms Program.run_schema_iff
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
