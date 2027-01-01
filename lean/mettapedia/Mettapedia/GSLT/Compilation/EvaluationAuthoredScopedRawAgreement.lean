module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRaw
import all Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedObjects

/-! # Public scoped execution and the original raw rule on closed objects

A reified input supplies the object context. Default objects inhabit the
declaration arities so that unused slots of a partial matcher accumulator
can be completed. The selected body is recovered from the input itself.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF
open Binding MeTTaIL
open Syntax ScopedRuleMatching
open LanguageDef.BindingSyntax
open ScopedElaboration ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open EvaluationScopedSchemaTerms
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open private single_body from Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedObjects
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

private theorem bodies_of_witness (c : Program l n ty)
    (defaults : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    {s : Pattern} (z : ReifiedTarget l (l.rewrites.get n) c.input.spec [] s ty)
    (B : Term (Family (signatureOf l) (metaArities (l.rewrites.get n) c.input.spec))
      ((metaArities (language := l) (l.rewrites.get n) c.input.spec).get c.generated.identity).1
      ((metaArities (language := l) (l.rewrites.get n) c.input.spec).get c.generated.identity).2)
    (input : ContextualFamily.instantiate (ContextualBinding.answer c.generated.identity B)
      (toFamily c.input.compiled.term) = toFamily z.compiled.term) :
    ∃ σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec),
      Binding.instantiate σ c.input.compiled.term = z.term := by
  let j := c.generated.identity
  have observed : ContextualFamily.instantiate (ContextualBinding.answer j B) (toFamily c.input.compiled.term) = object z.term :=
    input.trans (congrArg toFamily z.projection.embedding).symm
  have size := EvaluationScopedSchemaInstantiation.body_support_le c.extraction B
  rw [observed,object_no_metas] at size
  have empty : ContextualFamily.support B = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
  obtain ⟨obj,orig⟩ := object_of_no_metas B empty
  let σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec) := Function.update defaults j obj
  have here : object (σ j) = B := by simpa [σ] using orig
  have left := single_body σ j _ c.side_supports.1
  rw [here,observed] at left
  have eq := congrArg toListSchema left
  change toListSchema (toFamily (embed z.term)) = toListSchema (toFamily (embed (Binding.instantiate σ c.input.compiled.term))) at eq
  rw [list_roundtrip,list_roundtrip] at eq
  exact ⟨σ,embed_injective defaults eq.symm⟩

private theorem bodies_of_match (c : Program l n ty) (derived : derive? l n ty = some c)
    (defaults : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
    {s : Pattern} (z : ReifiedTarget l (l.rewrites.get n) c.input.spec [] s ty) {raw}
    (mem : raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s) :
    ∃ σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec),
      Binding.instantiate σ c.input.compiled.term = z.term := by
  classical
  have table := RawMatching.authored_left_match c.input (input_from_derive derived) z
  obtain ⟨a,yes,_⟩ := table.raw_sound raw mem
  let σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec) :=
    fun j => (a.metas j).getD (defaults j)
  have extend : MExtends (fun _ v => Term.var v) σ a := by
    constructor
    · intro _ v; exact nomatch v
    · intro j v hit; simp [σ,hit]
  have equal := smatchT_sound emptyMAcc a c.input.compiled.term z.term yes _ σ extend
  exact ⟨σ,by simpa only [bind_id] using equal⟩

/-- On a reifiable input the runner's answer has a raw match, and each
raw match determines the answer observed through binder-label erasure. -/
theorem Program.reified_raw_results (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (inhabited : Nonempty (Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)))
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    let rule := l.rewrites.get n
    (∀ v, c.run? s = some v → matchRuleAt rule c.input.spec 0 s ≠ []) ∧
      ∀ raw ∈ matchRuleAt rule c.input.spec 0 s,
        (reduct? rule c.input.spec 0 raw).map Pattern.eraseBinderMetadata = c.run? s ∧
        (rule.right.hasCanonicalBinderMetadata = true → reduct? rule c.input.spec 0 raw = c.run? s) := by
  obtain ⟨fallback⟩ := inhabited
  obtain ⟨z,entered⟩ := Option.isSome_iff_exists.mp objectInput
  have obs (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec))
      (instance_ : Binding.instantiate σ c.input.compiled.term = z.term) :
      matchRuleAt (l.rewrites.get n) c.input.spec 0 s ≠ [] ∧
        ∀ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s,
          (reduct? (l.rewrites.get n) c.input.spec 0 raw).map Pattern.eraseBinderMetadata = c.run? s ∧
          ((l.rewrites.get n).right.hasCanonicalBinderMetadata = true →
            reduct? (l.rewrites.get n) c.input.spec 0 raw = c.run? s) := by
    have form : erase (Binding.instantiate σ c.input.compiled.term) = s := (congrArg erase instance_).trans z.readback
    have law := (c.raw_run_objects derived covered σ (instance_.symm ▸ z.canonical)).2
    simpa only [form] using law
  constructor
  · intro v returns
    obtain ⟨w,read,B,_,input,_⟩ := (c.run_schema_iff s v).mp returns
    obtain rfl := Option.some.inj (read.symm.trans entered)
    obtain ⟨σ,eq⟩ := bodies_of_witness c fallback w B input
    exact (obs σ eq).1
  · intro raw mem
    obtain ⟨σ,eq⟩ := bodies_of_match c derived fallback z mem
    exact (obs σ eq).2 raw mem

/-- On a reifiable closed input, raw reducts after binder-label erasure are
exactly the answers of the public scoped evaluator. -/
theorem Program.run_iff_raw (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (inhabited : Nonempty (Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)))
    (s v : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    c.run? s = some v ↔ ∃ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s,
      (reduct? (l.rewrites.get n) c.input.spec 0 raw).map Pattern.eraseBinderMetadata = some v := by
  obtain ⟨nonempty, answers⟩ := c.reified_raw_results derived covered inhabited s objectInput
  constructor
  · intro returns
    obtain ⟨raw, mem⟩ := List.exists_mem_of_ne_nil _ (nonempty v returns)
    exact ⟨raw, mem, (answers raw mem).1.trans returns⟩
  · rintro ⟨raw, mem, result⟩
    exact (answers raw mem).1.symm.trans result

/-- Canonical authored contracta give literal agreement with raw reduction. -/
theorem Program.run_iff_raw_canonical (c : Program l n ty) (derived : derive? l n ty = some c)
    (covered : c.coveredOutputs = true)
    (inhabited : Nonempty (Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)))
    (s v : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true)
    (canonicalRight : (l.rewrites.get n).right.hasCanonicalBinderMetadata = true) :
    c.run? s = some v ↔ ∃ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s,
      reduct? (l.rewrites.get n) c.input.spec 0 raw = some v := by
  obtain ⟨nonempty, answers⟩ := c.reified_raw_results derived covered inhabited s objectInput
  constructor
  · intro returns
    obtain ⟨raw, mem⟩ := List.exists_mem_of_ne_nil _ (nonempty v returns)
    exact ⟨raw, mem, ((answers raw mem).2 canonicalRight).trans returns⟩
  · rintro ⟨raw, mem, result⟩
    exact ((answers raw mem).2 canonicalRight).symm.trans result

#print axioms Program.run_iff_raw
#print axioms Program.run_iff_raw_canonical
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
