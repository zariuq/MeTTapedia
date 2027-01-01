module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRawAgreement
public import Mettapedia.GSLT.Compilation.EvaluationScopedSource
import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonical

/-! # Exact raw execution from one declared metavariable on each original side

The source syntax determines the only declaration index and both rigid
contexts. A successful instance earns the object body at that index.
There are no unused arities to inhabit and every output read is covered.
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
variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

private theorem unique_index {r : RewriteRule} {x : String} {u : TypeExpr}
    (ctx : r.typeContext = [(x,u)]) (s t : RuleBindingSpec)
    (j : Fin (metaArities (language := l) r s).length) (k : Fin (metaArities (language := l) r t).length) : j.val = k.val := by
  have hj := j.isLt
  have hk := k.isLt
  simp only [metaArities_length,ctx,List.length_cons,List.length_nil] at hj hk
  omega

private theorem unique_name {r : RewriteRule} {x : String} {u : TypeExpr}
    (ctx : r.typeContext = [(x,u)]) (s : RuleBindingSpec) (j : Fin (metaArities (language := l) r s).length) :
    metaName (language := l) r s j = x := by
  let i : Fin r.typeContext.length := ⟨j.val,by simpa only [metaArities_length] using j.isLt⟩
  have member : r.typeContext.get i ∈ [(x,u)] := ctx ▸ List.get_mem r.typeContext i
  exact congrArg Prod.fst (List.mem_singleton.mp member)

private theorem covers_single {c : Program l n ty} (derived : derive? l n ty = some c)
    {x : String} {u : TypeExpr} (ctx : (l.rewrites.get n).typeContext = [(x,u)]) (used : x ∈ (l.rewrites.get n).left.freeFvarNames)
    (σ : Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)) : c.coveredOutputs = true := by
  have present : c.input.compiled.inputOccurrences ≠ [] := by
    intro empty
    have act := RawInstantiation.elaborateAuthoredSchema?_instantiates c.input (input_from_derive derived) [] σ
      (fun a mem => by rw [empty] at mem; contradiction)
    have usedInSource : x ∈ c.input.source.eraseBinderMetadata.freeFvarNames := by
      rw [c.input.comparison_eq (authored := (l.rewrites.get n).left) rfl,
        (GeneralEquationCanonical.erase_support (l.rewrites.get n).left).2.1]
      exact used
    have cannot := RawInstantiation.instantiateAt?_missing_capture (l.rewrites.get n) c.input.spec 0 .left [] 0 []
      c.input.source.eraseBinderMetadata x usedInSource rfl
    simp only [List.length_nil] at act
    rw [cannot] at act
    contradiction
  obtain ⟨a,at_⟩ := List.exists_mem_of_ne_nil _ present
  apply List.all_eq_true.mpr
  intro o _
  apply List.any_eq_true.mpr
  refine ⟨a,at_,Bool.and_eq_true_iff.mpr ⟨?_,beq_iff_eq.mpr (unique_index ctx _ _ _ _)⟩⟩
  obtain ⟨_,_,_,_,_,occ⟩ := o
  have input := RawInstantiation.input_named_index a
  have output := unique_name (l := l) ctx c.output.spec (metaIndex _ _ occ.index)
  exact beq_iff_eq.mpr (input.symm.trans ((unique_name ctx _ _).trans (output.symm.trans occ.named)))

private def singleBodies {S : Signature} {M : List (MetaArity S)} (j : Fin M.length) (only : ∀ i, i = j)
    (v : Term S (M.get j).1 (M.get j).2) : Bodies S M := fun i => (only i).symm ▸ v

private theorem Program.single_raw_results (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    let rule := l.rewrites.get n
    (∀ v, c.run? s = some v → matchRuleAt rule c.input.spec 0 s ≠ []) ∧
      ∀ raw ∈ matchRuleAt rule c.input.spec 0 s,
        (reduct? rule c.input.spec 0 raw).map Pattern.eraseBinderMetadata = c.run? s ∧
        (rule.right.hasCanonicalBinderMetadata = true → reduct? rule c.input.spec 0 raw = c.run? s) := by
  classical
  obtain ⟨_,ctx,_,_,_,_,_,L,R,_⟩ := (EvaluationScopedSource.extract_iff ..).mp syntax_
  let j := c.generated.identity
  have index : ∀ i, i = j := fun i => Fin.ext (unique_index ctx _ _ i j)
  let family := Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)
  by_cases exists_ : Nonempty family
  · obtain ⟨σ⟩ := exists_
    exact c.reified_raw_results derived (covers_single derived ctx (L.1 ▸ List.mem_cons_self) σ)
      ⟨σ⟩ s objectInput
  obtain ⟨z,_⟩ := Option.isSome_iff_exists.mp objectInput
  have noRun : c.run? s = none := by
    cases returned : c.run? s with
    | none => rfl
    | some v =>
        obtain ⟨w,_,B,_,input,_⟩ := (c.run_schema_iff s v).mp returned
        have same := input.trans (congrArg toFamily w.projection.embedding).symm
        have pureTerm : ContextualFamily.support (toFamily (embed (M := metaArities (language := l) (l.rewrites.get n) c.input.spec) w.projection.term)) = [] :=
          object_no_metas w.projection.term
        have size := EvaluationScopedSchemaInstantiation.body_support_le c.extraction B
        rw [same,pureTerm] at size
        simp only [List.length_nil] at size
        obtain ⟨obj,_⟩ := object_of_no_metas B (List.length_eq_zero_iff.mp (by omega))
        exact (exists_ ⟨singleBodies j index obj⟩).elim
  constructor
  · intro _ returned
    rw [noRun] at returned
    cases returned
  · intro raw mem
    obtain ⟨acc,_,agree⟩ := (RawMatching.authored_left_match c.input (input_from_derive derived) z).raw_sound _ mem
    cases got : acc.metas j with
    | some body => exact (exists_ ⟨singleBodies j index body⟩).elim
    | none =>
        have missing := agree.lookups j
        rw [got,Option.map_none,unique_name ctx c.input.spec j] at missing
        have cannot := RawInstantiation.reduct?_missing_capture (l.rewrites.get n) c.input.spec 0 raw q.name
          (R.1 ▸ List.mem_cons_self) missing
        rw [cannot, noRun]
        exact ⟨rfl, fun _ => rfl⟩

/-- In the single-metavariable class, the runner's answers are exactly the
raw reducts after binder-label erasure. -/
theorem Program.single_run_iff_raw (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s v : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    c.run? s = some v ↔ ∃ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s,
      (reduct? (l.rewrites.get n) c.input.spec 0 raw).map Pattern.eraseBinderMetadata = some v := by
  obtain ⟨nonempty, answers⟩ := c.single_raw_results derived syntax_ s objectInput
  constructor
  · intro returns
    obtain ⟨raw, mem⟩ := List.exists_mem_of_ne_nil _ (nonempty v returns)
    exact ⟨raw, mem, (answers raw mem).1.trans returns⟩
  · rintro ⟨raw, mem, result⟩
    exact (answers raw mem).1.symm.trans result

private theorem Program.raw_word_of_answers (c : Program l n ty) (derived : derive? l n ty = some c)
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true)
    (answer : Assignment → Option Pattern)
    (matched : ∀ v, c.run? s = some v → matchRuleAt (l.rewrites.get n) c.input.spec 0 s ≠ [])
    (read : ∀ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s, answer raw = c.run? s) :
    (matchRuleAt (l.rewrites.get n) c.input.spec 0 s).filterMap answer = (c.run? s).toList := by
  obtain ⟨z,_⟩ := Option.isSome_iff_exists.mp objectInput
  have size := (RawMatching.authored_left_match c.input (input_from_derive derived) z).cardinality
  cases found : matchRuleAt (l.rewrites.get n) c.input.spec 0 s with
  | nil =>
      cases returned : c.run? s with
      | none => rfl
      | some v => exact (matched v returned found).elim
  | cons raw tail =>
      rw [found, List.length_cons] at size
      obtain rfl : tail = [] := List.length_eq_zero_iff.mp (by omega)
      have member : raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s := found ▸ List.mem_cons_self
      rw [List.filterMap_cons, read raw member]
      cases c.run? s <;> rfl

/-- The ordered list of erased raw reducts agrees with the runner's answer. -/
theorem Program.single_raw_word (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    (matchRuleAt (l.rewrites.get n) c.input.spec 0 s).filterMap
      (fun raw => (reduct? (l.rewrites.get n) c.input.spec 0 raw).map Pattern.eraseBinderMetadata) =
      (c.run? s).toList := by
  obtain ⟨nonempty, answers⟩ := c.single_raw_results derived syntax_ s objectInput
  exact c.raw_word_of_answers derived s objectInput _ nonempty (fun raw mem => (answers raw mem).1)

/-- Canonical authored contracta give literal agreement of the answer list. -/
theorem Program.single_raw_word_canonical (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true)
    (canonicalRight : (l.rewrites.get n).right.hasCanonicalBinderMetadata = true) :
    (matchRuleAt (l.rewrites.get n) c.input.spec 0 s).filterMap (reduct? (l.rewrites.get n) c.input.spec 0) =
      (c.run? s).toList := by
  obtain ⟨nonempty, answers⟩ := c.single_raw_results derived syntax_ s objectInput
  exact c.raw_word_of_answers derived s objectInput _ nonempty (fun raw mem => (answers raw mem).2 canonicalRight)

#print axioms Program.single_run_iff_raw
#print axioms Program.single_raw_word
#print axioms Program.single_raw_word_canonical
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
