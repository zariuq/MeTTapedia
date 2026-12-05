import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRawAgreement
import Mettapedia.GSLT.Compilation.EvaluationScopedSource

/-! # Exact raw execution from one declared metavariable on each original side

The source syntax determines the only declaration index and both rigid
contexts. A successful instance earns the object body at that index.
There are no unused arities to inhabit and every output read is covered.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF
open Binding MeTTaIL
open Syntax ScopedRuleMatching
open LanguageDef.BindingSyntax
open ScopedElaboration ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open EvaluationScopedSchemaTerms
variable {l : LanguageDef} {n : Fin l.rewrites.length} {ty : TypeExpr}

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
    have src : c.input.source = (l.rewrites.get n).left := (Option.some.inj c.input.atSite).symm
    have cannot := RawInstantiation.instantiateAt?_missing_capture (l.rewrites.get n) c.input.spec 0 .left [] 0 []
      c.input.source x (src.symm ▸ used) rfl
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

/-- On the independent original syntax class, the public runner returns
exactly the existing raw contextual reducts on reifiable closed inputs. -/
theorem Program.single_run_iff_raw (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s v : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    c.run? s = some v ↔ ∃ raw ∈ matchRuleAt (l.rewrites.get n) c.input.spec 0 s, reduct? (l.rewrites.get n) c.input.spec 0 raw = some v := by
  classical
  obtain ⟨_,ctx,_,_,_,_,_,L,R,_⟩ := (EvaluationScopedSource.extract_iff ..).mp syntax_
  let j := c.generated.identity
  have index : ∀ i, i = j := fun i => Fin.ext (unique_index ctx _ _ i j)
  let family := Bodies (signatureOf l) (metaArities (language := l) (l.rewrites.get n) c.input.spec)
  by_cases exists_ : Nonempty family
  · obtain ⟨σ⟩ := exists_
    exact c.run_iff_raw derived (covers_single derived ctx (L.1 ▸ List.mem_cons_self) σ) ⟨σ⟩ s v objectInput
  obtain ⟨z,entered⟩ := Option.isSome_iff_exists.mp objectInput
  constructor
  · intro returned
    obtain ⟨w,read,B,_,input,_⟩ := (c.run_schema_iff s v).mp returned
    have same := input.trans (congrArg toFamily w.projection.embedding).symm
    have pureTerm : ContextualFamily.support (toFamily (embed (M := metaArities (language := l) (l.rewrites.get n) c.input.spec) w.projection.term)) = [] :=
      object_no_metas w.projection.term
    have size := EvaluationScopedSchemaInstantiation.body_support_le c.extraction B
    rw [same,pureTerm] at size
    obtain ⟨obj,_⟩ := object_of_no_metas B (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size))
    exact (exists_ ⟨singleBodies j index obj⟩).elim
  · rintro ⟨raw,mem,value⟩
    obtain ⟨acc,_,agree⟩ := (RawMatching.authored_left_match c.input (input_from_derive derived) z).raw_sound _ mem
    cases got : acc.metas j with
    | some body => exact (exists_ ⟨singleBodies j index body⟩).elim
    | none =>
      have missing := agree.lookups j
      rw [got,Option.map_none,unique_name ctx c.input.spec j] at missing
      have cannot := RawInstantiation.reduct?_missing_capture (l.rewrites.get n) c.input.spec 0 raw q.name
        (R.1 ▸ List.mem_cons_self) missing
      rw [cannot] at value
      contradiction

/-- The raw matcher has at most one result at this canonical input. The
complete ordered list of successful raw reducts is the runner's option
converted to a list. -/
theorem Program.single_raw_word (c : Program l n ty) (derived : derive? l n ty = some c)
    {q : EvaluationScopedSource.Shape} (syntax_ : EvaluationScopedSource.extract? l (l.rewrites.get n) = some q)
    (s : Pattern) (objectInput : (reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty).isSome = true) :
    (matchRuleAt (l.rewrites.get n) c.input.spec 0 s).filterMap (reduct? (l.rewrites.get n) c.input.spec 0) = (c.run? s).toList := by
  classical
  obtain ⟨z,_⟩ := Option.isSome_iff_exists.mp objectInput
  have size := (RawMatching.authored_left_match c.input (input_from_derive derived) z).cardinality
  let xs := (matchRuleAt (l.rewrites.get n) c.input.spec 0 s).filterMap (reduct? (l.rewrites.get n) c.input.spec 0)
  have length : xs.length ≤ 1 := Nat.le_trans (List.length_filterMap_le _ _) size
  have every (u : Pattern) : u ∈ xs ↔ c.run? s = some u := List.mem_filterMap.trans (c.single_run_iff_raw derived syntax_ s u objectInput).symm
  change xs = _
  cases h : xs with
  | nil =>
    cases actual : c.run? s with
    | none => rfl
    | some u => exact False.elim (List.not_mem_nil (h ▸ (every u).mpr actual))
  | cons u us =>
    have out := (every u).mp (h ▸ List.mem_cons_self)
    rw [h,List.length_cons] at length
    obtain rfl : us = [] := List.length_eq_zero_iff.mp (by omega)
    rw [out]; rfl

#print axioms Program.single_run_iff_raw
#print axioms Program.single_raw_word
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
