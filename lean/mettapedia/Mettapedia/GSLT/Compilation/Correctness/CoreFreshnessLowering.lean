module

public import Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering
public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows

/-!
# Residual guard positions before query emission

The sort reader sees the local tests that survive lexical resolution.
Subsequent elaboration may change a contextual step into a scoped call,
but never changes which surviving positions contain a freshness test.
This comparison includes nested quantified calls and already-core rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction
open OrderedQueries (guardFree noPrimitive)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext inferEquationTypeContext)

private abbrev Lowered := Premise × List Site × List (String × Binding)

private theorem capture_clean {name x y : String} {i d : Nat} {b : Binding}
    {annotation : Option (List TypeExpr × TypeExpr)} {out : Lowered}
    (h : capturedStep name i d x y b annotation = .ok out) :
    guardFree out.1 = true := by
  cases annotation with
  | none =>
    simp [capturedStep, pure, Except.pure] at h
    subst out
    split <;> rfl
  | some pair =>
    obtain ⟨ds,t⟩ := pair
    by_cases valid : (ds == b.sorts && t == b.result) = true
    · simp [capturedStep,valid,pure,Except.pure] at h
      subst out
      split <;> rfl
    · simp [capturedStep,valid,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h

variable {l : LanguageDef.Source} {r : AuthoredRule} {sorts : List (String × TypeExpr)}
  {expanded : List (String × Nat)} {authored : List Premise} {bound : Anchors}
  {i d : Nat} {known : List Binding} {p : Premise} {ps : List Premise}

private theorem lower_premise {out : Lowered}
    (h : coreAt.lowerPremise l r sorts expanded authored bound i d known p = .ok out) :
    guardFree out.1 = guardFree p := by
  induction p generalizing d known out with
  | freshness condition | relationQuery =>
    simp only [coreAt.lowerPremise, pure, Except.pure, Except.ok.injEq] at h
    subst out
    rfl
  | congruence s t =>
    simp only [coreAt.lowerPremise] at h
    split at h
    · exact capture_clean h
    · cases h; rfl
  | scopedStep step =>
    obtain ⟨_,_,_,_⟩ := step
    simp only [coreAt.lowerPremise] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact capture_clean h | (cases h; rfl) | contradiction
  | forAll xs x body ih =>
    simp only [coreAt.lowerPremise, bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i found; cases h; have clean := ih found; exact clean)

private theorem lower_premises {rows : List Lowered}
    (h : coreAt.lowerPremises l r sorts expanded authored bound i known ps = .ok rows) :
    (rows.map Prod.fst).map guardFree = ps.map guardFree := by
  induction ps generalizing i known rows with
  | nil =>
    simp only [coreAt.lowerPremises, pure, Except.pure, Except.ok.injEq] at h
    subst rows
    rfl
  | cons p ps ih =>
    simp only [coreAt.lowerPremises, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i head
      split at h
      · cases h
      · rename_i tail
        cases h
        exact congrArg₂ List.cons (lower_premise head) (ih tail)

theorem by_sort (l : LanguageDef.Source) (expanded : List (String × Nat)) (p : Premise) :
    guardFree (corePremise l expanded p) = guardFree p := by
  induction p <;> simp only [corePremise,guardFree, *]

theorem core_flags {core : Core} (h : coreAt l r sorts = .ok core) :
    core.premises.map guardFree = (coreRow l r).premises.map guardFree := by
  unfold coreAt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i rows found
  repeat' split at h
  all_goals cases h
  simpa only [coreRow, List.map_map, Function.comp_def, by_sort] using lower_premises found

private theorem reduce_flags
    {sortsOf : RewriteRule →
      Except Mettapedia.GSLT.LanguageDef.EquationSortInference.SortInferenceError (List (String × TypeExpr))}
    {core : Core} (h : reduceRule l sortsOf r = .ok core) :
    core.premises.map guardFree = (coreRow l r).premises.map guardFree := by
  unfold reduceRule at h
  cases sorted : sortsOf (coreRow l r) with
  | error reason => simp [sorted, Except.mapError, bind, Except.bind] at h
  | ok sorts =>
    simp only [sorted, Except.mapError, bind, Except.bind] at h
    exact core_flags h

def ruleFlags (g : LanguageDef.Source) (row : RewriteRule) : List Bool :=
  if coreRule g row then row.premises.map guardFree
  else (coreRow g ⟨row.name,row.typeContext,row.premises,row.left,row.right,.rewrite⟩).premises.map guardFree

def lawFlags (g : LanguageDef.Source) (e : Equation) : List Bool :=
  if coreEquation g e then e.premises.map guardFree
  else (coreRow g ⟨e.name,e.typeContext,e.premises,e.left,e.right,.equation⟩).premises.map guardFree

private theorem erase_flag (p : Premise) : guardFree p.eraseBinderMetadata = guardFree p := by
  induction p <;> simp only [Premise.eraseBinderMetadata, guardFree, *]

theorem rewrite_flags {row out : RewriteRule} (h : presentRewrite l row = .ok out) :
    out.eraseBinderMetadata.premises.map guardFree = ruleFlags l row := by
  simp only [RewriteRule.eraseBinderMetadata,List.map_map,Function.comp_def,erase_flag]
  unfold presentRewrite at h
  by_cases done : coreRule l row = true
  · simp [done,pure,Except.pure] at h
    subst out
    exact (ite_eq_left done).symm
  · rw [ite_eq_right done] at h
    rw [ruleFlags,ite_eq_right done]
    cases read : readRewrite l row with
    | error err => simp [read,bind,Except.bind] at h
    | ok actual =>
      simp only [read,bind,Except.bind] at h
      repeat' split at h
      all_goals cases h
      unfold readRewrite at read
      simp only [bind,Except.bind] at read
      split at read
      · cases read
      · rename_i found
        cases read
        exact reduce_flags found

theorem equation_flags {law out : Equation} (h : presentEquation l law = .ok out) :
    (compareEquation out).premises.map guardFree = lawFlags l law := by
  simp only [compareEquation,List.map_map,Function.comp_def,erase_flag]
  unfold presentEquation at h
  by_cases done : coreEquation l law = true
  · simp [done,pure,Except.pure] at h
    subst out
    exact (ite_eq_left done).symm
  · rw [ite_eq_right done] at h
    rw [lawFlags,ite_eq_right done]
    cases read : readEquation l law with
    | error err => simp [read,bind,Except.bind] at h
    | ok actual =>
      simp only [read,bind,Except.bind] at h
      repeat' split at h
      all_goals cases h
      unfold readEquation at read
      simp only [bind,Except.bind] at read
      split at read
      · cases read
      · rename_i found
        cases read
        exact reduce_flags found


/-- Compute the guard profile before elaborating a candidate. Existing
core rows bypass lexical inference, as in the actual reader. -/
def ready (language : LanguageDef.Source) : Bool :=
  let grammar := canonicalGrammar language
  language.rewrites.all (fun r => (ruleFlags grammar r).all id) &&
    language.equations.all (fun e => (lawFlags grammar e).all id)

private theorem all_map {α β : Type} {step : α → Except Failure β}
    (f : α → List Bool) (g : β → List Premise)
    (preserves : ∀ a b, step a = .ok b → (g b).map guardFree = f a)
    {xs : List α} {ys : List β} (mapped : xs.mapM step = .ok ys) :
    ys.all (fun b => (g b).all guardFree) = xs.all (fun a => (f a).all id) := by
  have located := mapM_forall₂ step mapped
  clear mapped
  induction located with
  | nil => rfl
  | cons h _ ih =>
    rw [List.all_cons, List.all_cons, ← preserves _ _ h, List.all_map, ih]
    rfl

/-- Exact criterion for lexical lowering to suffice. Surviving tests
in this presentation become input-only queries in the issued core. -/
theorem presentation_iff {core : CoreLanguageDef} (h : l.toCore = .ok core) :
    noPrimitive core.presentation = ready l := by
  obtain ⟨named, converted, result⟩ := present_of_toCore h
  unfold present at converted
  cases rules : l.rewrites.mapM (presentRewrite (canonicalGrammar l)) with
  | error _ => simp [rules,bind,Except.bind] at converted
  | ok rs =>
    cases laws : l.equations.mapM (presentEquation (canonicalGrammar l)) with
    | error _ => simp [rules,laws,bind,Except.bind] at converted
    | ok es =>
      simp only [rules,laws,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at converted
      subst named
      rw [← result]
      simp only [noPrimitive, comparison, ready, List.all_map, Function.comp_def]
      exact congrArg₂ Bool.and
        (all_map _ (fun r => r.eraseBinderMetadata.premises) (fun _ _ h => rewrite_flags h) rules)
        (all_map _ (fun e => (compareEquation e).premises) (fun _ _ h => equation_flags h) laws)

#print axioms presentation_iff
#print axioms core_flags
#print axioms rewrite_flags
#print axioms equation_flags

end Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering
