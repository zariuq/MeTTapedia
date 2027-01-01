module

public import Mettapedia.GSLT.Control.Strategies
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Installing a module's strategies on its checked language

The theory selection belongs to the source file. Each strategy has its
own target. Resolving a qualified entry and issuing its clauses must
preserve the distinction between an unfolding rule and a constructor
with a field called `earlier`. Lookup by role, target and name retains
even the number of conflicting declarations.

A module may describe an evaluator and a search procedure without
granting the caller any control over the outcomes of a guest step.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyLayer

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open AuthoredEvaluation.Named

section Names

open CoreReduction
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext)

private theorem read_name {l : LanguageDef.Source} {r r' : RewriteRule}
    (ok : readRewrite l r = .ok r') : r'.name = r.name := by
  unfold readRewrite at ok
  cases h : reduceRule l (inferRuleTypeContext l [])
      ⟨r.name,r.typeContext,r.premises,r.left,r.right,.rewrite⟩ with
  | error => simp [bind,Except.bind,h] at ok
  | ok =>
    simp only [bind,Except.bind,h,pure,Except.pure,Except.ok.injEq] at ok
    subst r'
    rfl

private theorem present_name {l : LanguageDef.Source} {r r' : RewriteRule}
    (ok : presentRewrite l r = .ok r') : r'.name = r.name := by
  unfold presentRewrite at ok
  split at ok
  · exact congrArg RewriteRule.name (Except.ok.inj ok).symm
  cases h : readRewrite l r with
  | error => simp [bind,Except.bind,h] at ok
  | ok row =>
    simp only [bind,Except.bind,h] at ok
    split at ok
    · split at ok
      · exact (congrArg RewriteRule.name (Except.ok.inj ok).symm).trans (read_name h)
      · contradiction
    · contradiction

private theorem present_names {l : LanguageDef.Source} {rs rs' : List RewriteRule}
    (ok : rs.mapM (presentRewrite l) = .ok rs') :
    rs'.map RewriteRule.name = rs.map RewriteRule.name := by
  induction rs generalizing rs' with
  | nil =>
    simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at ok
    subst rs'
    rfl
  | cons r rs ih =>
    rw [List.mapM_cons] at ok
    cases h : presentRewrite l r with
    | error => simp [bind,Except.bind,h] at ok
    | ok row =>
      cases t : rs.mapM (presentRewrite l) with
      | error => simp [bind,Except.bind,h,t] at ok
      | ok rows =>
        simp only [bind,Except.bind,h,t,pure,Except.pure,Except.ok.injEq] at ok
        subst rs'
        rw [List.map_cons,List.map_cons,present_name h,ih t]

/-- Constructor and rule names survive in their original order, including
repetitions, even when binder slots and ordered conditions change. -/
theorem core_names {l : LanguageDef.Source} {c : CoreLanguageDef} (ok : l.toCore = .ok c) :
    c.name = l.name ∧ c.language.terms.map GrammarRule.label = l.terms.map GrammarRule.label ∧
    c.language.rewrites.map RewriteRule.name = l.rewrites.map RewriteRule.name := by
  unfold LanguageDef.Source.toCore reduce present at ok
  cases h : l.rewrites.mapM (presentRewrite (canonicalGrammar l)) with
  | error => simp [bind,Except.bind,h,Except.map] at ok
  | ok rs =>
    cases t : l.equations.mapM (presentEquation (canonicalGrammar l)) with
    | error => simp [bind,Except.bind,h,t,Except.map] at ok
    | ok es =>
      simp only [bind,Except.bind,h,t,pure,Except.pure,Except.map] at ok
      split at ok
      · obtain rfl := Except.ok.inj ok
        rw [CoreLanguageDef.language_ofResolved]
        refine ⟨rfl,?_,?_⟩
        · change (l.terms.map canonicalGrammarRule).map GrammarRule.label = _
          simp only [List.map_map,Function.comp_def,canonicalGrammarRule_eq]
        · simpa only [OrderedQueries.language,OrderedQueries.rule,comparison,
            RewriteRule.eraseBinderMetadata,List.map_map,Function.comp_def] using present_names h
      · contradiction

end Names

/-- Only declarations targeting this entry have an interpretation here.
An imported theory does not make the supplier's strategy a local one. -/
def localEntries (c : CoreLanguageDef) (bs : List StrategyBlock) : List (Entry c) :=
  bs.filterMap (fun b => issue c (.attached b))

def atEntry (l : LanguageDef.Source) (bs : List StrategyBlock) : LanguageDef declarations :=
  ⟨l, (bs.filter (fun b => b.target == l.name)).map Phrase.attached⟩

theorem local_blocks (c : CoreLanguageDef) (bs : List StrategyBlock) :
    blocks (localEntries c bs) = bs.filter (fun b => b.target == c.name) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.target = c.name <;> simp [blocks,localEntries,issue,h] at ih ⊢ <;> exact ih

theorem local_environment (c : CoreLanguageDef) (bs : List StrategyBlock) (i : Rule c) :
    names (localEntries c bs) i = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.target = c.name <;> simp [names,localEntries,issue,h] at ih ⊢ <;> exact ih

private theorem read_local (c : CoreLanguageDef) (bs : List StrategyBlock) :
    read c ((bs.filter (fun b => b.target == c.name)).map Phrase.attached) = some (localEntries c bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.target = c.name <;> simp [read,localEntries,issue,h] at ih ⊢ <;> simp [ih]

theorem install_atEntry {l : LanguageDef.Source} {c : CoreLanguageDef}
    (ok : l.toCore = .ok c) (bs : List StrategyBlock) :
    install (atEntry l bs) = .ok (enrich c (localEntries c bs)) := by
  refine (install_iff _ _).mpr ⟨ok,?_,?_⟩
  · change read c ((bs.filter (fun b => b.target == l.name)).map Phrase.attached) = _
    rw [← (core_names ok).1]
    exact read_local c bs
  · change Disjoint (localEntries c bs)
    intro i
    rw [local_environment]
    decide

/-- Resolving a name after checking gives exactly the authored result.
This includes an absent declaration and an ambiguity in just one role. -/
theorem lookup_atEntry {l : LanguageDef.Source} {c : CoreLanguageDef}
    (ok : l.toCore = .ok c) (bs : List StrategyBlock) (r : StrategyRoles.Role) (key : String) :
    StrategyRoles.select c.language r (blocks (localEntries c bs)) c.name key =
      StrategyRoles.select l r bs l.name key := by
  obtain ⟨name,heads,rules⟩ := core_names ok
  have roles := StrategyRoles.classify_names l c.language heads rules
  rw [local_blocks,name]
  unfold StrategyRoles.select StrategyRoles.forRole selectStrategy matching
  simp only [List.filter_filter,roles,Bool.and_assoc]
  congr 1
  apply List.filter_congr
  intro b _
  simp [Bool.and_left_comm,Bool.and_comm,Bool.and_assoc]

/-- Resolve an entry once, keeping the rewritten labels as the author
wrote them where they are unambiguous. Optional selection uses the same
entry convention as the module interpreter. Inclusion of a signature or
positive rules requires the caller's explicit choice of application policy. -/
def installModule (lib : List (String × Module)) (doc : Document) (target : Option String := none)
    (policy : ApplicationPolicy := .nominal) :
    Except (Error ⊕ CoreReduction.Failure ⊕ Refusal) (LanguageDef strategies) := do
  let some file := doc.atTheory target | throw (.inl .noEntry)
  let l ← (elaborateAuthored lib file policy).mapError Sum.inl
  (install (atEntry l doc.strategies)).mapError Sum.inr

variable {policy : ApplicationPolicy}

theorem installModule_of_core {lib : List (String × Module)} {doc : Document} {target : Option String}
    {file : Module} {l : LanguageDef.Source} {c : CoreLanguageDef}
    (selected : doc.atTheory target = some file) (source : elaborateAuthored lib file policy = .ok l)
    (ok : l.toCore = .ok c) :
    installModule lib doc target policy = .ok (enrich c (localEntries c doc.strategies)) := by
  simp [installModule,selected,source,Except.mapError,bind,Except.bind,install_atEntry ok]

/-- A successful installation has exactly the selected base and local
catalogue. No control over a guest occurrence is inferred from a name. -/
theorem installModule_iff {lib : List (String × Module)} {doc : Document} {target : Option String}
    {d : LanguageDef strategies} :
    installModule lib doc target policy = .ok d ↔
    ∃ file l c, doc.atTheory target = some file ∧ elaborateAuthored lib file policy = .ok l ∧
      l.toCore = .ok c ∧ d = enrich c (localEntries c doc.strategies) := by
  constructor
  · intro h
    cases selected : doc.atTheory target with
    | none => simp [installModule,selected] at h
    | some file =>
      cases source : elaborateAuthored lib file policy with
      | error => simp [installModule,selected,source,Except.mapError,bind,Except.bind] at h
      | ok l =>
        have installed : install (atEntry l doc.strategies) = .ok d := by
          simp only [installModule,selected,source,Except.mapError,bind,Except.bind] at h
          cases u : install (atEntry l doc.strategies) <;> simp [u] at h
          exact congrArg Except.ok h
        have checked : l.toCore = .ok d.base := ((install_iff d _).mp installed).1
        exact ⟨file,l,d.base,rfl,source,checked,Except.ok.inj
          (installed.symm.trans (install_atEntry checked doc.strategies))⟩
  · rintro ⟨file,l,c,selected,source,ok,rfl⟩
    exact installModule_of_core selected source ok

/-- Name resolution commutes with the entire module installation. In
particular, changing an evaluator with the same spelling cannot turn a
missing search plan into a present one. -/
theorem lookup_module {lib : List (String × Module)} {doc : Document} {target : Option String}
    {file : Module} {l : LanguageDef.Source} {d : LanguageDef strategies}
    (selected : doc.atTheory target = some file) (source : elaborateAuthored lib file policy = .ok l)
    (ok : installModule lib doc target policy = .ok d) (r : StrategyRoles.Role) (key : String) :
    StrategyRoles.select d.base.language r (blocks d.extension) d.base.name key =
      StrategyRoles.select l r doc.strategies l.name key := by
  obtain ⟨f,s,c,sel,src,checked,rfl⟩ := installModule_iff.mp ok
  obtain rfl := Option.some.inj (sel.symm.trans selected)
  obtain rfl := Except.ok.inj (src.symm.trans source)
  exact lookup_atEntry checked doc.strategies r key

end Mettapedia.GSLT.Control.StrategyLayer
