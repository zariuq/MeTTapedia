module

public import Mettapedia.GSLT.Compilation.EvaluationLocalInference
import all Mettapedia.GSLT.Compilation.EvaluationLocalInference
public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows
import all Mettapedia.GSLT.LanguageDef.LogicExtension

/-! # Characterizing the public reader by individual rule occurrences

For a premise-free, equation-free represented table, each rule can obtain
its sort context and checked binding from one fixed grammar. Successful
results retain the entire ordered table. An unsuccessful row suffices to
refuse the whole entry, regardless of its position.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace Reader
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open LanguageDef.ModuleSource
open private no_queries reads_of_views from Mettapedia.GSLT.Compilation.EvaluationLocalInference
open Mettapedia.GSLT.LanguageDef.LogicExtension.LogicProgram (premiseRelationsAdmitted)

private theorem toOption_mapM {α β ε : Type} (f : α → Except ε β) (xs : List α) :
    (xs.mapM f).toOption = xs.mapM (fun x => (f x).toOption) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,←ih]
    cases f x <;> cases xs.mapM f <;> rfl

private theorem bind_mapM {α β γ : Type} (f : α → Option β) (g : β → Option γ) (xs : List α) :
    (xs.mapM f).bind (List.mapM g) = xs.mapM (fun x => (f x).bind g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,←ih]
    cases f x with
    | none => rfl
    | some y =>
      cases xs.mapM f <;> cases eq : g y <;> simp_all [bind,Option.bind,List.mapM_cons,pure]

private theorem other_table (l : LanguageDef.Source) (es : List Equation) (rs : List RewriteRule) (r : RewriteRule) :
    CheckedBindingRead.rewrite [] (canonicalGrammar (withRows l es rs)) r =
      CheckedBindingRead.rewrite [] (canonicalGrammar l) r := by
  have named : CheckedBindingRead.namedRow .rewrite [] (canonicalGrammar (withRows l es rs)) r =
      CheckedBindingRead.namedRow .rewrite [] (canonicalGrammar l) r := by
    simp only [CheckedBindingRead.named_rewrite_empty]
    exact congrFun (readRewrite_withRows (canonicalGrammar l) es rs) r
  have check (q : RewriteRule) (d) : CheckedBindingRead.valid (canonicalGrammar (withRows l es rs)) q d =
      CheckedBindingRead.valid (canonicalGrammar l) q d := rfl
  simp only [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,named,check]

def readRule? (l : LanguageDef.Source) (r : RewriteRule) : Option RewriteRule := do
  let typed ← (inferRuleSort l [] r).toOption
  (CheckedBindingRead.rewrite [] (canonicalGrammar l) typed).toOption

private theorem infer_quiet (l : LanguageDef.Source) (empty : l.equations = [])
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    CheckedViews.inferOutput l =
      ((l.rewrites.mapM (inferRuleSort l [])).toOption.bind (fun rs =>
        (rs.mapM (CheckedBindingRead.rewrite [] (canonicalGrammar l))).toOption)).map (fun rs => ({l with «rewrites» := rs},[])) := by
  have eqs : inferEquationSorts l [] = .ok l := by
    have same : {l with «equations» := []} = l := by rw [←empty]
    simp only [inferEquationSorts,empty,List.mapM_nil,bind,Except.bind,pure,Except.pure,same]
  cases result : l.rewrites.mapM (inferRuleSort l []) with
  | error e => simp [CheckedViews.inferOutput,inferSorts,no_queries l empty quiet,eqs,inferRuleSorts,result,bind,Except.bind,Except.toOption]
  | ok rs =>
    let sorted := {l with «rewrites» := rs}
    have fixed : inferRuleSorts l [] = .ok sorted := by simp [inferRuleSorts,result,sorted,bind,Except.bind,pure,Except.pure]
    have unchanged : ∀ q ∈ rs, q.premises = [] := by
      intro q mem
      obtain ⟨r,inList,hit⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ result q mem
      unfold inferRuleSort at hit
      split at hit <;> cases hit
      exact quiet r inList
    have scan : sorted.rewrites.all (fun r => premiseRelationsAdmitted [] r.premises) = true :=
      List.all_eq_true.mpr (fun r mem => by simp [unchanged r mem,premiseRelationsAdmitted])
    have good : LanguageDef.LogicExtension.LogicProgram.AdmissibleFor [] sorted = true := by
      have none : sorted.equations = [] := empty
      simp [LanguageDef.LogicExtension.LogicProgram.AdmissibleFor,none,scan,LanguageDef.LogicExtension.LogicProgram.relationKeys,
        LanguageDef.LogicExtension.LogicProgram.relationDeclarations,LanguageDef.LogicExtension.LogicProgram.clauses]
    have ready : inferSorts l = .ok ⟨sorted,⟨[],good⟩⟩ := by
      simp [inferSorts,no_queries l empty quiet,eqs,fixed,good]
    have same : CheckedBindingRead.rewrite [] (canonicalGrammar sorted) = CheckedBindingRead.rewrite [] (canonicalGrammar l) :=
      funext (other_table l l.equations rs)
    rw [CheckedViews.inferOutput,ready]
    change (CheckedBindingRead.install [] sorted).toOption.map (·,[]) =
      ((rs.mapM (CheckedBindingRead.rewrite [] (canonicalGrammar l))).toOption).map _
    unfold CheckedBindingRead.install
    dsimp only
    rw [same]
    change ((do
      let out ← rs.mapM (CheckedBindingRead.rewrite [] (canonicalGrammar l))
      let es ← l.equations.mapM (CheckedBindingRead.equation [] (canonicalGrammar sorted))
      pure {l with «rewrites» := out,«equations» := es}) : Except Failure LanguageDef.Source).toOption.map (·,[]) = _
    rw [empty]
    cases rs.mapM (CheckedBindingRead.rewrite [] (canonicalGrammar l)) <;> simp [bind,Except.bind,Except.toOption,pure,Except.pure]

/-- Admission and ordered outputs, including duplicate rules. `readRule?`
first infers the context, then reads the actual binding at that context. -/
theorem table_exact (l : LanguageDef.Source) (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    CheckedViews.inferOutput l =
      (l.rewrites.mapM (readRule? l)).map (fun rs => ({l with «rewrites» := rs},[])) := by
  rw [infer_quiet l empty quiet,toOption_mapM]
  simp_rw [toOption_mapM]
  rw [bind_mapM]
  rfl

theorem readRule?_withRows (l : LanguageDef.Source) (es : List Equation) (rs : List RewriteRule) (r : RewriteRule) :
    readRule? (withRows l es rs) r = readRule? l r := by
  simp only [readRule?,inferRuleSort,inferRuleTypeContext_withRows]
  exact congrArg (fun f => ((inferRuleSort l [] r).toOption.bind (fun q => (f q).toOption)))
    (funext (other_table l es rs))

theorem all_read {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have both : ((x :: xs).mapM f).isSome = ((f x).isSome && (xs.mapM f).isSome) := by
      rw [List.mapM_cons]
      cases a : f x <;> cases xs.mapM f <;> simp [bind,Option.bind,pure]
    rw [both]
    simp [ih]

/-- At each input position both stages read their own rule. An accepted
module has the checked row at that same position in its final program. -/
theorem public_table {src : Module} {l : LanguageDef.Source} (stage : withEntry [] src CheckedViews.rows = .ok l)
    (resolved : ContextualApplications.language l = .ok l)
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    ((ModuleProgram.read [] src).toOption.map (fun entry => (entry.language,entry.signatures))) =
      (l.rewrites.mapM (readRule? l)).map (fun rs => ({l with «rewrites» := rs},[])) := by
  have views : (ModuleProgram.read [] src).toOption.map (fun e => (e.language,e.signatures)) = CheckedViews.views [] src := by
    unfold CheckedViews.views
    rw [←ModuleProgram.read_total [] src]
    cases ModuleProgram.read [] src <;> rfl
  rw [views,CheckedViews.stages,stage,Except.toOption,Option.bind_some,CheckedViews.ordinary resolved]
  exact table_exact l empty quiet

theorem public_admits {src : Module} {l : LanguageDef.Source} (stage : withEntry [] src CheckedViews.rows = .ok l)
    (resolved : ContextualApplications.language l = .ok l)
    (empty : l.equations = []) (quiet : ∀ r ∈ l.rewrites, r.premises = []) :
    (ModuleProgram.read [] src).toOption.isSome ↔ ∀ r ∈ l.rewrites, (readRule? l r).isSome := by
  have agree := congrArg Option.isSome (public_table stage resolved empty quiet)
  simp only [Option.isSome_map] at agree
  exact agree ▸ all_read ..

end Reader
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
