module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedQueryControls
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedStutter
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedQueryControls
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedStutter
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
-- decide_cbv reads the control text with the PLeaTTa reader (String.startsWith, drop, splitOn, ...)
-- and compares Except results; these upstream bodies are not exposed
import all Batteries.Data.Except
import all Init.Data.String.Basic
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-! # Kernel admission of the authored branching evaluator -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.QueryControls
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.ModuleSource
open Control.AuthoredEvaluation (Machine Spec deriveModule derive_iff deriveModule_iff)
open scoped LanguageDef.ModuleSource.ComputedViews

protected def publicLib : ModuleProgram.Library := [("ConstructedUse.module",TextControls.ConstructedUse.module)]
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.QueryControls (publicLib)
protected def control := "(evaluation (values \"Nu\" \"Result\"))"
private def spec : Spec := ⟨["Nu","Result"],[]⟩

private def sourceRows : LanguageDef.Source := module_language_view% ((withEntry publicLib CompetingScopes.module CheckedViews.rows).toOption)
private def source : LanguageDef.Source := module_language_view% ((CheckedViews.readOutput sourceRows).map Prod.fst)
private def annotated : LanguageDef.Source := module_language_view% (some (effective source))

set_option maxHeartbeats 1500000 in
private theorem read_rows : (withEntry publicLib CompetingScopes.module CheckedViews.rows).toOption = some sourceRows := by decide_cbv
set_option maxHeartbeats 1500000 in
private theorem sorting : CheckedViews.readOutput sourceRows = some (source,[]) := by decide_cbv
set_option maxHeartbeats 1500000 in
private theorem explicit : effective source = annotated := by decide_cbv

private theorem from_text : elaborate publicLib CompetingScopes.module .nominal = .ok source := by
  have observed := (CheckedViews.of_rows read_rows sorting).1
  cases h : elaborate publicLib CompetingScopes.module .nominal with
  | error err => rw [h] at observed; contradiction
  | ok l => rw [h] at observed; exact congrArg Except.ok (Option.some.inj observed)

private def machine : Machine := ⟨source,spec,by
  constructor
  · decide_cbv
  · apply (Control.AuthoredEvaluation.issues_iff ..).mp; decide_cbv
  · decide_cbv
  · intro r hr item used
    have quiet : source.rewrites.all (fun r => r.premises.isEmpty) = true := by decide_cbv
    have empty := List.isEmpty_iff.mp (List.all_eq_true.mp quiet r hr)
    rw [empty] at used; contradiction⟩

private theorem derived : deriveModule publicLib CompetingScopes.module QueryControls.control = .ok machine := by
  apply (deriveModule_iff ..).mpr
  exact ⟨from_text, (Control.AuthoredEvaluation.read_iff ..).mp (by decide_cbv)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem builds : (buildRows annotated).toOption.isSome = true := by decide +kernel

private def OrderedBuild (l : LanguageDef.Source) :=
  ∃ qs : List (Row l), buildRows l = .ok qs ∧ qs.map (·.ordinal.val) = [0,1,2]

/-- This public source admits all its alternatives, including the implicit
capture self-loop. The statement exposes its actual rule ordinals. -/
theorem public_table : ∃ p, compile publicLib CompetingScopes.module QueryControls.control = .ok p ∧ p.rows.map (·.ordinal.val) = [0,1,2] := by
  obtain ⟨rs,h⟩ := Option.isSome_iff_exists.mp builds
  have ok : buildRows annotated = .ok rs := by
    cases t : buildRows annotated with
    | error err => simp [t,Except.toOption] at h
    | ok rows => exact congrArg Except.ok (Option.some.inj (by simpa only [t,Except.toOption] using h : some rows = some rs))
  have keys := congrArg (List.map Prod.fst) (inventory ok)
  have order : ((List.finRange annotated.rewrites.length).flatMap (fun j =>
      (Uniform.WellFormedCheck.ruleSorts annotated (annotated.rewrites.get j)).map (fun t => (j.val,t)))).map Prod.fst = [0,1,2] := by decide_cbv
  have there : OrderedBuild annotated := ⟨rs,ok,by
    simpa only [List.map_map,Function.comp_def,Row.key] using keys.trans order⟩
  have ready : OrderedBuild (effective machine.language) := (congrArg OrderedBuild explicit).mpr there
  obtain ⟨qs,built,word⟩ := ready
  let p : Compiled := ⟨machine,qs,built⟩
  refine ⟨p,?_,word⟩
  unfold compile
  simp only [derived,Except.mapError,bind,Except.bind]
  split <;> rename_i eq
  · cases eq.symm.trans built
  · cases Except.ok.inj (eq.symm.trans built); rfl

theorem public_source : ∃ m, deriveModule publicLib CompetingScopes.module QueryControls.control = .ok m ∧ Covered (effective m.language) :=
  (public_coverage publicLib CompetingScopes.module QueryControls.control .nominal).mp (by obtain ⟨p,h,_⟩ := public_table; exact ⟨p,h⟩)

#print axioms public_table
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.QueryControls
