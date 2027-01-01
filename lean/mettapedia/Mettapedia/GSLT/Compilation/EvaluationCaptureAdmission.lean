module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
-- Kernel evaluation in this file needs these upstream bodies (found by the hidden-body walk).
import all Init.Data.Iterators.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.WFExtrinsicFix
-- decide_cbv of String.startsWith reaches memcmpSlice/memcmpStr
import all Init.Data.String.Pattern.Basic
-- decide_cbv of numeric-literal reading reaches String.Slice.copy/foldl
import all Init.Data.String.Basic
import all Init.Data.String.Iterate
-- decide_cbv compares Except results through the derived DecidableEq Except instance
import all Batteries.Data.Except

/-! # Kernel admission of the public beta program in both evaluation orders -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.CaptureControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource
open Control.AuthoredEvaluation (Machine Spec deriveModule deriveModule_iff)
open Control.AuthoredEvaluation.Examples (CallByValue.module cbv cbn)
open EvaluationAuthoredScopedRule (effective)
open scoped LanguageDef.ModuleSource.ComputedViews

private def parsed : LanguageDef.Source := module_language_view% ((withEntry [] CallByValue.module CheckedViews.rows).toOption)
private def source : LanguageDef.Source := module_language_view% ((CheckedViews.readOutput parsed).map Prod.fst)
private def annotated : LanguageDef.Source := module_language_view% (some (effective source))
set_option maxHeartbeats 1500000 in
private theorem read_rows : (withEntry [] CallByValue.module CheckedViews.rows).toOption = some parsed := by decide_cbv
set_option maxHeartbeats 1500000 in
private theorem sorted_rows : CheckedViews.readOutput parsed = some (source,[]) := by decide_cbv
set_option maxHeartbeats 1500000 in
private theorem explicit : effective source = annotated := by decide_cbv

private theorem from_text : elaborate [] CallByValue.module .nominal = .ok source := by
  have observed := (CheckedViews.of_rows read_rows sorted_rows).1
  cases h : elaborate [] CallByValue.module .nominal with
  | error err => rw [h] at observed; contradiction
  | ok l => rw [h] at observed; exact congrArg Except.ok (Option.some.inj observed)

private def spec (bv : Bool) : Spec := ⟨["Lam","Ok"],[⟨"App",if bv then [0,1] else [0]⟩]⟩
private def machine (bv : Bool) : Machine := ⟨source,spec bv,by
  constructor
  · decide_cbv
  · apply (Control.AuthoredEvaluation.issues_iff ..).mp
    cases bv <;> decide_cbv
  · decide_cbv
  · intro r hr item used
    have quiet : source.rewrites.all (fun r => r.premises.isEmpty) = true := by decide_cbv
    have empty := List.isEmpty_iff.mp (List.all_eq_true.mp quiet r hr)
    rw [empty] at used; contradiction⟩

private theorem derived (bv : Bool) : deriveModule [] CallByValue.module (if bv then cbv else cbn) = .ok (machine bv) := by
  apply (deriveModule_iff ..).mpr
  refine ⟨from_text,(Control.AuthoredEvaluation.read_iff ..).mp ?_⟩
  cases bv <;> decide_cbv

private def search (bv : Bool) : Control.AuthoredEvaluation.RecursiveSearch.Search :=
  { language := source
    spec := spec bv
    allowed := { valid := (machine bv).admitted.valid, strategy := (machine bv).admitted.strategy,
                 equationFree := (machine bv).admitted.equationFree } }

private theorem readSearch (bv : Bool) :
    Control.AuthoredEvaluation.RecursiveSearch.readModule [] CallByValue.module (if bv then cbv else cbn) .nominal = .ok (search bv) :=
  (Control.AuthoredEvaluation.RecursiveSearch.read_iff ..).mpr ((deriveModule_iff ..).mp (derived bv))

private def CapturesOnly (l : LanguageDef.Source) := ∃ rs : List (Row l),
  buildRows l = .ok rs ∧ rs.map (fun row => row.plan.route) = [.captureSubstitution]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem classified :
    ((buildRows annotated).toOption.map (fun rs => rs.map (fun row => row.plan.route))) = some [.captureSubstitution] := by
  decide +kernel

/-- Both authored evaluation orders produce an actual machine with exactly
one row, certified to use captured substitution. -/
theorem beta_table (bv : Bool) :
    ∃ p, compile [] CallByValue.module (if bv then cbv else cbn) = .ok p ∧
      p.rows.map (fun row => row.plan.route) = [.captureSubstitution] := by
  have original : CapturesOnly annotated := by
    have yes := classified
    cases h : buildRows annotated with
    | error why => simp [h,Except.toOption] at yes
    | ok rs => exact ⟨rs,h,by simpa [h,Except.toOption] using yes⟩
  have tables : CapturesOnly (effective (machine bv).language) := (congrArg CapturesOnly explicit).mpr original
  obtain ⟨rows,built,routes⟩ := tables
  let p : Compiled := ⟨search bv,rows,built⟩
  refine ⟨p,?_,routes⟩
  unfold compile
  simp only [compileSearch,readSearch,Except.mapError,bind,Except.bind]
  split <;> rename_i eq
  · cases built.symm.trans eq
  · cases eq.symm.trans built; rfl

#print axioms beta_table
end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.CaptureControls
