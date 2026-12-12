module

public import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
public import Mettapedia.GSLT.Compilation.EvaluationStoredIssueOrder
public import Mettapedia.GSLT.Compilation.EvaluationRuleWithdrawal

import all Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
import all Mettapedia.GSLT.Compilation.EvaluationStoredIssueOrder
import all Mettapedia.GSLT.Compilation.EvaluationRuleWithdrawal
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # The source successor list recovered from the reflected code catalogue -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Control.AuthoredEvaluation (Machine sourceNext)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open EvaluationStoredEquation (Receipt Snapshot)
open FixedRuleReflection (root)

private theorem positions {A : Type} (xs : List A) : (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons_some (by rfl)]
    simpa only [List.filterMap_map,Function.comp_def,List.getElem?_cons_succ,List.cons.injEq,true_and] using ih

/-- Look up the source outcome of every selected code position, in order.
The catalogue contains exactly the grants on source declaration occurrences. -/
theorem catalogue_observation {O X : Type} (observe : Receipt O → X) (rs : List (Receipt O)) (readable : O → Bool) (can : Write O → Bool)
    (s : RuleHistory.Data Unit O) :
    let ctx := history rs readable can
    let es := LiveRuleDispatch.entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s)
    es.filterMap (fun q => rs[q.1.1]?.map observe) =
      (rs.filter (fun r => readable r.declaration)).map observe := by
  dsimp only
  rw [entries_exact rs readable can s]
  let project := fun i : Nat => (rs[i]?.filter (fun r => readable r.declaration)).map observe
  have indexed : ((List.range rs.length).filterMap fun i =>
      (rs[i]?.filter (fun r => readable r.declaration)).map (fun r => (root i,residual r))).filterMap
        (fun q => rs[q.1.1]?.map observe) = (List.range rs.length).filterMap project := by
    rw [List.filterMap_filterMap]
    apply congrArg (fun f => (List.range rs.length).filterMap f)
    funext i
    cases h : rs[i]? with
    | none => simp [project,h]
    | some r => cases grant : readable r.declaration <;> simp [root,project,h,grant,Option.filter]
  rw [indexed]
  conv_rhs => rw [←positions rs]
  rw [List.filter_filterMap,List.map_filterMap]

/-- With every source occurrence permitted, reading the reflected code
positions recovers the ordered source successor list with its multiplicity. -/
theorem reflected_next {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language)
    (w : World O) (o : O) (s : Pattern) (held : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) (can : Write O → Bool) (k) :
    let rs := issueAt m snap w o
    let ctx := history rs (fun _ => true) can
    let before := worldState w k
    (LiveRuleDispatch.entries ctx.frames (ctx.repository before) (ctx.authority before) (ctx.sites before)).filterMap
      (fun q => rs[q.1.1]?.map Receipt.result) = sourceNext env m.language m.spec s := by
  exact (catalogue_observation Receipt.result ..).trans (by simpa using ordered_issues m ordinary fo env snap w o s held data apart)

/-- Withdrawing code roots leaves the original bank usable precisely by
discarding the corresponding source permissions. Looking up its surviving
positions reproduces complete newly issued receipts, including their
source ordinals, binding environments and data paths. -/
theorem withdrawal_receipts {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language)
    (w : World O) (gone : Finset O) (o : O) (alive : o ∉ gone) (can : Write O → Bool) (k) :
    let rs := issueAt m snap w o
    let ctx := history rs (fun a => decide (a ∉ gone)) can
    let now := worldState (withdraw w gone) k
    (LiveRuleDispatch.entries ctx.frames (ctx.repository now) (ctx.authority now) (ctx.sites now)).filterMap
      (fun q => rs[q.1.1]?) = issueAt m snap (withdraw w gone) o := by
  dsimp only
  rw [withdrawal_word snap w gone o alive]
  simpa only [Option.map_id_fun,List.map_id_fun,id_eq] using
    catalogue_observation id (issueAt m snap w o) (fun a => decide (a ∉ gone)) can (worldState (withdraw w gone) k)

#print axioms withdrawal_receipts
#print axioms reflected_next
end Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection

end
