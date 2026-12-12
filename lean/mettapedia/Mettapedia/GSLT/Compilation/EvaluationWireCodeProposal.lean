module

public import Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
public import Mettapedia.GSLT.Compilation.EvaluationWireInterchange

import all Mettapedia.GSLT.Compilation.EvaluationWireCodeReflection
import all Mettapedia.GSLT.Compilation.EvaluationWireInterchange
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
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

/-! # The named data witnesses of a reflected evaluator firing

An issued proposal reads the declaration at its recorded occurrence and
takes and remakes precisely its encoded data port. Its executable result
is determined for every write policy, including denial at that port.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere)
open EvaluationStoredEquation (Receipt Snapshot)
open private realize from Mettapedia.GSLT.Compilation.EvaluationWireInterchange
open RuleDispatch (detached)
abbrev E := Extensions.identity.{0,0,0,0} ground
variable {O : Type} [DecidableEq O]

def proposal (r : Receipt O) : RuleDispatch.Proposal E O () () :=
  ⟨PUnit.unit,(),(rawEvent r).selection,[],[]⟩

omit [DecidableEq O] in
theorem proposal_sites (r : Receipt O) :
    (proposal r).selection.read = [.site (r.declaration,[])] ∧
    (proposal r).selection.taken = [.site (r.subject,route r.path)] ∧
    (proposal r).selection.made = [.output (r.subject,route r.path)] := event_addresses r

theorem proposal_executes {m : Machine} {snap : Snapshot O m.language} {r : Receipt O} {w v : World O}
    {k : EquationStore Tree} (executes : Executes m snap r w v k) :
    let s := worldState w k
    let final := worldState v (k ++ additions r)
    RuleDispatch.Admitted ground anywhere none s (residual r) (proposal r) ∧
      ∀ can : Write O → Bool, RuleDispatch.issue? ground anywhere can s (residual r) (proposal r) =
        if can (physicalWrite r) then some final else none := by
  obtain ⟨_,ready,batch,_,info⟩ := executes
  have stable := Interchange.stable_of_admitted ground anywhere k (physicalStore w) (plan r).event ready.2
  refine ⟨⟨ready.1,(plan r).literals,ready.2,stable⟩,?_⟩
  intro can
  have stage_eq : stage can (physicalStore w) [physicalWrite r] = if can (physicalWrite r) then some (physicalStore v) else none := by
    cases right : can (physicalWrite r) with
    | false => simp [stage,right]
    | true =>
      change stage can (physicalStore w) [physicalWrite r] = some (physicalStore v)
      apply (batch_exact ..).mpr
      change Batch _ _ [physicalWrite r] _ at batch
      cases batch with
      | cons _ one rest => cases rest; exact .cons right one .nil
  let f := detached (residual r) (proposal r)
  have placement : placed (proposal r).selection.taken (residual r).outputs (proposal r).selection.made = true := (plan r).placement
  have writes : writes? (proposal r).selection (f.opened ground).produce = some [physicalWrite r] := (plan r).plan
  have told : f.information ground (expose anywhere (worldState w k)) = k ++ additions r := info
  unfold RuleDispatch.issue?
  simp only [placement,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((writes? (proposal r).selection (f.opened ground).produce).bind (fun es =>
    (stage can (physicalStore w) es).bind (fun st => some (Interchange.state () (f.information ground (expose anywhere (worldState w k))) st)))) = _
  rw [writes,Option.bind_some,stage_eq,told]
  cases can (physicalWrite r) <;> rfl

/-- All eligibility facts come from the live source. Both the exact
proposal and its permissions are retained at the reflected code address. -/
theorem named_history {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) {snap : Snapshot O m.language} {w : World O} {o : O} {s : Pattern} {r : Receipt O}
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ j, snap.occurrence j ≠ o)
    {i : Nat} (at_ : (issueAt m snap w o)[i]? = some r) (k : EquationStore Tree)
    (valid : ground.Models (a := ()) (b := ()) () k) :
    let rs := issueAt m snap w o
    let before := worldState w k
    ∃ after, Holds snap after ∧ (∀ q, after.sees q = if q = o then some (wire r.result) else w.sees q) ∧
      RuleDispatch.Admitted ground anywhere none before (residual r) (proposal r) ∧
      ∀ (readable : O → Bool) (can : Write O → Bool),
        let next := worldState after (k ++ additions r)
        (RuleDispatch.issue? ground anywhere can before (residual r) (proposal r) = if can (physicalWrite r) then some next else none) ∧
        (((FixedRuleReflection.root i,residual r) ∈ LiveRuleDispatch.entries RuleData.unit
          ((history rs readable can).repository before) ((history rs readable can).authority before) ((history rs readable can).sites before)) ∧
          RuleDispatch.issue? ground anywhere can before (residual r) (proposal r) = some next ↔
          readable r.declaration = true ∧ can (physicalWrite r) = true) := by
  obtain ⟨j,used⟩ := (issue_iff m ordinary fo env snap w o s r held data apart).mp (List.mem_of_getElem? at_)
  obtain ⟨after,executes,kept,_,views,_⟩ := realize ordinary fo used held data apart valid
  obtain ⟨admitted,publish⟩ := proposal_executes executes
  refine ⟨after,kept,views,admitted,?_⟩
  intro readable can
  refine ⟨publish can,?_⟩
  rw [publish can]
  have visible := entry_at_iff (issueAt m snap w o) readable can at_ (worldState w k)
  change (_ ∧ _) ↔ _
  have access : ((FixedRuleReflection.root i,residual r) ∈ LiveRuleDispatch.entries RuleData.unit
      ((history (issueAt m snap w o) readable can).repository (worldState w k)) ((history (issueAt m snap w o) readable can).authority (worldState w k))
      ((history (issueAt m snap w o) readable can).sites (worldState w k))) ↔ readable r.declaration = true := visible
  rw [access]
  cases can (physicalWrite r) <;> simp

#print axioms named_history
end Mettapedia.GSLT.Compilation.EvaluationWirePaths.CodeReflection

end
