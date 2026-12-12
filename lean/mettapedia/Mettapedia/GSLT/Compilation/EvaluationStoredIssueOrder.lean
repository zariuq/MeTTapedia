module

public import Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
import all Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
public import Mettapedia.GSLT.Control.EvaluationMachineQueries

/-! # The ordered successor list at a held stored evaluator root

Projection retains the author’s rule order and the full output sequence of
each individual match. Equal results remain present at their original list
positions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Control.AuthoredEvaluation (Machine sourceNext attempt)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (World)
open EvaluationStoredEquation (Snapshot Receipt issue issueOne designated designated_iff attempts_exact data_guard record)
open private alive data_projection from Mettapedia.GSLT.Compilation.EvaluationWireDeclarations

private theorem indices (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros; simp

/-- Reading a held world at a live data root produces exactly the ordered
source successor list, across all declaration and matching occurrences. -/
theorem ordered_issues {O : Type} [DecidableEq O] (m : Machine) (ordinary : OrdinarySource m.language)
    (fo : FirstOrderRows m.language) (env : Engine.RelationEnv) (snap : Snapshot O m.language)
    (w : World O) (o : O) (s : Pattern) (holds : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) :
    (issueAt m snap w o).map Receipt.result = sourceNext env m.language m.spec s := by
  let st := sourceStore snap w
  have guard_ := data_guard (snap := snap) (st := st) (alive data) (data_projection snap w data apart) apart
  have held := holds_projection snap w holds fo
  have reads (i : Fin m.language.rewrites.length) : designated snap st i =
      some (m.language.rewrites[i].left,m.language.rewrites[i].right) :=
    (designated_iff snap st i _ _).mpr ⟨(held i).1,(held i).2,rfl⟩
  simp only [issueAt,data,Option.bind_some,wire_roundtrip,issue,List.map_flatMap,sourceNext]
  cases decomp : m.spec.declaration.decompose () s with
  | value _ | blocked _ =>
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    change (issueOne m snap st o s i).map Receipt.result = []
    rw [issueOne,ite_eq_left guard_,decomp]
    rfl
  | @redex k ctx red =>
    let plug : Pattern → Pattern := fun t => ctx.plug t
    change _ = (((List.range m.language.rewrites.length).flatMap (attempt env m.language red.1)).map Prod.snd).map plug
    rw [←indices,List.flatMap_map,List.map_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    change (issueOne m snap st o s i).map Receipt.result = ((attempt env m.language red.1 i).map Prod.snd).map plug
    rw [issueOne,ite_eq_left guard_,decomp,reads,attempts_exact ordinary fo env]
    simp only [List.map_map,Function.comp_def,record,plug]
    exact (List.map_map (f := @Prod.snd Match.Bindings Pattern) (g := plug)).symm

#print axioms ordered_issues
end Mettapedia.GSLT.Compilation.EvaluationWirePaths
