module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchRoutes
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Typed replay of the batch commitments

Each recording starts with the binding rule, then the batch rule and
the three ordered calls, retaining repeated visits. Body asks for two
implicit sorts, both T. Every occurrence is checked against the
installation selected from the source text.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Engine (RelationEnv)
open AuthoredCompilation (Declaration replayAt)
open RuleObservations (positions)

def judge : ContextualReduction.Judgment := ⟨.empty,[],.base "T",.base "T"⟩

def tickets (d : Declaration) (c : Call) : List (ModuleReplay.Offer d.installation.receiver) :=
  let u := (ParametricImports.ordinarySort (ParametricDecode.heads
    d.installation.receiver.source.families) (.base "T")).toOption.toList
  (positions c.proof).map fun i => {position := i, supplied := if i = 0 then u ++ u else []}

def replayAtRoot (env : RelationEnv) (c : Call) (d : Declaration) :=
  replayAt env judge c.start c.proof c.finish d (tickets d c) 0

def Observed (env : RelationEnv) (c : Call) (d : Declaration) :=
  AuthoredFormation.Observed env judge.free judge.ambient judge.input judge.output
    c.start c.proof c.finish d.installation (tickets d c)

theorem replay_sound {env : RelationEnv} {c : Call} {d : Declaration}
    (ok : replayAtRoot env c d) : Observed env c d :=
  ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ ok

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem typed_source : replayAtRoot source trial input.entry := by
  apply Option.some.inj
  rw [← Option.map_some (f := replayAtRoot source trial),← source_eq]
  kernel_reflexivity

theorem typed_phase (leg : Phase) : replayAtRoot target (phased leg) output.entry := by
  apply Option.some.inj
  rw [← Option.map_some (f := replayAtRoot target (phased leg)),← target_eq]
  cases leg <;> kernel_reflexivity

end

theorem site_sequence (d : Declaration) (c : Call) :
    (tickets d c).map (·.position) = positions c.proof := by
  simp [tickets,List.map_map,Function.comp_def]

theorem visits (leg : Phase) :
    (tickets input.entry trial).map (·.position) = [0,3,2,2,2] ∧
    (tickets output.entry (phased leg)).map (·.position) =
      [0,index leg 3,index leg 2,index leg 2,index leg 2] := by
  rw [site_sequence,site_sequence,phased,Plan.send,Native.positions_map]
  exact ⟨rfl,rfl⟩

theorem recorded :
    Observed source trial input.entry ∧
    Observed target (phased .direct) output.entry ∧
    Observed target (phased .front) output.entry ∧
    Observed target (phased .back) output.entry :=
  ⟨replay_sound typed_source,replay_sound (typed_phase _),
    replay_sound (typed_phase _),replay_sound (typed_phase _)⟩

theorem intermediate_typed :
    HasType output.definition .empty [] (grouped "Box" (.apply "Pending" [vec [a,sealedA,a]]))
      (.base "T") := by
  have p := (AuthoredFormation.forget _ _ _ _ _ _ _ _ recorded.2.2.1).2.2.2
  rw [boundary.2.2.2.2.1] at p
  exact p

#print axioms recorded
#print axioms visits
#print axioms intermediate_typed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
