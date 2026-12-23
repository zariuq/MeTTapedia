module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitRules

/-!
# The two recursive premises at an arbitrary open argument

The first step uses the full term stored in x. In the first receiving
phase both arguments of Pair refer to that one term. The second step
checks freshness under the caller containing x. Its result has no
new binding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

def initial (l : Leg) (u : Pattern) : Bindings := [("x",u),("y",atom l),("v",v)]
def params (l : Leg) (u : Pattern) := [v,u,atom l]

def single (l : Leg) (u : Pattern) : Call :=
  ⟨0,beginAt l u,.rule (leafIndex l) [("x",u)] [],endAt l u⟩

def apart (l : Leg) : Call :=
  let env : Bindings := [("y",atom l),("v",v)]
  Call.mk 0 (.apply "Check" [v,atom l]) (.rule 1 env [.base env]) Batch.done

def step (l : Leg) (u : Pattern) :=
  Witness.premiseStep (single l u).proof (endAt l u) [("x",u)] (initial l u)

def fast (l : Leg) (u : Pattern) :=
  Witness.premiseStep (apart l).proof Batch.done [] (initial l u)

def guards (l : Leg) (u : Pattern) := match l with
  | .source => [fast l u,.base (initial l u),.base (initial l u)]
  | .early => [fast l u,.base (initial l u)]
  | .late => [Witness.base (initial l u)]

def branch (l : Leg) (u : Pattern) : Call :=
  ⟨1,.apply (inputName l) (params l u),.rule (rootIndex l) (initial l u) (step l u :: guards l u),
    .apply (outputName l) (params l u)⟩

def box (l : Leg) (u : Pattern) := Batch.enclosed (branch l u)

def frame (l : Leg) := schematic.start (rule l)

variable (l : Leg) (u : Pattern)

theorem matched : schematic.matchLeft (rule l) (branch l u).start = [initial l u] := by
  cases l <;>
    change [[("x",liftBVars 0 0 u),_,_]] = _ <;>
    rw [liftBVars_zero] <;> rfl

theorem reduced : ruleReduct? (rule l) (initial l u) .schematic = some (branch l u).finish := by
  cases l <;>
    change some (Pattern.apply _ [v,liftBVars 0 0 u,_]) = _ <;>
    rw [liftBVars_zero] <;> rfl

theorem requested : schematic.request? (frame l) (initial l u) 0 (beginAt l (.fvar "x"))
    (initial l u) = some (beginAt l u) := by
  cases l with
  | source =>
    change some (beginAt .source (liftBVars 0 0 u)) = _
    rw [liftBVars_zero]
  | early =>
    change some (beginAt .early (liftBVars 0 0 u)) = _
    rw [liftBVars_zero]
  | late =>
    change some (beginAt .late (liftBVars 0 0 u)) = _
    rw [liftBVars_zero]

theorem outputs : schematic.outputs (frame l) 0 (endAt l (.fvar "x")) (endAt l u)
    (schematic.enter? (initial l u) (beginAt l (.fvar "x")) (initial l u)) = [[("x",u)]] := by
  cases l <;> change [[("x",liftBVars 0 0 u)]] = _ <;> rw [liftBVars_zero]

theorem resolved :
    schematic.resolve? (initial l u) (beginAt l (.fvar "x")) [("x",u)] (initial l u) =
      some (initial l u) := by
  have yes : Frame.agrees u u := Frame.agrees_iff.mpr rfl
  suffices mergeBindingsWith Frame.agrees (initial l u) [("x",u)] = some (initial l u) by
    cases l <;> exact this
  simp [mergeBindingsWith,initial,yes]

theorem step_seen :
    Native.one .rows (env l) entry.language (frame l) (initial l u) (leafPremise l) (step l u) =
      some ([.step (single l u)],initial l u) :=
  Batch.Uniform.observed (c := single l u) (by cases l <;> rfl)
    (requested l u) (outputs l u) (resolved l u)

theorem quick_seen : Native.one .rows (env l) entry.language (schematic.next (frame l))
    (initial l u) checkPremise (fast l u) = some ([.step (apart l)],initial l u) := by
  apply Batch.Uniform.observed (c := apart l) <;> cases l <;> rfl

theorem single_matched :
    schematic.matchLeft (leafRule l) (single l u).start = [[("x",u)]] := by
  cases l with
  | source | late => change [[("x",liftBVars 0 0 u)]] = _;rw [liftBVars_zero]
  | early =>
    have yes : Frame.agrees u u := Frame.agrees_iff.mpr rfl
    let bs : Bindings := [("x",liftBVars 0 0 u)]
    change ([bs].filterMap fun tail => mergeBindingsWith Frame.agrees bs tail) ++ [] = _
    simp [bs,liftBVars_zero,mergeBindingsWith,yes]

theorem single_reduced :
    ruleReduct? (leafRule l) [("x",u)] .schematic = some (single l u).finish := by
  cases l <;> change some (Pattern.apply _ [liftBVars 0 0 u]) = _ <;>
    rw [liftBVars_zero] <;> rfl

#print axioms step_seen
#print axioms quick_seen
#print axioms single_matched

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
