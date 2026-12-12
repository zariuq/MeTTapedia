module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolution
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolution
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls
import all Mettapedia.Logic.LP.RuntimeListCompletion
import all Mettapedia.Logic.Prolog.ReachedQuery
import all Mettapedia.Logic.Prolog.RuntimeControl
import all Mettapedia.Logic.Prolog.ReaderSource
import all Mettapedia.Logic.Prolog.RuntimeClauseDecode
import all Mettapedia.Logic.Prolog.SourceTermOrder
import all Mettapedia.Logic.LP.RuntimeMaterialize
import all Mettapedia.Logic.LP.RuntimeTermHash
import all Mettapedia.Logic.Prolog.ReaderTerm
import all Mettapedia.Logic.LP.TotalUnificationStructural
import all Mettapedia.Logic.LP.RuntimeFiniteReadback
import all Mettapedia.Tools.ExposedRepr
import all Mettapedia.Languages.MeTTa.SubstitutionAlgebra
import all Mettapedia.Tools.KernelReflexivity
import all Mettapedia.Logic.LP.VariantMatching
import all Mettapedia.Languages.MeTTa.PeTTa.IndependentTypeOutput
import all Mettapedia.Logic.LP.TermEquality
import all Mettapedia.Languages.MeTTa.OSLFCore.Atom
import all Mettapedia.Logic.LP.UnificationComplete
import all Mettapedia.Logic.LP.Matching
import all Mathlib.Data.List.Sort
import all Mathlib.Data.Nat.Pairing
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Finset.Empty
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Finset.Sort
import all Mathlib.Data.Finset.Card
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Fintype.Fin
@[expose] public section

/-! Reached source goals through actual selection, construction, and invocation. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceSignature (atom var compound call predicate)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open MainlineGraphReduce (Invocation move)
open MainlineGraphReduceControls (encoding callable memory variableCell cons)
open MainlineGraphSourceControls
  (Outcome Stop Value request controlInvocation sourceWorld collect passive fact aliasedProgram endsOn)

def headVar : SourceSignature.Term := var "Function" 0
def argsVar : SourceSignature.Term := var "Args" 1
def outVar : SourceSignature.Term := var "Out" 2
def goalVar : SourceSignature.Term := var "Goal" 3

def hook (body : SourceSignature.Goal) : SourceSignature.Clause :=
  ⟨predicate "metta_memoized_dispatch_call" [headVar, argsVar, outVar, goalVar], body, .ordinary, none⟩

def defaultHook : SourceSignature.Clause := hook .fail

def run (program : SourceSignature.Program) (entered : Invocation Sigma) (fuel : Nat := 160) : Outcome :=
  let world := sourceWorld program entered.memory
  match MainlineGraphResolution.openResolved world entered rfl with
  | .error _ => ⟨.fault .outsideProfile, .closed ⟨world, world.memory.heap.size⟩⟩
  | .ok session => collect fuel entered session passive false false

def reachedP (shared : Bool) : Invocation Sigma :=
  ⟨2, "p", (request shared).memory, [1], 4⟩

def fallback_calls_a_control_goal_through_the_decoder : Bool :=
    let observed := (run [defaultHook] controlInvocation).observed
    decide (observed.answers = [.symbol "true"] ∧ observed.terminalFault.isNone = true)
#guard fallback_calls_a_control_goal_through_the_decoder

def fallback_preserves_aliased_operands_and_discards_its_local_goal_cells : Bool :=
    let entered := reachedP true
    let output := run (defaultHook :: aliasedProgram) entered
    decide (output.observed.answers = [.symbol "c", .symbol "c"] ∧
      output.observed.terminalFault.isNone = true ∧ endsOn output entered.memory = true)
#guard fallback_preserves_aliased_operands_and_discards_its_local_goal_cells

def ordinary : SourceSignature.Clause := fact (atom "a") (atom "ordinary")
def mark (text : String) : SourceSignature.Goal := call "format" [atom text, .const .nil]

def declineAfterOutput : SourceSignature.Clause := hook (.conj (mark "declined hook") .fail)
def choose (goal : SourceSignature.Term) : SourceSignature.Clause := hook (.unify goalVar goal)

def completed_hook_failure_reaches_the_original_predicate : Bool :=
    let observed := (run [defaultHook, declineAfterOutput, ordinary] (reachedP false)).observed
    decide (observed.answers = [.symbol "ordinary"] ∧ observed.effects = ["declined hook"] ∧
      observed.terminalFault.isNone = true)
#guard completed_hook_failure_reaches_the_original_predicate

def lateHook : SourceSignature.Clause :=
  hook (.conj (mark "unreachable hook") (.unify goalVar (compound "p" [atom "a", outVar])))

def first_hook_success_commits_even_when_its_goal_fails : Bool :=
    let observed := (run [defaultHook, choose (atom "fail"), lateHook, ordinary] (reachedP false)).observed
    decide (observed.answers = [] ∧ observed.effects = [] ∧ observed.terminalFault.isNone = true)
#guard first_hook_success_commits_even_when_its_goal_fails

def raisedByHook : SourceSignature.Clause :=
  hook (.conj (mark "selecting") (.throw (atom "selection_error")))

def raisedByInvocation : SourceSignature.Clause :=
  ⟨predicate "raising_goal" [], .conj (mark "invoking") (.throw (atom "body_error")), .ordinary, none⟩

def selection_raise_is_outside_the_invocation_catcher : Bool :=
    let observed := (run [defaultHook, raisedByHook, ordinary] (reachedP false)).observed
    decide (observed.answers = [] ∧ observed.effects = ["selecting"] ∧ observed.terminalFault = some .languageRaise)
#guard selection_raise_is_outside_the_invocation_catcher

def a_selected_goal_raise_is_caught_without_falling_back : Bool :=
    let observed :=
      (run [defaultHook, choose (atom "raising_goal"), raisedByInvocation, ordinary] (reachedP false)).observed
    decide (observed.answers = [] ∧ observed.effects = ["invoking"] ∧ observed.terminalFault.isNone = true)
#guard a_selected_goal_raise_is_caught_without_falling_back

def arityVar : SourceSignature.Term := var "Arity" 4

/-- This is the arity-enabled source hook. The chosen cache entry in the
control below is a separate predicate, not a cache implementation claim. -/
def arityHook : SourceSignature.Clause :=
  hook (.conj (call "length" [argsVar, arityVar])
    (.conj (call "memoization_enabled_for_call" [headVar, arityVar])
      (.unify goalVar (compound "cache_call" [headVar, argsVar, outVar]))))

def enabledForCall : SourceSignature.Clause :=
  ⟨predicate "memoization_enabled_for_call" [headVar, arityVar],
    .disj (call "memo_enabled" [headVar]) (call "memo_enabled" [headVar, arityVar]), .ordinary, none⟩

def enabledOne : SourceSignature.Clause :=
  ⟨predicate "memo_enabled" [atom "p", SourceSignature.integer 1], .succeed, .ordinary, none⟩

def cacheReply : SourceSignature.Clause :=
  ⟨predicate "cache_call" [atom "p", SourceSignature.list [atom "a"], atom "chosen"],
    .succeed, .ordinary, none⟩

def knownPrefix : MainlineReachedLength.OpenCall Sigma :=
  ⟨"p", ⟨memory #[.const (.atom "p"), .const (.atom "a"), variableCell "Tail" 0,
    cons 1 2, variableCell "Output" 1], [1], 2, .at 0 ⟨"Tail", 0⟩, rfl⟩, 3⟩

def reachedPrefix : Option (Invocation Sigma) :=
  match move (Fault := Empty) encoding (fun _ name => callable (name == "p") [1])
    (fun scope _ slot => .at (scope + 1) ⟨"_", slot⟩) ⟨[.lengthChoice knownPrefix 4 0], 0⟩ with
  | .invoke entered _ => some entered
  | _ => none

def arityObservation : Option (List Value × Bool × Bool) := do
  let entered ← reachedPrefix
  let observed := (run [defaultHook, arityHook, enabledForCall, enabledOne, cacheReply, ordinary] entered).observed
  return (observed.answers, observed.terminalFault.isNone, entered.spine == 3)

def the_source_arity_hook_reads_the_whole_retained_spine : Bool :=
  decide (arityObservation = some ([.symbol "chosen"], true, true))
#guard the_source_arity_hook_reads_the_whole_retained_spine

theorem a_mismatching_saved_arity_vector_is_not_a_fallback :
    let entered : Invocation Sigma := {reachedP false with actuals := []}
    (run [defaultHook, ordinary] entered).observed.terminalFault = some .outsideProfile := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls

end
