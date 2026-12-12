module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceRemoval
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
-- Kernel cbv reduction needs List.findSomeM? body from Init.Data.List.Control.
import all Init.Data.List.Control

/-!
# A reached equation edit and two ordered dependencies

The live operation reads the maintained local index. Two dependency
spaces follow in the declared order and have separate freshening.
The new local equation returns the held operand, not its erased syntax.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open HERawEquationEntry (Call)
open HELiveRawBodies
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)

protected def key := "arg"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (key)
protected def equation (body : Value) : Value :=
  .expression .active [.symbol "=",.expression .active [.symbol "echo",.var key],body]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (equation)
protected def old := equation (.symbol "old")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (old)
protected def updated := equation (.var key)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (updated)
protected def depFirst := equation (.symbol "first")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (depFirst)
protected def depSecond := equation (.symbol "second")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (depSecond)
protected def keys := HELiveRawEquationFixtures.keys
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (keys)
protected abbrev World := Option IndexedSpaceEdits.Snapshot
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (World)
protected def original : World := IndexedSpaceEdits.replay keys [.add old] .empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (original)
protected def revised : World := original.bind fun snapshot =>
  (snapshot.replaceWritten keys old updated).map Prod.fst
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (revised)

protected def visible (snapshot : IndexedSpaceEdits.Snapshot) : Space := .ofList
  ((IndexedQueryTrie.unpack snapshot.trie).flatMap fun (value,afterAtom) => match afterAtom.1 with
    | .leaf labels => labels.map (fun _ => value.erase)
    | .fork _ => [])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (visible)

protected def env : Environment Unit World where
  view state _ := state.elim Space.empty visible
  services := { contextPayload := fun _ => .int 0, nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := { executable := fun _ => False, outcome := fun _ _ _ => False }
  lookup := scopedLookup
  equations state _ profile depth target := state.bind fun snapshot =>
    OrderedSpaceReads.moduleReader (OrderedSpaceReads.editedReader keys snapshot RawBindingNarrowing.supportOrder)
      [HELiveRawEquationFixtures.authored [depFirst.erase], HELiveRawEquationFixtures.authored [depSecond.erase]] profile depth target
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (env)

protected def start (world : World) : Session World Nat :=
  { ambient := world, names := ⟨[],0⟩, parentScope := fun _ => some [] }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (start)
protected def held : Value := .expression .held [.symbol "payload"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (held)
protected def input : Value := .expression .active [.symbol "echo",held]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (input)
protected def call : Call := ⟨input,Atom.atomType,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (call)
protected def signature : Spec.Eval.SelectedTypePolicy :=
  ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (signature)
protected def site : Site Unit Nat := ⟨0,.head ⟨⟨[],[],.active,.symbol "top",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (site)
protected def entered (world : World) := enterTypedEvalc env site () (start world) [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (entered)
protected def target := HERawSpaceQuery.queryTarget call (entered revised).state.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (target)
protected def throughSpace (before : TypeReadSupply.Supply) : TypeReadSupply.Supply :=
  (IndexedSpaceQuery.allocate (IndexedSpaceQuery.beginQuery before target.term) key).supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (throughSpace)
protected def reached := throughSpace (throughSpace (throughSpace target.supply))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (reached)
protected def hit (position : Nat) (result : Value) : HERawSpaceQuery.Hit :=
  ⟨position,result,[RawBindingReconciliation.newlyAssigned target.output result]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (hit)
protected def lead := hit 1 held
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (lead)
protected def imports := [hit 0 (.symbol "first"),hit 0 (.symbol "second")]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (imports)
protected def bounds := 12
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (bounds)

theorem the_reached_local_edit_precedes_the_dependencies :
    env.readEquation (entered revised).state () bounds call = some (.bodies Atom.atomType lead imports,reached) ∧
      reached.next = 6 := by constructor <;> cbv

theorem the_stale_space_offers_a_different_first_body :
    (env.readEquation (entered original).state () bounds call).map
      (fun answer => match answer.1 with
        | .unchanged _ => []
        | .bodies _ first rest => (first :: rest).map (Value.erase ∘ HERawSpaceQuery.Hit.result)) =
      some [.symbol "old",.symbol "first",.symbol "second"] := by cbv

protected def casts : CastReads World := ⟨Spec.Type.Presentation.TypeSubst,HEImportedPullControls.source,⟨8,10⟩,
  fun world => (⟨⟨⟨env.view world (),[]⟩,fun _ => Space.empty⟩,0⟩ : HEImportedSymbolTypes.Snapshot).read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls (casts)
def demand := ReturnDemand.ofCall call Atom.atomType

theorem the_live_query_offers_raw_bodies_in_module_order :
    Instruction env .ready (fun _ => casts) bounds (.invoke site call) (start revised)
      ((lead :: imports).map (fun body => .pending (.equationResult (entered revised).site demand body (entered revised).receiver)))
      {(entered revised).state with names := reached} := by
  refine Instruction.queryPlain (receiver := .typed) (targetSpace := .current) (decision := .bodies Atom.atomType lead imports)
    ?_ ?_ ?_ (entered := entered revised) rfl the_reached_local_edit_precedes_the_dependencies.1 (by cbv)
  · simp [Receiver.mayInvoke,call,input,held,Value.erase,Spec.Eval.IsErrorRel]
  · have read : call.input = input := by cbv
    rw [read]
    simp [input,Value.erase,env,Spec.Eval.NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction]
  · cbv

theorem the_held_body_is_not_reconstructed_from_erased_syntax :
    Instruction env .ready (fun _ => casts) bounds (.equationResult (entered revised).site demand lead (entered revised).receiver)
      {(entered revised).state with names := reached}
      [.pending (.produced (entered revised).site (entered revised).receiver demand .emitted held lead.frame)]
      {(entered revised).state with names := reached} :=
  Instruction.equationResult

theorem a_previous_success_cannot_close_over_an_unfinished_equation
    (reports : List Answer) (reachedWorld : Session World Nat) :
    ¬ ScheduledAlternatives.EvalWork (machineInstruction env .ready (fun _ => casts) bounds) (start none)
      (.collect input.erase [.ordinary (.invoke site call)] [.raw (held,[])]) reports reachedWorld := by
  refine ExpressionCollection.blocked_child_prevents_completion (older := []) ?_
  intro offers after step
  have read : call.input = input := by cbv
  cases step with
  | ordinary ran =>
    have safe : Receiver.mayInvoke call.reduced .typed := by
      simp [Receiver.mayInvoke,call,input,held,Value.erase,Spec.Eval.IsErrorRel]
    have ordinary : Spec.Eval.NonGroundedCallRel env.dispatch call.input.erase := by
      rw [read]
      simp [input,Value.erase,env,Spec.Eval.NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction]
    apply unfinished_ordinary_equation_does_not_step safe ordinary (by cbv) ?_ ran
    intro ready same
    change some (entered none) = some ready at same
    obtain rfl := Option.some.inj same
    rfl
  | enter opened => cases opened

#print axioms the_reached_local_edit_precedes_the_dependencies
#print axioms the_stale_space_offers_a_different_first_body
#print axioms the_live_query_offers_raw_bodies_in_module_order
#print axioms the_held_body_is_not_reconstructed_from_erased_syntax
#print axioms a_previous_success_cannot_close_over_an_unfinished_equation

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawOrderedEquationControls
