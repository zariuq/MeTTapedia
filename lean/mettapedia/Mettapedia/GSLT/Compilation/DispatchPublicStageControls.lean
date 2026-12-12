module

public import Mettapedia.GSLT.Compilation.DispatchPublicMust
public meta import Mettapedia.GSLT.Compilation.DispatchPublicMust
public import Mettapedia.GSLT.Compilation.GrowingDispatch
public meta import Mettapedia.GSLT.Compilation.GrowingDispatch

import all Mettapedia.GSLT.Compilation.DispatchPublicMust
import all Mettapedia.GSLT.Compilation.GrowingDispatch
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

/-! # Public static dispatch qualification at unrelated closed inputs

The same program qualification handles ordinary, colliding and recursively
generated store names. A word of the answer sort is refused as an initial
store, even though its constructor is in the guest alphabet.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPublicStages.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open DispatchSourceResolution (Result Resolves)
open GuardedResolution.DispatchMachine (Mode)

private def term (op : String) := Pattern.apply op []
private def decision (answer : String) (w : Pattern) : Result := (.commit "Offer" (term answer),w)
private def text (mode : Mode) := "(dispatch (arms \"Draft\" \"Offer\") (effects " ++ AuthoredDispatchMachine.modeName mode ++ "))"
private def storeModule (name : String) := { DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some ([name],[]) }

private def inspect (entry : String) (mode : Mode) := do
  let b ← prepare? [] (storeModule entry) (text mode) []
  let initialStore := if entry == "NamedStore" then term "v" else term "Clean"
  let intendedWorld := if mode == Mode.preview then initialStore else term "Written"
  let r := decision (if mode == Mode.immediate then "ReadWritten" else "ReadClean") intendedWorld
  let wrong := decision "ReadWritten" (term "Clean")
  guard (b.accepts initialStore r && b.accepts initialStore wrong)
  let ill := b.acceptsStore (term "ReadWritten")
  let hit := b.out.target.reach RelationEnv.empty [] (b.start initialStore) (b.goal r) 80 50
  let miss := b.out.target.reach RelationEnv.empty [] (b.start initialStore) (b.goal wrong) 80 50
  return (ill,hit,miss)

#guard inspect "Trials" .immediate = some (false,.yes,.no)
#guard inspect "Trials" .preview = some (false,.yes,.no)
#guard inspect "Trials" .speculative = some (false,.yes,.no)
#guard inspect "NamedStore" .immediate = some (false,.yes,.no)
#guard inspect "NamedVariable" .immediate = some (false,.yes,.no)

def growingText := "(dispatch (arms \"Offer\") (effects immediate))"
abbrev GrowingProgram := Prepared [] GrowingDispatch.input growingText [] {} .nominal

private theorem actual (b : GrowingProgram) :
    DispatchRunRefinement.guest b.dispatch RelationEnv.empty = GrowingDispatch.source ∧ b.dispatch.declaration.arms = ["Offer"] := by
  obtain ⟨reading,loaded,iface⟩ := b.source_origin
  have decl := (AuthoredDispatchMachine.read_iff ..).mpr reading
  have choice : ((AuthoredDispatchMachine.read growingText).toOption.map (fun d => (d.mode,d.arms))) =
      some (.immediate,["Offer"]) := by decide_cbv
  rw [decl] at choice
  obtain ⟨mode,arms⟩ := Prod.mk.inj (Option.some.inj choice)
  have lang : b.dispatch.guest = GrowingDispatch.language :=
    Option.some.inj ((congrArg Except.toOption loaded).symm.trans GrowingDispatch.loaded)
  exact ⟨by simp [DispatchRunRefinement.guest,GrowingDispatch.source,lang,iface,mode],arms⟩

/-- Every publishable depth is found by the public program at a sufficiently
large budget. Its graph of possible service expressions need not close. -/
theorem every_depth_reachable (b : GrowingProgram) (n : Nat) (well : b.accepts GrowingDispatch.clean (GrowingDispatch.published n) = true) :
    ∃ k fuel, b.out.target.reach RelationEnv.empty [] (b.start GrowingDispatch.clean) (b.goal (GrowingDispatch.published n)) fuel k = .yes := by
  apply ((b.reach_iff _ _ well).1).mpr
  obtain ⟨src,arms⟩ := actual b
  rw [src,arms]
  exact GrowingDispatch.every_depth n

theorem all_depths (b : GrowingProgram) (uniform : b.out.installed.backend = .uniform)
    (start : b.acceptsStore GrowingDispatch.clean = true) (n : Nat) :
    ∃ k fuel, b.out.target.reach RelationEnv.empty [] (b.start GrowingDispatch.clean) (b.goal (GrowingDispatch.published n)) fuel k = .yes := by
  apply b.realize _ _ start uniform
  obtain ⟨src,arms⟩ := actual b
  rw [src,arms]
  exact GrowingDispatch.every_depth n

theorem no_guaranteed_publication (b : GrowingProgram) (start : b.acceptsStore GrowingDispatch.clean = true)
    (accept : Result → Prop) :
    ¬ InevitableObservation.Inevitable
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty b.out.entry.language.eraseBinderMetadata)
      (b.observes accept) (b.start GrowingDispatch.clean) := by
  intro win
  have source := (b.must_reference GrowingDispatch.clean accept start).mp win
  obtain ⟨reading,arms⟩ := actual b
  rw [reading,arms] at source
  exact GrowingDispatch.can_wait_forever accept source

private def growth := do
  let b ← prepare? [] GrowingDispatch.input growingText []
  return b.out.installed.backend == DerivedEvaluator.Backend.uniform && ([0,1,7,24].all fun n => b.accepts GrowingDispatch.clean (GrowingDispatch.published n)) &&
    !(b.acceptsStore (term "ReadClean"))

#guard growth = some true

end Mettapedia.GSLT.Compilation.DispatchPublicStages.Controls

end
