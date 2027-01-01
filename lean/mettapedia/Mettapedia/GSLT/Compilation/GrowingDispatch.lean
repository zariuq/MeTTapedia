module

public import Mettapedia.GSLT.Compilation.DispatchInstructionFiring
public import Mettapedia.GSLT.Compilation.DispatchMayMustSemantics
public import Mettapedia.GSLT.Compilation.DispatchRunControls
public import Batteries.Tactic.OpenPrivate
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.DispatchInstructionFiring
import all Mettapedia.GSLT.Compilation.DispatchMayMustSemantics
import all Mettapedia.GSLT.Compilation.DispatchRunControls

/-! # An authored service with infinitely many different publications

Each trial can publish its present store or wrap it in another Next and
continue. An independent infinite path never publishes. Both phenomena
occur from the very same closed, well-formed input.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.GrowingDispatch
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern RewriteRule)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open Mettapedia.OSLF.MeTTaIL.Match (applyBindings)
open DispatchSourceResolution (Result Source Resolves MustResolve)
open DeterministicSegments (firstReply)
open EvaluationMachineLowering (controlRule)
open EvaluationMachineLowering.Administration (operationalRow Fires same_firing)
open scoped LanguageDef.ModuleSource.ComputedViews
open private control_fires from Mettapedia.GSLT.Compilation.DispatchInstructionFiring

def input := {DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some (["GrowingStore"],[])}
def language : LanguageDef.Source := module_language_view% (LanguageDef.ModuleSource.elaborate [] input).toOption
def source : Source := ⟨language,RelationEnv.empty,{},.immediate⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem loaded : (LanguageDef.ModuleSource.elaborate [] input).toOption = some language := by kernel_reflexivity

def atom (op : String) : Pattern := .apply op []
def clean := atom "Clean"
def next (w : Pattern) := Pattern.apply "Next" [w]
def store : Nat → Pattern
  | 0 => clean
  | n+1 => next (store n)
def published (n : Nat) : Result := (.commit "Offer" (atom "ReadWritten"),store n)

theorem store_injective : Function.Injective store := by
  intro n
  induction n with
  | zero => intro k h; cases k with
            | zero => rfl
            | succ k => simp [store,clean,atom,next] at h
  | succ n ih =>
    intro k h
    cases k with
    | zero => simp [store,clean,atom,next] at h
    | succ k =>
      have less : store n = store k := by simpa [store,next] using h
      exact congrArg Nat.succ (ih less)

def active (w : Pattern) := source.trialTerm "Offer" w
def hit (w : Pattern) := Pattern.apply "Hit" [atom "ReadWritten",w]
private def advanceRule := controlRule "Advance" [] (active (.fvar "w")) (active (next (.fvar "w")))
private def publishRule := controlRule "PublishHere" [] (active (.fvar "w")) (hit (.fvar "w"))

private theorem actual {r : RewriteRule} {s t : Pattern} (present : operationalRow r ∈ language.rewrites.map operationalRow)
    (fired : Fires r s t) : Step source.env source.language s t := by
  obtain ⟨entry,member,equal⟩ := List.mem_map.mp present
  have linear : enabled source.language := by decide +kernel
  rw [← steps_eq source.env linear]
  exact ((same_firing equal _ _).mpr fired).step _ member

theorem advances (w : Pattern) : Step source.env source.language (active w) (active (next w)) := by
  apply actual (r := advanceRule) (by decide_cbv)
  unfold advanceRule
  apply (control_fires (by rfl) (by rfl) (by intro b c; simp [active,source,Source.trialTerm,next,applyBindings]) _ _).mpr
  exact ⟨[("w",w)],by simp [active,source,Source.trialTerm,applyBindings],
    by simp [active,source,Source.trialTerm,next,applyBindings]⟩

theorem publishes_here (w : Pattern) : Step source.env source.language (active w) (hit w) := by
  apply actual (r := publishRule) (by decide_cbv)
  unfold publishRule
  apply (control_fires (by rfl) (by rfl) (by intro b c; simp [active,source,Source.trialTerm,atom,hit,applyBindings]) _ _).mpr
  exact ⟨[("w",w)],by simp [active,source,Source.trialTerm,applyBindings],
    by simp [hit,atom,applyBindings]⟩

private theorem proceed : firstReply (Step source.env source.language) source.guardReply (source.guardTerm "Offer" clean) .yes := by
  have table : DeterministicSegments.successors source.env source.language 1 (source.guardTerm "Offer" clean) = some [atom "Proceed"] := by decide_cbv
  exact ⟨atom "Proceed",.single ⟨rfl,(DeterministicSegments.successors_exact table _).mpr (List.mem_singleton_self _)⟩,rfl⟩

theorem every_depth (n : Nat) : Resolves source ["Offer"] clean (published n) := by
  have prefixPath : Relation.ReflTransGen (fun u v => (source.trialReply u).isNone = true ∧ Step source.env source.language u v)
      (active clean) (active (store n)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail ⟨rfl,advances (store n)⟩
  exact ⟨.yes,proceed,(some (atom "ReadWritten"),store n),
    ⟨hit (store n),prefixPath.tail ⟨rfl,publishes_here _⟩,rfl⟩,rfl⟩

/-- No finite exhaustive answer table can certify this invocation. -/
theorem no_finite_summary (b : DispatchRunRefinement.Budget) :
    DispatchReplyGraph.resolve source b ["Offer"] clean = none := by
  cases h : DispatchReplyGraph.resolve source b ["Offer"] clean with
  | none => rfl
  | some answers =>
    have sound := DispatchReplyGraph.resolve_exact _ _ _ _ h
    let index : Nat → answers.replies := fun n => ⟨published n,(sound.possible _).mpr (every_depth n)⟩
    have injective : Function.Injective index := fun _ _ eq =>
      store_injective (congrArg (fun (item : answers.replies) => item.val.2) eq)
    exact (not_injective_infinite_finite index injective).elim

theorem can_wait_forever (p : Result → Prop) : ¬MustResolve source ["Offer"] clean p := by
  intro must
  have trial := ((ServiceReplyGraph.every_iff ..).mp must).2 .yes proceed
  apply ((InevitableObservation.maximal_runs_iff _).mp trial).1
  refine ⟨fun n => active (store n),rfl,fun n => ⟨?_,rfl,advances (store n)⟩⟩
  rintro ⟨reply,h,_⟩
  change (none : Option (Option Pattern × Pattern)) = some reply at h
  cases h

end Mettapedia.GSLT.Compilation.GrowingDispatch
