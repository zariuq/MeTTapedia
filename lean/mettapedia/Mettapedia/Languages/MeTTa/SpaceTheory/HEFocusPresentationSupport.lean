module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport

/-! The exact protected scope survives a change of presentation across
active and suspended HE work. A later name allocation therefore protects
the same names on both sides, including names in saved answers. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations

open Mettapedia.Languages.MeTTa.HE (BindingSourceAgreement)
open Mettapedia.Languages.MeTTa.HE.FramePresentation (Agrees)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (CallOffer Frame Result)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (specBindingVars)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Control Continuation)
open HEFocused (Focus Leaf Parent enclose restore)
open HEWorldStepRenaming.ContinuationSupport
open HEWorldStepRenaming.TraceExtension (bindingNames frameNames resultNames)
open MachineReports.UpToRenaming (Presents)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)

private theorem collects {A B : Type} {R : A → B → Prop} {left : A → List String} {right : B → List String}
    {a : List A} {b : List B} (paired : List.Forall₂ R a b) (name : String)
    (each : ∀ {first second}, R first second → (name ∈ left first ↔ name ∈ right second)) :
    name ∈ a.flatMap left ↔ name ∈ b.flatMap right := by
  induction paired with
  | nil => rfl
  | cons item _ ih => simp only [List.flatMap_cons, List.mem_append, each item, ih]

private theorem frame_support {a b : Frame} (related : Agrees a b) (name : String) : name ∈ frameNames a ↔ name ∈ frameNames b := by
  simp only [frameNames, List.mem_append, related.environment]
  exact or_congr (related.bindings.support name) Iff.rfl

private theorem results_support {a b : List Result} (related : Results a b) (name : String) :
    name ∈ a.flatMap resultNames ↔ name ∈ b.flatMap resultNames := by
  apply collects related name
  intro before after pair
  simp only [resultNames, List.mem_append, pair.1]
  exact or_congr Iff.rfl (frame_support (result_frame pair) name)

private theorem frames_support {a b : List Frame} (related : Frames a b) (name : String) :
    name ∈ a.flatMap frameNames ↔ name ∈ b.flatMap frameNames :=
  collects related name (fun pair => frame_support pair name)

private theorem works_support {a b : List EquationWork} (related : Works a b) (name : String) :
    name ∈ a.flatMap equationNames ↔ name ∈ b.flatMap equationNames := by
  apply collects related name
  intro before after pair
  simp only [equationNames, List.mem_append, pair.left, pair.right, pair.pattern, pair.body]
  exact or_congr Iff.rfl (pair.bindings.support name)

private theorem offers_support {a b : List (CallOffer Frame)}
    (related : List.Forall₂ OfferAgrees a b) (name : String) :
    name ∈ a.flatMap offerNames ↔ name ∈ b.flatMap offerNames := by
  apply collects related name
  intro before after offer
  cases offer with
  | tuple => rfl
  | invoke frames | diagnostic frames =>
      simp only [offerNames, List.mem_append, frame_support frames name]

theorem TaskAgrees.support {a b : Task} (related : TaskAgrees a b) (name : String) :
    name ∈ taskNames a ↔ name ∈ taskNames b := by
  cases related <;> simp only [taskNames, List.mem_append]
  case offers frame offers =>
    simp only [callSiteNames, List.mem_append, frame_support frame name, offers_support offers name]
  all_goals
    try rw [frame_support (by assumption) name]
    try rw [results_support (by assumption) name]
    try rw [frames_support (by assumption) name]
    try rw [works_support (by assumption) name]

theorem ContinuationAgrees.support {a b : Continuation} (related : ContinuationAgrees a b) (name : String) :
    name ∈ continuationNames a ↔ name ∈ continuationNames b := by
  cases related <;> simp only [continuationNames, List.mem_append]
  all_goals first
    | rfl
    | rw [frame_support (by assumption) name]
    | rw [TaskAgrees.support (by assumption) name]
    | rw [results_support (by assumption) name]

private theorem stacks_support {a b : List Continuation} (related : Stacks a b) (name : String) :
    name ∈ stackNames a ↔ name ∈ stackNames b :=
  collects related name (fun same => same.support name)

private theorem leaf_support {Context : Type} {a b : Leaf} (related : LeafAgrees a b) (name : String) :
    name ∈ controlNames (a.control (Context := Context)) ↔ name ∈ controlNames (b.control (Context := Context)) := by
  cases related with
  | work tasks => exact tasks.support name
  | returning rows => exact results_support rows name

private theorem enclosed_support {Context World : Type} {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') (name : String) {w w' : World} {label label' : Context}
    {a b : Control Context} {stack stack' : List Continuation} {past past' : List Result}
    (active : name ∈ controlNames a ↔ name ∈ controlNames b) (related : Stacks stack stack') (history : Results past past') :
    name ∈ retainedNames (enclose w label a stack parents past) ↔
      name ∈ retainedNames (enclose w' label' b stack' parents' past') := by
  induction saved generalizing label label' a b stack stack' with
  | nil =>
    simp only [enclose, retainedNames, List.mem_append, active, stacks_support related name, results_support history name]
  | cons parent _ ih =>
    apply ih
    · simpa only [controlNames, List.mem_append] using or_congr active (stacks_support related name)
    · exact parent.stack

theorem FocusAgrees.support {Context World : Type} {worlds : World → World → Prop} {a b : Focus Context World}
    (related : FocusAgrees worlds a b) (name : String) :
    name ∈ retainedNames (restore a) ↔ name ∈ retainedNames (restore b) :=
  enclosed_support related.parents name (leaf_support related.leaf name) related.stack related.published

theorem FocusAgrees.fixes_iff {Context World : Type} {worlds : World → World → Prop} {a b : Focus Context World}
    (related : FocusAgrees worlds a b) (names : Equiv.Perm String) :
    Fixes (retainedNames (restore a)) names ↔ Fixes (retainedNames (restore b)) names :=
  ⟨fun left n used => left n ((related.support n).mpr used), fun right n used => right n ((related.support n).mp used)⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
