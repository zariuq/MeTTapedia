module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Renaming the annotated native and snapshot boundaries

An already produced row carries a value and a binding theory. Renaming only its value is
insufficient: the context must merge the renamed binding theory with the renamed caller.
These laws transport the existing local boundary judgments without assuming anything about
which primitive outputs a host supplies.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (LogicalMergeRel renameBindings renameBindings_perm_inverse)
open Spec.Type.Presentation.BindingTheory (bindingAtomEquations bindingLeftPacket bindingRightPacket)

@[simp] theorem Frame.rename_leftPacket (p : Equiv.Perm String) (frame : Frame) :
    frame.leftPacket.rename p = (frame.rename p).leftPacket := by
  simp [leftPacket, rename_environment, Entry.Value.renameEnvironment, List.map_map, Function.comp_def, Entry.Value.rename,
    Entry.Value.substitute, Entry.Value.rebuildStatus]

@[simp] theorem Frame.rename_rightPacket (p : Equiv.Perm String) (frame : Frame) :
    frame.rightPacket.rename p = (frame.rename p).rightPacket := by
  simp [rightPacket, rename_environment, Entry.Value.renameEnvironment, List.map_map, Function.comp_def, Entry.Value.rename,
    Entry.Value.substitute, Entry.Value.rebuildStatus]

theorem Frame.SnapshotMergeRel.rename (p : Equiv.Perm String) {policy : Policy} {captured caller after : Frame}
    (merged : SnapshotMergeRel policy captured caller after) :
    SnapshotMergeRel policy (captured.rename p) (caller.rename p) (after.rename p) := by
  cases merged with
  | merged logical annotated =>
    exact .merged (by simpa only [Frame.rename_bindings] using logical.rename p)
      (by simpa only [Frame.rename_environment, Frame.rename_leftPacket, Frame.rename_rightPacket] using annotated.rename p)

private theorem binding_atoms_rename (p : Equiv.Perm String) (native : Bindings) :
    bindingAtomEquations (renameBindings p native) =
      (bindingAtomEquations native).map fun (a, b) => (renameTypeVars p a, renameTypeVars p b) := by
  simp [bindingAtomEquations, renameBindings, List.map_map, Function.comp_def]

@[simp] theorem bindingLeftPacket_rename (p : Equiv.Perm String) (native : Bindings) :
    renameTypeVars p (bindingLeftPacket native) = bindingLeftPacket (renameBindings p native) := by
  simp [bindingLeftPacket, binding_atoms_rename, List.map_map, Function.comp_def]

@[simp] theorem bindingRightPacket_rename (p : Equiv.Perm String) (native : Bindings) :
    renameTypeVars p (bindingRightPacket native) = bindingRightPacket (renameBindings p native) := by
  simp [bindingRightPacket, binding_atoms_rename, List.map_map, Function.comp_def]

theorem Frame.NativeRenewRel.rename (p : Equiv.Perm String) {policy : Policy} {native : Bindings}
    {before after : Frame} (renewed : NativeRenewRel policy native before after) :
    NativeRenewRel policy (renameBindings p native) (before.rename p) (after.rename p) := by
  cases renewed with
  | merged logical annotated =>
    refine .merged (by simpa only [Frame.rename_bindings] using logical.rename p) ?_
    simpa only [Frame.rename_environment, Entry.Value.rename_ofAtom, bindingLeftPacket_rename,
      bindingRightPacket_rename] using annotated.rename p

def renameProducerRow (p : Equiv.Perm String) (row : Entry.Value × Bindings) : Entry.Value × Bindings :=
  (row.1.rename p, renameBindings p row.2)

@[simp] theorem renameProducerRow_value (p : Equiv.Perm String) (row : Entry.Value × Bindings) :
    (renameProducerRow p row).1 = row.1.rename p := rfl

@[simp] theorem renameProducerRow_bindings (p : Equiv.Perm String) (row : Entry.Value × Bindings) :
    (renameProducerRow p row).2 = renameBindings p row.2 := rfl

def renameProducer (p : Equiv.Perm String) : GroundedResult Entry.Value → GroundedResult Entry.Value
  | .ok rows => .ok (rows.map (renameProducerRow p))
  | .runtimeError message => .runtimeError message
  | .noReduce => .noReduce
  | .incorrectArgument => .incorrectArgument

@[simp] theorem renameProducer_cancel (p : Equiv.Perm String) (outcome : GroundedResult Entry.Value) :
    renameProducer p.symm (renameProducer p outcome) = outcome := by
  cases outcome <;> simp [renameProducer, renameProducerRow, List.map_map, Function.comp_def]

@[simp] theorem nativeValue_rename (p : Equiv.Perm String) (policy : Policy) (d : GroundedDispatch)
    (op : Atom) (args : List Atom) (frame : Frame) (v : Entry.Value) :
    nativeValue policy (Renaming.dispatch p d) (renameTypeVars p op) (args.map (renameTypeVars p))
      (frame.rename p) (v.rename p) = (nativeValue policy d op args frame v).rename p := by
  simp only [nativeValue, Renaming.dispatch_bindingMode]
  cases d.bindingMode op args <;> simp

theorem no_merge_rename (p : Equiv.Perm String) {left right : Bindings}
    (impossible : ¬ ∃ merged, LogicalMergeRel left right merged) :
    ¬ ∃ merged, LogicalMergeRel (renameBindings p left) (renameBindings p right) merged := by
  rintro ⟨merged, proof⟩
  refine impossible ⟨renameBindings p.symm merged, ?_⟩
  simpa only [renameBindings_perm_inverse] using proof.rename p.symm

theorem NativeRowsRel.rename (p : Equiv.Perm String)
    {policy : Policy} {d : GroundedDispatch} {op : Atom} {args : List Atom} {frame : Frame}
    {produced : List (Entry.Value × Bindings)} {results : List Result}
    (kept : NativeRowsRel policy d op args frame produced results) :
    NativeRowsRel policy (Renaming.dispatch p d) (renameTypeVars p op) (args.map (renameTypeVars p))
      (frame.rename p) (produced.map (renameProducerRow p)) (results.map (Result.rename p)) := by
  induction kept with
  | nil => exact .nil
  | cons renewed _ next =>
    simpa only [List.map_cons, Result.rename, renameProducerRow_value, nativeValue_rename] using
      NativeRowsRel.cons (head := renameProducerRow p _) (renewed.rename p) next
  | rejected impossible _ next =>
    exact .rejected (by simpa only [Frame.rename_bindings, renameProducerRow_bindings] using no_merge_rename p impossible) next

def NativeReplyPlan.rename (p : Equiv.Perm String) : NativeReplyPlan → NativeReplyPlan
  | .done results => .done (results.map (Result.rename p))
  | .resume results => .resume (results.map (Result.rename p))

@[simp] theorem NativeReplyPlan.rename_afterRows (p : Equiv.Perm String) (frame : Frame) (rows : List Result) :
    (NativeReplyPlan.afterRows frame rows).rename p =
      NativeReplyPlan.afterRows (frame.rename p) (rows.map (Result.rename p)) := by
  cases rows <;> simp [NativeReplyPlan.afterRows, NativeReplyPlan.rename, Result.rename, Entry.Value.rename_ofAtom, Atom.empty]

theorem NativeOutcomeRel.rename (p : Equiv.Perm String)
    {policy : Policy} {d : GroundedDispatch} {op : Atom} {args : List Atom} {frame : Frame}
    {original : Entry.Value} {expected : Option Atom} {outcome : GroundedResult Entry.Value} {plan : NativeReplyPlan}
    (prepared : NativeOutcomeRel policy d op args original expected frame outcome plan) :
    NativeOutcomeRel policy (Renaming.dispatch p d) (renameTypeVars p op) (args.map (renameTypeVars p))
      (original.rename p) (expected.map (renameTypeVars p)) (frame.rename p)
      (renameProducer p outcome) (plan.rename p) := by
  cases prepared with
  | success rows =>
    simpa only [renameProducer, List.map_cons, NativeReplyPlan.rename_afterRows] using NativeOutcomeRel.success (rows.rename p)
  | empty =>
    simpa [renameProducer, NativeReplyPlan.rename, Result.rename, Entry.Value.rename_ofAtom, Atom.empty, renameTypeVars] using
      (NativeOutcomeRel.empty (policy := policy) (dispatch := Renaming.dispatch p d) (operator := renameTypeVars p op)
        (arguments := args.map (renameTypeVars p)) (original := original.rename p)
        (expected := expected.map (renameTypeVars p)) (frame := frame.rename p))
  | runtimeError message =>
    simpa only [renameProducer, NativeReplyPlan.rename, List.map_cons, List.map_nil, Result.rename,
      Entry.Value.rename_ofAtom, Entry.Value.rename_erase, Renaming.atom_error, Renaming.atom_symbol] using
      (NativeOutcomeRel.runtimeError (policy := policy) (dispatch := Renaming.dispatch p d)
        (operator := renameTypeVars p op) (arguments := args.map (renameTypeVars p))
        (original := original.rename p) (expected := expected.map (renameTypeVars p)) (frame := frame.rename p) message)
  | noReduce =>
    have reduced := NativeOutcomeRel.noReduce (policy := policy) (dispatch := Renaming.dispatch p d)
      (operator := renameTypeVars p op) (arguments := args.map (renameTypeVars p)) (original := original.rename p)
      (expected := expected.map (renameTypeVars p)) (frame := frame.rename p)
    cases expected <;> simpa [renameProducer, NativeReplyPlan.rename, Result.rename, Entry.Value.rename_ofAtom,
      Atom.notReducible, renameTypeVars] using reduced
  | incorrectArgument =>
    have reduced := NativeOutcomeRel.incorrectArgument (policy := policy) (dispatch := Renaming.dispatch p d)
      (operator := renameTypeVars p op) (arguments := args.map (renameTypeVars p)) (original := original.rename p)
      (expected := expected.map (renameTypeVars p)) (frame := frame.rename p)
    cases expected <;> simpa [renameProducer, NativeReplyPlan.rename, Result.rename, Entry.Value.rename_ofAtom,
      Atom.notReducible, renameTypeVars] using reduced

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
