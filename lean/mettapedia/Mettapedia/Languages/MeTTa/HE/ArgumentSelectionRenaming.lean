module

public import Mettapedia.Languages.MeTTa.HE.RecursiveMachine
public import Mettapedia.Languages.MeTTa.HE.ArgumentAdmission

/-!
# Argument-role selection commutes with renaming

The role consults an inferred-type service only where its formal does not admit the operand
by kind. Transport applies to both cases, then to the whole left-to-right scan, preserving
its first successful signature and the order of diagnostic occurrences.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.RuntimeRefinement
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_inverse)
open Renaming (atom_symbol invocation_scope functionType_iff)
open RecursiveMachine.Contextual (SelectionTransport)

def AdmissionTransport (p : Equiv.Perm String) (source target : ArgumentAdmission) : Prop :=
  ∀ {space lookup policy expression subject formal position frame frames errors},
    source space lookup policy expression subject formal position frame frames errors →
      target (Renaming.space p space) (renameTypeLookup p lookup) policy (renameTypeVars p expression)
        (renameTypeVars p subject) (renameTypeVars p formal) position (frame.rename p)
        (frames.map (Frame.rename p)) (errors.map (renameTypeVars p))

private theorem metatype_unique {subject kind : Atom} (evidence : MetaTypeRel subject kind) :
    kind = getMetaType subject := by cases evidence <;> rfl

theorem kind_admission_renames (p : Equiv.Perm String) :
    AdmissionTransport p KindArgumentAdmissionRel KindArgumentAdmissionRel := by
  intro space lookup policy expression subject formal position frame frames errors admitted
  cases admitted with
  | kind observedKind allowed =>
    have after := (Renaming.metaType_iff p _ _).mpr observedKind
    have cut : ArgumentKindCut (renameTypeVars p formal) (getMetaType (renameTypeVars p subject)) :=
      (argumentKindCut_renameTypeVars_iff p).mpr (by simpa only [metatype_unique observedKind] using allowed)
    exact .kind after (by simpa only [metatype_unique after] using cut)
  | inferred absent checked =>
    refine .inferred (fun kind current allowed => ?_) ?_
    · have before := (Renaming.metaType_iff p _ _).mp current
      have cut : ArgumentKindCut formal (getMetaType subject) :=
        (argumentKindCut_renameTypeVars_iff p).mp (by simpa only [metatype_unique current] using allowed)
      exact absent kind before (by simpa only [metatype_unique before] using cut)
    · simpa only [List.map_cons, List.map_nil] using checked.rename p

theorem AdmissionFramesRel.rename (p : Equiv.Perm String) {a b : ArgumentAdmission}
    (transports : AdmissionTransport p a b) {space lookup policy expression subject formal position frames outputs errors}
    (checked : AdmissionFramesRel a space lookup policy expression subject formal position frames outputs errors) :
    AdmissionFramesRel b (Renaming.space p space) (renameTypeLookup p lookup) policy
      (renameTypeVars p expression) (renameTypeVars p subject) (renameTypeVars p formal) position
      (frames.map (Frame.rename p)) (outputs.map (Frame.rename p)) (errors.map (renameTypeVars p)) := by
  induction checked with
  | nil => exact .nil
  | cons admitted _ tail => simpa only [List.map_cons, List.map_append] using
      AdmissionFramesRel.cons (transports admitted) tail

theorem AdmissionArgumentsRel.rename (p : Equiv.Perm String) {a b : ArgumentAdmission}
    (transports : AdmissionTransport p a b) {space lookup policy expression position subjects formals frames outputs errors}
    (checked : AdmissionArgumentsRel a space lookup policy expression position subjects formals frames outputs errors) :
    AdmissionArgumentsRel b (Renaming.space p space) (renameTypeLookup p lookup) policy
      (renameTypeVars p expression) position (subjects.map (renameTypeVars p)) (formals.map (renameTypeVars p))
      (frames.map (Frame.rename p)) (outputs.map (Frame.rename p)) (errors.map (renameTypeVars p)) := by
  induction checked with
  | nil => exact .nil
  | cons admitted _ tail => simpa only [List.map_cons, List.map_append] using
      AdmissionArgumentsRel.cons (admitted.rename p transports) tail

theorem AdmissionApplicationRel.rename (p : Equiv.Perm String) {a b : ArgumentAdmission}
    (transports : AdmissionTransport p a b) {space lookup policy expression expected selected frame frames errors}
    (checked : AdmissionApplicationRel a space lookup policy expression expected selected frame frames errors) :
    AdmissionApplicationRel b (Renaming.space p space) (renameTypeLookup p lookup) policy
      (renameTypeVars p expression) (renameTypeVars p expected) (Renaming.policy p selected) (frame.rename p)
      (frames.map (Frame.rename p)) (errors.map (renameTypeVars p)) := by
  cases checked with
  | @wrongArity operator arguments shaped arity =>
    simpa only [List.map_nil, List.map_cons, renamed_wrongArity] using AdmissionApplicationRel.wrongArity
      (admit := b) (space := Renaming.space p space) (lookup := renameTypeLookup p lookup) (policy := policy)
      (expected := renameTypeVars p expected) (selected := Renaming.policy p selected) (before := frame.rename p)
      (by simpa only [renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shaped)
      (by simpa only [Renaming.policy, List.length_map] using arity)
  | @checked operator arguments afterArguments diagnostic returns shaped argumentsChecked returnChecked =>
    have mappedReturns : List.Forall₂
        (fun frame check => TypeCheckRel policy (renameTypeVars p expected) frame (Renaming.policy p selected).returnType check)
        (afterArguments.map (Frame.rename p)) (returns.map (renameTypeCheck p)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact returnChecked.imp fun _ _ item => item.rename p
    have mappedErrors :
        diagnostic.map (renameTypeVars p) ++
          (checkedFailures (returns.map (renameTypeCheck p))).map
            (fun actual => mkError (renameTypeVars p expression) (.badType (renameTypeVars p expected) actual)) =
        (diagnostic ++ (checkedFailures returns).map (fun actual => mkError expression (.badType expected actual))).map
          (renameTypeVars p) := by
      simp [checkedFailures_rename, List.map_append, List.map_map, Function.comp_def, renamed_badType]
    rw [← checkedFrames_rename, ← mappedErrors]
    exact .checked
      (by simpa only [renameTypeVars, List.map_cons] using congrArg (renameTypeVars p) shaped)
      (by simpa only [Renaming.policy, List.map_cons, List.map_nil] using argumentsChecked.rename p transports)
      mappedReturns

theorem AdmissionScanRel.rename (p : Equiv.Perm String) {a b : ArgumentAdmission}
    (transports : AdmissionTransport p a b) {space lookup policy expression expected frame candidates outcome}
    (checked : AdmissionScanRel a space lookup policy expression expected frame candidates outcome) :
    AdmissionScanRel b (Renaming.space p space) (renameTypeLookup p lookup) policy
      (renameTypeVars p expression) (renameTypeVars p expected) (frame.rename p)
      (candidates.map (renameTypeVars p)) (outcome.rename p) := by
  induction checked with
  | nil => exact .nil
  | @nonFunction candidate candidates outcome failed _ tail =>
    have notArrow : ¬ ∃ domains returned, FunctionTypeRel (renameTypeVars p candidate) domains returned := by
      rintro ⟨domains, returned, arrow⟩
      apply failed
      refine ⟨domains.map (renameTypeVars p.symm), renameTypeVars p.symm returned, ?_⟩
      simpa only [renameTypeVars_perm_inverse] using (functionType_iff p.symm _ _ _).mpr arrow
    cases outcome <;> simpa [InvocationSelection.rename] using AdmissionScanRel.nonFunction notArrow tail
  | selected checked nonempty =>
    simpa only [List.map_cons, InvocationSelection.rename, Renaming.policy] using
      (AdmissionScanRel.selected (checked.rename p transports) (fun empty => nonempty (List.map_eq_nil_iff.mp empty)))
  | @rejected signature candidates errors outcome checked _ tail =>
    have wrong : AdmissionApplicationRel b (Renaming.space p space) (renameTypeLookup p lookup) policy
        (renameTypeVars p expression) (renameTypeVars p expected) (Renaming.policy p signature) (frame.rename p)
        [] (errors.map (renameTypeVars p)) := by
      simpa only [List.map_nil] using checked.rename p transports
    cases outcome <;> simpa [InvocationSelection.rename, List.map_append, Renaming.policy] using
      AdmissionScanRel.rejected wrong tail

theorem role_selection_transport (p : Equiv.Perm String) {a b : ArgumentAdmission}
    (admitted : AdmissionTransport p a b) : SelectionTransport p (.role a) (.role b) := by
  intro space lookup policy live scope expression operator expected frame outcome selected
  obtain ⟨candidates, queried, scanned⟩ := selected
  refine ⟨candidates.map (renameTypeVars p), ?_, ?_⟩
  · simpa only [Frame.rename_bindings, invocation_scope, renameCastLookup_apply, Atom.undefinedType, atom_symbol] using
      (renameTypeLookup_apply p (lookup (invocationTypeScope scope live expression expected frame.bindings) space)
        frame.bindings operator Atom.undefinedType candidates).mpr queried
  · simpa only [Frame.rename_bindings, invocation_scope, renameCastLookup_apply] using scanned.rename p admitted

theorem kind_selection_transport (p : Equiv.Perm String) : SelectionTransport p kindArgumentService kindArgumentService :=
  role_selection_transport p (kind_admission_renames p)

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
