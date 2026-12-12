module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedInferenceExpansion
public import Mettapedia.Languages.MeTTa.SpaceTheory.AtomEquations

/-!
# A witnessed policy read for scoped inference

Inference consults both the declaration store and its semantic
operations. The normalization used by an equation-aware fragment
is such an operation. An exact versioned replacement must protect
it too, rather than assume it stays unchanged across snapshots.
This does not make quotient normalization part of ordinary HE.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedInferencePolicy

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SpaceTheory
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute substitute_observation)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open NativeTypeSourcePorts (Source)
open RetainedTypePayloads (ExternalView)
open ScopedInferenceExpansion (Operations)
open HEApplicabilityReadTransport (freshInference validatedInference)
open Spec.Eval.Completed (Frame Policy Result WorldEnvironment CallSite)

inductive Key where
  | operations
  | primitive (request : ScopedInferenceExpansion.Key)
  deriving DecidableEq

inductive Readout where
  | operations (operations : Operations)
  | primitive (answer : ScopedInferenceExpansion.Answer)

structure Snapshot where
  operations : Operations
  source : Source
  external : ExternalView

def Snapshot.read (snapshot : Snapshot) : Key → Readout
  | .operations => .operations snapshot.operations
  | .primitive key => .primitive (ScopedInferenceExpansion.read snapshot.source snapshot.external key)

def liftPrimitive (key : ScopedInferenceExpansion.Key) : Program Key Readout ScopedInferenceExpansion.Answer :=
  .read (.primitive key) fun
    | .primitive answer => .pure answer
    | .operations _ => .pure (none, key.1)

def withOperations {Answer : Type}
    (body : Operations → Program ScopedInferenceExpansion.Key ScopedInferenceExpansion.Answer (Option Answer)) :
    Program Key Readout (Option Answer) :=
  .read .operations fun
    | .operations operations => substitute liftPrimitive (body operations)
    | .primitive _ => .pure none

theorem with_operations_answer {Answer : Type} (snapshot : Snapshot)
    (body : Operations → Program ScopedInferenceExpansion.Key ScopedInferenceExpansion.Answer (Option Answer)) :
    (run snapshot.read (withOperations body)).answer =
      (run (ScopedInferenceExpansion.read snapshot.source snapshot.external) (body snapshot.operations)).answer := by
  simp [withOperations, run, Snapshot.read, substitute_observation, liftPrimitive]

theorem policy_is_read {Answer : Type} (snapshot : Snapshot)
    (body : Operations → Program ScopedInferenceExpansion.Key ScopedInferenceExpansion.Answer (Option Answer)) :
    (Key.operations, Readout.operations snapshot.operations) ∈ (run snapshot.read (withOperations body)).reads := by
  exact List.mem_cons_self

noncomputable def inquiry (scope : List String) :
    HEApplicabilityReadTransport.InferenceProgram Key Readout :=
  fun bindings subject expected =>
    withOperations (fun ops => ScopedInferenceExpansion.inquiry ops scope bindings subject expected)

theorem inquiry_exact (snapshot : Snapshot) (scope : List String) (bindings : Bindings)
    (subject expected : Atom) (inferred : List HEOrderedApplicability.Inferred) :
    freshInference (inquiry scope) snapshot.read bindings subject expected inferred ↔
      ScopedInferenceExpansion.resolvedLookup snapshot.operations snapshot.source snapshot.external scope
        bindings subject expected inferred := by
  have equal := with_operations_answer snapshot
    (fun ops => ScopedInferenceExpansion.inquiry ops scope bindings subject expected)
  change (run snapshot.read (withOperations _)).answer = some inferred ↔ _
  rw [equal]
  exact ScopedInferenceExpansion.fresh_inquiry_is_resolved_inference snapshot.operations snapshot.source snapshot.external
    scope bindings subject expected inferred

/-- Validating a former call at a new snapshot does not require all source
contents to stay fixed. It does require every observed primitive reply and
the operations used to resolve that reply to be current. -/
theorem validated_live_reports {Context World Class : Type} [DecidableEq Class] {steps : Nat}
    (policy : Policy) (snapshots : Cut steps → Snapshot) (classify : Key → Class) (version : Cut steps → Class → Nat)
    {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => (snapshots time).read) classify version)
    (ordered : earlier ≤ later) (env : WorldEnvironment Context World) (label : Context)
    (site : CallSite) (value : Spec.Eval.Entry.Value) (before after : World) (reports : List Result)
    (ran : HEOrderedApplicability.WorldRun (fun scope _ => HEOrderedApplicability.singletonReadings policy
      (validatedInference (inquiry scope) (fun time => (snapshots time).read) classify version earlier later))
      env label site value before reports after) :
    HEOrderedApplicability.WorldRun (fun scope _ => HEOrderedApplicability.singletonReadings policy
      (ScopedInferenceExpansion.resolvedLookup (snapshots later).operations (snapshots later).source
        (snapshots later).external scope)) env label site value before reports after := by
  refine HEApplicabilityReadTransport.moveWorldRun env label site value before after reports
    (HEApplicabilityReadTransport.Supports.uniform ?_) ran
  intro bindings subject expected inferred used
  exact (inquiry_exact (snapshots later) site.typeScope bindings subject expected inferred).mp
    (HEApplicabilityReadTransport.validated_inference_sound (inquiry site.typeScope) _ classify version
      discipline ordered used)

namespace Examples

open NativeTypeRecursiveControls (world row source)
open TypeReadSupply (Supply)

def a : Atom := .symbol "A"
def b : Atom := .symbol "B"

def sourceTypes : Source := { source with
  rows := [row "first" (.expression [.symbol "->", a]), row "second" (.expression [.symbol "->", b])] }

def starting : Supply := ⟨["caller"], 0⟩

def returnTypes (name : String) (operations : Operations) :
    Program ScopedInferenceExpansion.Key ScopedInferenceExpansion.Answer (Option (List Atom)) :=
  map (fun answer => match answer.1 with
    | some (.types types) => some types
    | _ => none)
    (ScopedInferenceExpansion.expand operations 4 (.infer true (.expression [.symbol name])) starting)

def observeReturns (name : String) : Program Key Readout (Option (List Atom)) :=
  withOperations (returnTypes name)

def operations (normalize : Atom → Atom) : Operations := TypeScopeMatcher.ops world normalize (fun _ => [])

def atPolicy (normalize : Atom → Atom) : Snapshot := ⟨operations normalize, sourceTypes, world⟩

theorem return_policy_reaches_both_nullary_arrows (normalize : Atom → Atom) :
    (run (atPolicy normalize).read (observeReturns "first")).answer = some [normalize a] ∧
      (run (atPolicy normalize).read (observeReturns "second")).answer = some [normalize b] := by
  constructor <;>
    rw [observeReturns, with_operations_answer] <;>
    cbv

def equalities : List Atom := [(Atoms.Content.equation .indifferent a b []).syntax]

theorem equation_changes_a_type_family_without_changing_primitive_reads (rank : Atom → Nat) :
    let before := atPolicy id
    let after := atPolicy (AtomEquations.print equalities rank)
    let observed := fun name => run before.read (observeReturns name)
    (∃ name : String, (observed name).answer ≠ (run after.read (observeReturns name)).answer) ∧
      ∀ name, Agrees after.read ((observed name).reads.filter (fun read => read.1 != .operations)) ∧
        ¬Agrees after.read (observed name).reads := by
  have declared : AtomEquations.Generator equalities a b :=
    ⟨.indifferent, b, [], List.mem_cons_self, List.mem_cons_self⟩
  have joined := (AtomEquations.same_print_iff equalities rank a b).mpr (AtomEquations.authored declared)
  have distinct : a ≠ b := by decide
  have changed : a ≠ AtomEquations.print equalities rank a ∨ b ≠ AtomEquations.print equalities rank b := by
    by_cases same : a = AtomEquations.print equalities rank a
    · exact Or.inr fun other => distinct (same.trans (joined.trans other.symm))
    · exact Or.inl same
  have answers := return_policy_reaches_both_nullary_arrows (AtomEquations.print equalities rank)
  have plain := return_policy_reaches_both_nullary_arrows id
  constructor
  · rcases changed with left | right
    · refine ⟨"first", ?_⟩
      dsimp only
      rw [plain.1, answers.1]
      exact fun same => left (List.cons.inj (Option.some.inj same)).1
    · refine ⟨"second", ?_⟩
      dsimp only
      rw [plain.2, answers.2]
      exact fun same => right (List.cons.inj (Option.some.inj same)).1
  · intro name
    constructor
    · intro read present
      obtain ⟨seen, primitive⟩ := List.mem_filter.mp present
      rcases read with ⟨key, response⟩
      cases key with
      | operations => simp at primitive
      | primitive request =>
        have held := run_agrees _ (observeReturns name) (.primitive request, response) seen
        exact held
    · intro all
      have same := all (.operations, .operations (atPolicy id).operations)
        (policy_is_read (atPolicy id) (returnTypes name))
      change Readout.operations (atPolicy (AtomEquations.print equalities rank)).operations =
        Readout.operations (atPolicy id).operations at same
      have sameOps := Readout.operations.inj same
      have sameNormalize := congrArg (fun ops : Operations => ops.normalize) sameOps
      change AtomEquations.print equalities rank = id at sameNormalize
      exact distinct (by rw [sameNormalize] at joined; exact joined)

end Examples

#print axioms with_operations_answer
#print axioms policy_is_read
#print axioms validated_live_reports
#print axioms Examples.return_policy_reaches_both_nullary_arrows
#print axioms Examples.equation_changes_a_type_family_without_changing_primitive_reads

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedInferencePolicy
