-- SPDX-License-Identifier: Apache-2.0

/-
Module: Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologRecursiveCallPayloadBridge
Purpose: Interpret one active recursive-call payload through the shared
  cumulative residual-MGU representative rather than requiring identical
  carried substitution orientation.
Trusted boundary: none
Main exports:
  AlphaTermsSupported,
  MaterializedCallAgreesWith,
  AlphaCumulativeResidualVariantAgreesOn.applyTerms,
  AlphaCumulativeResidualVariantAgreesOn.applyOutputLast,
  NormalizedAlphaGoalsAgree.localCallHead,
  TaskPayloadAgrees.applyLocalCall
-/
module

public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.PrologOrdinaryStepBridge


@[expose] public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Subst)
open PeTTaSpec.PrologCore
open PeTTaSpec.PrologCore.Canonical
open PeTTaSpec.PrologCore.OpenSubstitution
open PeTTaSpec.PrologCore.Resolver
open PrologGoalAlpha
open PrologCallPayloadBridge
open PrologMguBridge
open PrologMguComposition
open PrologMguOpenAgreement
open PrologMguTopology
open PrologMguVariant
open PrologOrdinaryStepBridge
open PrologPrefilterBridge
open PrologStateBridge

/-!
After one or more clause-head MGUs, the independent and executable
association lists may orient a residual alias in opposite directions.
`NormalizedCallAgrees` is consequently too syntactic for recursive calls:
applying the independently chosen association list need not give the exact
runtime atom spelling.

The cumulative payload already stores one hidden semantic representative
which interprets the executable substitution.  This module lifts that
single representative through every leaf of an output-last call.  The
support premise is occurrence-sensitive, so an unrelated live alpha link
cannot certify an active query variable.
-/

/-- Every alpha link traversed by every term in one ordered payload is
present in the observable cumulative support. -/
def AlphaTermsSupported
    (alpha support : List (LogicVar × String))
    (terms : List Term) : Prop :=
  ∀ term, term ∈ terms →
    AlphaTreeSupported alpha support (Term.denote term)

/-- Apply one already-selected cumulative representative to an entire
ordered payload.

Unlike the existential wrapper below, this theorem cannot reselect a
different residual orientation: the representative is an input and remains
fixed across every `Forall₂` leaf. -/
theorem AlphaCumulativeResidualVariantAgreesOnWith.applyTerms
    {alpha support : List (LogicVar × String)}
    {canonical representative : TreeSubstitution}
    {referenceBase : Substitution} {runtime : Subst}
    (cumulative :
      AlphaCumulativeResidualVariantAgreesOnWith
        alpha support canonical referenceBase runtime representative)
    {references : List Term} {executables : List Atom}
    (leaves : AlphaTermsAgree alpha references executables)
    (supported : AlphaTermsSupported alpha support references) :
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (representative ++ Substitution.denote referenceBase)
            (Term.denote term))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom))
      references executables := by
  induction leaves with
  | nil =>
      exact .nil
  | cons head tail inductionHypothesis =>
      exact .cons
        (canonicalRuntimeAgrees_apply_on
          (AlphaTermAgrees.canonicalRuntimeAgrees head)
          cumulative.valuation (supported _ (by simp)))
        (inductionHypothesis
          (fun term member => supported term (by simp [member])))

/-- Output-last specialization with a fixed cumulative representative. -/
theorem AlphaCumulativeResidualVariantAgreesOnWith.applyOutputLast
    {alpha support : List (LogicVar × String)}
    {canonical representative : TreeSubstitution}
    {referenceBase : Substitution} {runtime : Subst}
    (cumulative :
      AlphaCumulativeResidualVariantAgreesOnWith
        alpha support canonical referenceBase runtime representative)
    {referenceArguments : List Term} {referenceResult : Term}
    {executableArguments : List Atom} {executableResult : Atom}
    (arguments :
      AlphaTermsAgree alpha referenceArguments executableArguments)
    (result :
      AlphaTermAgrees alpha referenceResult executableResult)
    (supported :
      AlphaTermsSupported alpha support
        (referenceArguments ++ [referenceResult])) :
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (representative ++ Substitution.denote referenceBase)
            (Term.denote term))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom))
      (referenceArguments ++ [referenceResult])
      (executableArguments ++ [executableResult]) :=
  Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOnWith.applyTerms
    cumulative (AlphaTermsAgree.append_singleton arguments result) supported

/-- A cumulative residual variant applies one shared hidden representative
to an entire ordered source/runtime payload.

The representative is chosen once outside the `Forall₂`; it cannot vary by
argument.  This is the load-bearing distinction from applying a
single-term existential independently at every leaf. -/
theorem AlphaCumulativeResidualVariantAgreesOn.applyTerms
    {alpha support : List (LogicVar × String)}
    {canonical : TreeSubstitution} {referenceBase : Substitution}
    {runtime : Subst}
    (cumulative :
      AlphaCumulativeResidualVariantAgreesOn
        alpha support canonical referenceBase runtime)
    {references : List Term} {executables : List Atom}
    (leaves : AlphaTermsAgree alpha references executables)
    (supported : AlphaTermsSupported alpha support references) :
    ∃ representative : TreeSubstitution,
      TreeSubstitutionVariants
        (canonical ++ Substitution.denote referenceBase)
        (representative ++ Substitution.denote referenceBase) ∧
      TreeSubstitutionVariablesSatisfy
        (AlphaCovers alpha) representative ∧
      List.Forall₂
        (fun term atom =>
          CanonicalRuntimeAgrees alpha
            (TreeSubstitution.apply
              (representative ++ Substitution.denote referenceBase)
              (Term.denote term))
            (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom))
        references executables := by
  rcases cumulative with
    ⟨representative, variants, _canonicalTopological,
      representativeCovered, _runtimeTopological, valuation⟩
  refine ⟨representative, variants, representativeCovered, ?_⟩
  induction leaves with
  | nil =>
      exact .nil
  | cons head tail inductionHypothesis =>
      exact .cons
        (canonicalRuntimeAgrees_apply_on
          (AlphaTermAgrees.canonicalRuntimeAgrees head)
          valuation (supported _ (by simp)))
        (inductionHypothesis
          (fun term member => supported term (by simp [member])))

/-- Output-last specialization used by the local resolver.  Inputs and the
result share one cumulative representative and retain exact order. -/
theorem AlphaCumulativeResidualVariantAgreesOn.applyOutputLast
    {alpha support : List (LogicVar × String)}
    {canonical : TreeSubstitution} {referenceBase : Substitution}
    {runtime : Subst}
    (cumulative :
      AlphaCumulativeResidualVariantAgreesOn
        alpha support canonical referenceBase runtime)
    {referenceArguments : List Term} {referenceResult : Term}
    {executableArguments : List Atom} {executableResult : Atom}
    (arguments :
      AlphaTermsAgree alpha referenceArguments executableArguments)
    (result :
      AlphaTermAgrees alpha referenceResult executableResult)
    (supported :
      AlphaTermsSupported alpha support
        (referenceArguments ++ [referenceResult])) :
    ∃ representative : TreeSubstitution,
      TreeSubstitutionVariants
        (canonical ++ Substitution.denote referenceBase)
        (representative ++ Substitution.denote referenceBase) ∧
      TreeSubstitutionVariablesSatisfy
        (AlphaCovers alpha) representative ∧
      List.Forall₂
        (fun term atom =>
          CanonicalRuntimeAgrees alpha
            (TreeSubstitution.apply
              (representative ++ Substitution.denote referenceBase)
              (Term.denote term))
            (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom))
        (referenceArguments ++ [referenceResult])
        (executableArguments ++ [executableResult]) :=
  Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOn.applyTerms
    cumulative (AlphaTermsAgree.append_singleton arguments result) supported

/-- Inverting a normalized source call against an executable *local-call*
head recovers the exact output-last leaf agreement.

The executable shape is a premise.  This is intentional: independent source
syntax has only `Goal.call`, while the compiler may translate that syntax to
local `.call`, imported `.bin`, or specialized `.spread`.  Ownership is not
smuggled into the source constructor. -/
theorem NormalizedAlphaGoalsAgree.localCallHead
    {alpha : List (LogicVar × String)} {barrier : Nat}
    {predicate : String} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {references : List PeTTaSpec.PrologCore.Goal}
    {executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal}
    (agreement :
      NormalizedAlphaGoalsAgree alpha barrier
        (.call predicate referencePayload :: references)
        (.call predicate executableArguments executableResult ::
          executables)) :
    ∃ referenceArguments referenceResult,
      referencePayload = referenceArguments ++ [referenceResult] ∧
        AlphaTermsAgree alpha referenceArguments executableArguments ∧
        AlphaTermAgrees alpha referenceResult executableResult ∧
        NormalizedAlphaGoalsAgree alpha barrier references executables := by
  cases agreement with
  | cons head tail =>
      cases head with
      | definedCall arguments result =>
          exact ⟨_, _, rfl, arguments, result, tail⟩

/-- An active task payload interprets all leaves of a recursive call through
the same hidden cumulative representative.  No equality between the source
and executable carried association lists is asserted. -/
theorem TaskPayloadAgrees.applyLocalCall
    {alpha support : List (LogicVar × String)} {barrier : Nat}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {predicate : String} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {references : List PeTTaSpec.PrologCore.Goal}
    {executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal}
    (payload :
      TaskPayloadAgrees alpha support barrier canonical referenceBase current
        runtime
        (.call predicate referencePayload :: references)
        (.call predicate executableArguments executableResult ::
          executables))
    (supported :
      AlphaTermsSupported alpha support referencePayload) :
    ∃ referenceArguments referenceResult representative,
      referencePayload = referenceArguments ++ [referenceResult] ∧
        TreeSubstitutionVariants
          (canonical ++ Substitution.denote referenceBase)
          (representative ++ Substitution.denote referenceBase) ∧
        TreeSubstitutionVariablesSatisfy
          (AlphaCovers alpha) representative ∧
        List.Forall₂
          (fun term atom =>
            CanonicalRuntimeAgrees alpha
              (TreeSubstitution.apply
                (representative ++ Substitution.denote referenceBase)
                (Term.denote term))
              (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom))
          referencePayload
          (executableArguments ++ [executableResult]) := by
  rcases
      NormalizedAlphaGoalsAgree.localCallHead payload.control with
    ⟨referenceArguments, referenceResult, payloadShape,
      arguments, result, _tail⟩
  subst referencePayload
  obtain ⟨representative, variants, representativeCovered, leaves⟩ :=
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOn.applyOutputLast
      payload.valuation arguments result supported
  exact
    ⟨referenceArguments, referenceResult, representative, rfl,
      variants, representativeCovered, leaves⟩

/-! ## Representation-independent normalized calls -/

/-- A normalized local-call payload interpreted through one semantic
representative of the carried source substitution.

Unlike `NormalizedCallAgrees`, this relation does not require the
independent ordered MGU and the executable MGU to choose the same residual
alias orientation.  The representative is selected once for the whole
ordered output-last payload, and mutual factorization keeps it tied to the
actual source cursor binding. -/
def RepresentativeNormalizedCallAgrees
    (alpha : List (LogicVar × String))
    (cursor : PreparedCursor) (argsv : List Atom) (resv : Atom) : Prop :=
  ∃ residualRepresentative : TreeSubstitution,
    ∃ olderBase : Substitution,
    TreeSubstitutionVariants
        (Substitution.denote cursor.bindings)
        (residualRepresentative ++ Substitution.denote olderBase) ∧
    TreeSubstitutionVariablesSatisfy
      (AlphaCovers alpha) residualRepresentative ∧
    (∀ entry, entry ∈ olderBase → entry ∈ cursor.bindings) ∧
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (residualRepresentative ++ Substitution.denote olderBase)
            (Term.denote term))
          atom)
      cursor.arguments (argsv ++ [resv])

/-- The normalized-call relation with its residual representative and older
source base selected explicitly.

This certificate is the coherence token carried from the active task through
call opening, rejected-prefix scanning, retained-clause activation, and body
continuation.  Keeping both witnesses as parameters prevents two independent
existential eliminations from choosing semantically variant but incompatible
orientations. -/
structure RepresentativeNormalizedCallAgreesWith
    (alpha : List (LogicVar × String))
    (cursor : PreparedCursor) (argsv : List Atom) (resv : Atom)
    (residualRepresentative : TreeSubstitution)
    (olderBase : Substitution) : Prop where
  variants :
    TreeSubstitutionVariants
      (Substitution.denote cursor.bindings)
      (residualRepresentative ++ Substitution.denote olderBase)
  residualCovered :
    TreeSubstitutionVariablesSatisfy
      (AlphaCovers alpha) residualRepresentative
  olderBaseIncluded :
    ∀ entry, entry ∈ olderBase → entry ∈ cursor.bindings
  arguments :
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (residualRepresentative ++ Substitution.denote olderBase)
            (Term.denote term))
          atom)
      cursor.arguments (argsv ++ [resv])

/-- One materialized local-call head interpreted through an explicit residual
representative.

This is deliberately indexed by the source binding and payload rather than a
`PreparedCursor`.  It records the semantic object actually consumed by the
next resolver: source terms interpreted through the chosen representative,
paired with runtime atoms *after* the current executable substitution has
been applied.  Consequently it neither requires every variable in the raw
source syntax to belong to an older observable support nor permits a later
phase to reselect a variant residual orientation. -/
structure MaterializedCallAgreesWith
    (alpha : List (LogicVar × String))
    (referenceBindings : Substitution) (referencePayload : List Term)
    (materializedArguments : List Atom) (materializedResult : Atom)
    (residualRepresentative : TreeSubstitution)
    (olderBase : Substitution) : Prop where
  variants :
    TreeSubstitutionVariants
      (Substitution.denote referenceBindings)
      (residualRepresentative ++ Substitution.denote olderBase)
  residualCovered :
    TreeSubstitutionVariablesSatisfy
      (AlphaCovers alpha) residualRepresentative
  olderBaseIncluded :
    ∀ entry, entry ∈ olderBase → entry ∈ referenceBindings
  arguments :
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (residualRepresentative ++ Substitution.denote olderBase)
            (Term.denote term))
          atom)
      referencePayload (materializedArguments ++ [materializedResult])

/-- A selected primitive-unification residual transports an already
materialized recursive-call head without reintroducing raw source support.

The executable residual is applied through its unrestricted alpha valuation;
the literal representative orientation is extended syntactically, while the
source side uses the exact selected result substitution. -/
theorem MaterializedCallAgreesWith.afterSelectedUnify
    {alpha support : List (LogicVar × String)}
    {canonical representative : TreeSubstitution}
    {referenceBase current : Substitution} {runtime : Subst}
    {sourceLeft sourceRight runtimeLeft runtimeRight : Term}
    {executableLeft executableRight : Atom}
    {result : Substitution}
    {sourceExtension executableExtension : TreeSubstitution}
    {generated installed : Subst}
    {referencePayload : List Term} {executableArguments : List Atom}
    {executableResult : Atom}
    (materialized :
      MaterializedCallAgreesWith alpha current referencePayload
        (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult) representative referenceBase)
    (selected :
      SelectedUnifySuccessData alpha support canonical representative
        referenceBase current runtime sourceLeft sourceRight runtimeLeft
        runtimeRight executableLeft executableRight result sourceExtension
        executableExtension generated installed) :
    MaterializedCallAgreesWith alpha result referencePayload
      (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst installed))
      (Mettapedia.Languages.MeTTa.PLeaTTa.subst installed executableResult)
      (executableExtension ++ representative) referenceBase := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      selected.topExact.successorVariants
  · exact treeSubstitutionVariablesSatisfy_append
      selected.topExact.executableExtensionCovered
      materialized.residualCovered
  · intro entry member
    rw [selected.topExact.sourceConcreteResultShape]
    exact List.mem_append.mpr
      (Or.inr (materialized.olderBaseIncluded entry member))
  · have transported :
        List.Forall₂
          (fun term atom =>
            CanonicalRuntimeAgrees alpha
              (TreeSubstitution.apply
                ((executableExtension ++ representative) ++
                  Substitution.denote referenceBase)
                (Term.denote term))
              (Mettapedia.Languages.MeTTa.PLeaTTa.subst generated atom))
          referencePayload
          (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime) ++
            [Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult]) := by
      exact materialized.arguments.imp (by
        intro term atom agreement
        have lifted := canonicalRuntimeAgrees_apply agreement
          selected.topExact.generatedValuation
        simpa only [List.append_assoc,
          TreeSubstitution.apply_append] using lifted)
    have mapped := List.forall₂_map_right_iff.mpr transported
    have installedArguments :
        executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst installed) =
          executableArguments.map
            (fun atom =>
              Mettapedia.Languages.MeTTa.PLeaTTa.subst generated (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom)) := by
      apply List.map_congr_left
      intro atom _member
      exact selected.subst_installed_eq_generated_after_runtime atom
    rw [installedArguments,
      selected.subst_installed_eq_generated_after_runtime executableResult]
    simpa only [List.map_append, List.map_singleton, List.map_map,
      Function.comp_def] using mapped

/-- Trimming an installed runtime around an executable call leaves that
call's materialized arguments and result unchanged.

The exact call occurrence is load-bearing: it supplies every trim-root fact
used below, so an unrelated runtime atom cannot be smuggled through. -/
theorem MaterializedCallAgreesWith.trimFor
    {alpha : List (LogicVar × String)}
    {referenceBindings : Substitution} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {residualRepresentative : TreeSubstitution}
    {olderBase : Substitution} {runtime : Subst}
    (materialized :
      MaterializedCallAgreesWith alpha referenceBindings referencePayload
        (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult) residualRepresentative
        olderBase)
    (goals : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal) (qterm : Atom)
    (topological : Nonempty (Mettapedia.Languages.MeTTa.PLeaTTa.SubstTopological runtime))
    (predicate : String)
    (callMember :
      Mettapedia.Languages.MeTTa.PLeaTTa.Goal.call predicate executableArguments executableResult ∈
        goals) :
    MaterializedCallAgreesWith alpha referenceBindings referencePayload
      (executableArguments.map
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst (Mettapedia.Languages.MeTTa.PLeaTTa.trimFor goals qterm runtime)))
      (Mettapedia.Languages.MeTTa.PLeaTTa.subst (Mettapedia.Languages.MeTTa.PLeaTTa.trimFor goals qterm runtime) executableResult)
      residualRepresentative olderBase := by
  obtain ⟨topological⟩ := topological
  have preserved (atom : Atom)
      (atomMember : atom ∈ executableResult :: executableArguments) :
      Mettapedia.Languages.MeTTa.PLeaTTa.subst (Mettapedia.Languages.MeTTa.PLeaTTa.trimFor goals qterm runtime) atom =
        Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime atom := by
    exact Mettapedia.Languages.MeTTa.PLeaTTa.subst_trimFor_eq_of_topological goals qterm runtime
      topological atom (by
        intro name nameMember
        exact Mettapedia.Languages.MeTTa.PLeaTTa.isTrimRoot_call_atom_of_mem goals qterm predicate
          executableArguments executableResult atom name callMember atomMember
          nameMember)
  have argumentsPreserved :
      executableArguments.map
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst (Mettapedia.Languages.MeTTa.PLeaTTa.trimFor goals qterm runtime)) =
        executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime) := by
    apply List.map_congr_left
    intro atom member
    exact preserved atom (by simp [member])
  have resultPreserved :
      Mettapedia.Languages.MeTTa.PLeaTTa.subst (Mettapedia.Languages.MeTTa.PLeaTTa.trimFor goals qterm runtime) executableResult =
        Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult :=
    preserved executableResult (by simp)
  rw [argumentsPreserved, resultPreserved]
  exact materialized

/-- Every local-call head exposed by one activated source/executable body is
materialized through the same explicit residual representative.

This relation does not require fresh clause-local variables to enter the
caller's fixed observable support.  It records only the exact head currently
consumed by recursive resolution, after both carried substitutions have been
applied. -/
def MaterializedLocalCallHeadsAgreeWith
    (alpha : List (LogicVar × String))
    (referenceBindings : Substitution)
    (references : List PeTTaSpec.PrologCore.Goal)
    (executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal)
    (runtime : Subst) (residualRepresentative : TreeSubstitution)
    (olderBase : Substitution) : Prop :=
  ∀ {predicate : String} {referencePayload : List Term}
      {referenceRest : List PeTTaSpec.PrologCore.Goal}
      {executableArguments : List Atom} {executableResult : Atom}
      {executableRest : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal},
    references = .call predicate referencePayload :: referenceRest →
    executables =
      .call predicate executableArguments executableResult :: executableRest →
    MaterializedCallAgreesWith alpha referenceBindings referencePayload
      (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
      (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult) residualRepresentative
      olderBase

/-- Installing the exact source binding and payload into a cursor turns a
materialized-head certificate into the normalized cursor relation without
changing its representative. -/
theorem MaterializedCallAgreesWith.toRepresentativeNormalizedCallAgreesWith
    {alpha : List (LogicVar × String)}
    {referenceBindings : Substitution} {referencePayload : List Term}
    {materializedArguments : List Atom} {materializedResult : Atom}
    {residualRepresentative : TreeSubstitution}
    {olderBase : Substitution}
    (agreement :
      MaterializedCallAgreesWith alpha referenceBindings referencePayload
        materializedArguments materializedResult residualRepresentative
        olderBase)
    (cursor : PreparedCursor)
    (cursorArguments : cursor.arguments = referencePayload)
    (cursorBindings : cursor.bindings = referenceBindings) :
    RepresentativeNormalizedCallAgreesWith alpha cursor
      materializedArguments materializedResult residualRepresentative
      olderBase := by
  subst referencePayload
  subst referenceBindings
  exact
    ⟨agreement.variants, agreement.residualCovered,
      agreement.olderBaseIncluded, agreement.arguments⟩

/-- Forgetting the selected witnesses recovers the original semantic call
relation. -/
theorem RepresentativeNormalizedCallAgreesWith.weak
    {alpha : List (LogicVar × String)}
    {cursor : PreparedCursor} {argsv : List Atom} {resv : Atom}
    {residualRepresentative : TreeSubstitution}
    {olderBase : Substitution}
    (agreement :
      RepresentativeNormalizedCallAgreesWith alpha cursor argsv resv
        residualRepresentative olderBase) :
    RepresentativeNormalizedCallAgrees alpha cursor argsv resv :=
  ⟨residualRepresentative, olderBase, agreement.variants,
    agreement.residualCovered, agreement.olderBaseIncluded,
    agreement.arguments⟩

/-- Every semantic normalized-call relation exposes one exact witness
package. -/
theorem RepresentativeNormalizedCallAgrees.existsWith
    {alpha : List (LogicVar × String)}
    {cursor : PreparedCursor} {argsv : List Atom} {resv : Atom}
    (agreement :
      RepresentativeNormalizedCallAgrees alpha cursor argsv resv) :
    ∃ residualRepresentative olderBase,
      RepresentativeNormalizedCallAgreesWith alpha cursor argsv resv
        residualRepresentative olderBase := by
  rcases agreement with
    ⟨residualRepresentative, olderBase, variants, residualCovered,
      olderBaseIncluded, arguments⟩
  exact
    ⟨residualRepresentative, olderBase,
      ⟨variants, residualCovered, olderBaseIncluded, arguments⟩⟩

/-- Barrier-independent evidence carried by the head of one active local
call.

The clause resolver needs the call's ordered argument/result agreement and
the shared cumulative valuation, but it must not assume that the caller
continuation uses the cut barrier allocated for the callee.  Keeping the
tail out of this structure makes that accidental retagging unrepresentable:
the caller continuation remains related separately at its own barrier. -/
structure LocalCallPayloadAgrees
    (alpha support : List (LogicVar × String))
    (canonical : TreeSubstitution) (referenceBase current : Substitution)
    (runtime : Subst)
    (referencePayload : List Term)
    (executableArguments : List Atom) (executableResult : Atom) : Prop where
  alphaShared : SharedRuntimeAlpha alpha
  canonicalWellFormed : canonical.WellFormed
  bindingShape :
    current = TreeSubstitution.reify canonical ++ referenceBase
  callHead :
    ∃ referenceArguments referenceResult,
      referencePayload = referenceArguments ++ [referenceResult] ∧
      AlphaTermsAgree alpha referenceArguments executableArguments ∧
      AlphaTermAgrees alpha referenceResult executableResult
  valuation :
    AlphaCumulativeResidualVariantAgreesOn
      alpha support canonical referenceBase runtime

/-- Project one whole-task payload to the barrier-independent evidence at its
local-call head.  The continuation proof is deliberately not retained. -/
theorem TaskPayloadAgrees.localCallPayload
    {alpha support : List (LogicVar × String)} {barrier : Nat}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {predicate : String} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {references : List PeTTaSpec.PrologCore.Goal}
    {executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal}
    (payload :
      TaskPayloadAgrees alpha support barrier canonical referenceBase current
        runtime
        (.call predicate referencePayload :: references)
        (.call predicate executableArguments executableResult ::
          executables)) :
    LocalCallPayloadAgrees alpha support canonical referenceBase current
      runtime referencePayload executableArguments executableResult := by
  obtain
    ⟨referenceArguments, referenceResult, payloadShape,
      arguments, result, _tail⟩ :=
    NormalizedAlphaGoalsAgree.localCallHead payload.control
  exact
    ⟨payload.alphaShared, payload.canonicalWellFormed, payload.bindingShape,
      ⟨referenceArguments, referenceResult, payloadShape, arguments, result⟩,
      payload.valuation⟩

/-- A raw supported head can be materialized once under the task's selected
cumulative representative.

This theorem is the compatibility producer for existing callers.  Later
recursive activations may construct `MaterializedCallAgreesWith` directly
from their fresh clause-body agreement, avoiding the strictly stronger raw
`AlphaTermsSupported` premise. -/
theorem LocalCallPayloadAgrees.materializedCallAgreesWith
    {alpha support : List (LogicVar × String)}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    (payload :
      LocalCallPayloadAgrees alpha support canonical referenceBase current
        runtime referencePayload executableArguments executableResult)
    (supported :
      AlphaTermsSupported alpha support referencePayload) :
    ∃ representative,
      AlphaCumulativeResidualVariantAgreesOnWith
        alpha support canonical referenceBase runtime representative ∧
      MaterializedCallAgreesWith alpha current referencePayload
        (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult) representative
        referenceBase := by
  obtain
    ⟨referenceArguments, referenceResult, payloadShape,
      arguments, result⟩ :=
    payload.callHead
  obtain ⟨representative, cumulative⟩ :=
    payload.valuation.existsWith
  have supportedOutput :
      AlphaTermsSupported alpha support
        (referenceArguments ++ [referenceResult]) := by
    simpa only [payloadShape] using supported
  have leaves :=
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOnWith.applyOutputLast
      cumulative arguments result supportedOutput
  refine ⟨representative, cumulative, ?_⟩
  refine
    ⟨?_, cumulative.representativeCovered, ?_, ?_⟩
  · rw [payload.bindingShape, Substitution.denote_append,
      TreeSubstitution.denote_reify payload.canonicalWellFormed]
    exact cumulative.variants
  · intro entry member
    rw [payload.bindingShape]
    simp [member]
  · rw [payloadShape]
    simpa only [List.map_append, List.map_singleton] using
      (List.forall₂_map_right_iff.mpr leaves)

/-- A head-only local-call payload selects one cumulative representative
which simultaneously certifies the carried valuation and the normalized
recursive-call arguments.

No cut-barrier parameter appears in the statement: resolving a call head is
independent of the caller tail's control delimiter. -/
theorem LocalCallPayloadAgrees.representativeNormalizedCallAgreesWith
    {alpha support : List (LogicVar × String)}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    (payload :
      LocalCallPayloadAgrees alpha support canonical referenceBase current
        runtime referencePayload executableArguments executableResult)
    (supported :
      AlphaTermsSupported alpha support referencePayload)
    (cursor : PreparedCursor)
    (cursorArguments : cursor.arguments = referencePayload)
    (cursorBindings : cursor.bindings = current) :
    ∃ representative,
      AlphaCumulativeResidualVariantAgreesOnWith
        alpha support canonical referenceBase runtime representative ∧
      RepresentativeNormalizedCallAgreesWith alpha cursor
        (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult)
        representative referenceBase := by
  obtain ⟨representative, cumulative, materialized⟩ :=
    payload.materializedCallAgreesWith supported
  exact
    ⟨representative, cumulative,
      materialized.toRepresentativeNormalizedCallAgreesWith cursor
        cursorArguments cursorBindings⟩

/-- A live task selects one cumulative representative which simultaneously
certifies its carried valuation and the exact normalized recursive-call
payload.

This is stronger than separately invoking `cumulativeVariants` and
`representativeNormalizedCallAgrees`: both conclusions expose the very same
`representative`, so later head and body proofs cannot silently change alias
orientation between phases. -/
theorem TaskPayloadAgrees.representativeNormalizedCallAgreesWith
    {alpha support : List (LogicVar × String)} {barrier : Nat}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {predicate : String} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {references : List PeTTaSpec.PrologCore.Goal}
    {executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal}
    (payload :
      TaskPayloadAgrees alpha support barrier canonical referenceBase current
        runtime
        (.call predicate referencePayload :: references)
        (.call predicate executableArguments executableResult ::
          executables))
    (supported :
      AlphaTermsSupported alpha support referencePayload)
    (cursor : PreparedCursor)
    (cursorArguments : cursor.arguments = referencePayload)
    (cursorBindings : cursor.bindings = current) :
    ∃ representative,
      AlphaCumulativeResidualVariantAgreesOnWith
        alpha support canonical referenceBase runtime representative ∧
      RepresentativeNormalizedCallAgreesWith alpha cursor
        (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult)
        representative referenceBase := by
  exact
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.LocalCallPayloadAgrees.representativeNormalizedCallAgreesWith
      (Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.TaskPayloadAgrees.localCallPayload
        payload)
      supported cursor cursorArguments cursorBindings

/-- Pointwise syntactic alpha agreement after applying a source
substitution embeds into the representative relation with that exact
source substitution as its own representative. -/
theorem AlphaTermsAgree.appliedCanonicalRuntimeAgrees
    {alpha : List (LogicVar × String)}
    {bindings : Substitution}
    {references : List Term} {executables : List Atom}
    (agreement :
      AlphaTermsAgree alpha
        (bindings.applyTerms references) executables) :
    List.Forall₂
      (fun term atom =>
        CanonicalRuntimeAgrees alpha
          (TreeSubstitution.apply
            (Substitution.denote bindings) (Term.denote term))
          atom)
      references executables := by
  induction references generalizing executables with
  | nil =>
      simp only [Substitution.applyTerms_empty] at agreement
      cases agreement
      exact .nil
  | cons term terms inductionHypothesis =>
      simp only [Substitution.applyTerms_cons] at agreement
      cases agreement with
      | cons head tail =>
          exact .cons
            (by
              rw [← Substitution.denote_applyTerm]
              exact
                Mettapedia.Languages.MeTTa.PLeaTTa.PrologPrefilterBridge.AlphaTermAgrees.canonicalRuntimeAgrees
                  head)
            (inductionHypothesis tail)

/-- The original syntactic call relation is a strict special case of the
semantic representative relation. -/
theorem NormalizedCallAgrees.representative
    {alpha : List (LogicVar × String)}
    {cursor : PreparedCursor} {argsv : List Atom} {resv : Atom}
    (agreement :
      NormalizedCallAgrees alpha cursor argsv resv) :
    RepresentativeNormalizedCallAgrees alpha cursor argsv resv :=
  ⟨[], cursor.bindings, by simp [TreeSubstitutionVariants.refl],
    by
      intro entry member
      simp at member,
    fun _ member => member,
    by
      simpa using
        Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaTermsAgree.appliedCanonicalRuntimeAgrees
          agreement.arguments⟩

/-- A recursive local call in an active task constructs the semantic
normalized-call relation at the exact runtime values inspected by the
resolver prefilter.

The source cursor equalities are the only connection requested from call
opening.  Residual orientation remains hidden behind the representative
already supplied by `TaskPayloadAgrees.applyLocalCall`. -/
theorem TaskPayloadAgrees.representativeNormalizedCallAgrees
    {alpha support : List (LogicVar × String)} {barrier : Nat}
    {canonical : TreeSubstitution} {referenceBase current : Substitution}
    {runtime : Subst}
    {predicate : String} {referencePayload : List Term}
    {executableArguments : List Atom} {executableResult : Atom}
    {references : List PeTTaSpec.PrologCore.Goal}
    {executables : List Mettapedia.Languages.MeTTa.PLeaTTa.Goal}
    (payload :
      TaskPayloadAgrees alpha support barrier canonical referenceBase current
        runtime
        (.call predicate referencePayload :: references)
        (.call predicate executableArguments executableResult ::
          executables))
    (supported :
      AlphaTermsSupported alpha support referencePayload)
    (cursor : PreparedCursor)
    (cursorArguments : cursor.arguments = referencePayload)
    (cursorBindings : cursor.bindings = current) :
    RepresentativeNormalizedCallAgrees alpha cursor
      (executableArguments.map (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime))
      (Mettapedia.Languages.MeTTa.PLeaTTa.subst runtime executableResult) := by
  obtain ⟨_representative, _cumulative, exact⟩ :=
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.TaskPayloadAgrees.representativeNormalizedCallAgreesWith
      payload supported cursor cursorArguments cursorBindings
  exact exact.weak

/-! ## Anti-vacuity: recursive calls really need the representative -/

def recursiveWitnessX : LogicVar := .source "$recursive_x"
def recursiveWitnessY : LogicVar := .source "$recursive_y"
def recursiveWitnessAlpha : List (LogicVar × String) :=
  [(recursiveWitnessX, "$runtime_x"),
   (recursiveWitnessY, "$runtime_y")]
def recursiveWitnessCanonical : TreeSubstitution :=
  [(recursiveWitnessX, .variable recursiveWitnessY)]
private def recursiveWitnessRepresentative : TreeSubstitution :=
  [(recursiveWitnessY, .variable recursiveWitnessX)]
def recursiveWitnessRuntime : Subst :=
  [("$runtime_y", .var "$runtime_x")]

/-- Opposite residual alias orientations satisfy the cumulative call
relation, and its hidden representative interprets the active runtime leaf,
while direct application of the independently chosen source spelling does
not.  This rejects replacing `applyTerms` by syntactic normalized-query
equality. -/
theorem recursive_call_orientation_requires_representative :
    AlphaCumulativeResidualVariantAgreesOn
        recursiveWitnessAlpha recursiveWitnessAlpha
        recursiveWitnessCanonical [] recursiveWitnessRuntime ∧
      (∃ representative,
        TreeSubstitutionVariants
          recursiveWitnessCanonical representative ∧
        TreeSubstitutionVariablesSatisfy
          (AlphaCovers recursiveWitnessAlpha) representative ∧
        CanonicalRuntimeAgrees recursiveWitnessAlpha
          (TreeSubstitution.apply representative
            (.variable recursiveWitnessX))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
            (.var "$runtime_x"))) ∧
      ¬ CanonicalRuntimeAgrees recursiveWitnessAlpha
          (TreeSubstitution.apply recursiveWitnessCanonical
            (.variable recursiveWitnessX))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
            (.var "$runtime_x")) := by
  have canonicalMgu :
      TreeIsMgu recursiveWitnessCanonical
        [(.variable recursiveWitnessX, .variable recursiveWitnessY)] := by
    exact tree_singleton_variable_is_mgu recursiveWitnessX
      (.variable recursiveWitnessY) (by
        simp [Tree.occurs, recursiveWitnessX, recursiveWitnessY])
  have representativeMgu :
      TreeIsMgu recursiveWitnessRepresentative
        [(.variable recursiveWitnessX, .variable recursiveWitnessY)] := by
    exact tree_singleton_right_variable_is_mgu
      (.variable recursiveWitnessX) recursiveWitnessY (by
        simp [Tree.occurs, recursiveWitnessX, recursiveWitnessY])
  have variants :
      TreeSubstitutionVariants
        recursiveWitnessCanonical recursiveWitnessRepresentative :=
    PrologMguVariant.TreeIsMgu.variants canonicalMgu representativeMgu
  have canonicalTopological :
      TreeSubstitutionTopological recursiveWitnessCanonical :=
    TreeSubstitutionTopological.singleton recursiveWitnessX
      (.variable recursiveWitnessY) (by
        simp [Tree.occurs, recursiveWitnessX, recursiveWitnessY])
  have runtimeTopological :
      Mettapedia.Languages.MeTTa.PLeaTTa.SubstTopological recursiveWitnessRuntime :=
    Mettapedia.Languages.MeTTa.PLeaTTa.SubstTopological.cons_of_fresh []
      Mettapedia.Languages.MeTTa.PLeaTTa.emptySubstTopological "$runtime_y" (.var "$runtime_x")
      (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
      (by simp [Atom.vars])
      (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.AtomAvoids, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
  have representativeX :
      TreeSubstitution.apply recursiveWitnessRepresentative
          (.variable recursiveWitnessX) =
        .variable recursiveWitnessX := by
    simp [recursiveWitnessRepresentative, recursiveWitnessX,
      recursiveWitnessY, TreeSubstitution.apply, Tree.instantiateOne]
  have representativeY :
      TreeSubstitution.apply recursiveWitnessRepresentative
          (.variable recursiveWitnessY) =
        .variable recursiveWitnessX := by
    simp [recursiveWitnessRepresentative, recursiveWitnessX,
      recursiveWitnessY, TreeSubstitution.apply, Tree.instantiateOne]
  have runtimeX :
      Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_x") =
        .var "$runtime_x" :=
    Mettapedia.Languages.MeTTa.PLeaTTa.subst_var_of_lookup_none
      recursiveWitnessRuntime "$runtime_x" (by
        simp [recursiveWitnessRuntime, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
  have runtimeY :
      Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_y") =
        .var "$runtime_x" := by
    rw [runtimeTopological.subst_var_of_lookup
      recursiveWitnessRuntime "$runtime_y" (.var "$runtime_x")
      (by simp [recursiveWitnessRuntime, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])]
    exact runtimeX
  have valuation :
      AlphaValuationAgreesOn
        recursiveWitnessAlpha recursiveWitnessAlpha
        recursiveWitnessRepresentative recursiveWitnessRuntime := by
    intro identity name member
    simp only [recursiveWitnessAlpha, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with member | member
    · have identityEq : identity = recursiveWitnessX := by
        simpa using congrArg Prod.fst member
      have nameEq : name = "$runtime_x" := by
        simpa using congrArg Prod.snd member
      subst identity
      subst name
      rw [representativeX, runtimeX]
      exact
        (CanonicalRuntimeAgrees.variable
          (alpha := recursiveWitnessAlpha)
          (by simp [recursiveWitnessAlpha, recursiveWitnessX]))
    · have identityEq : identity = recursiveWitnessY := by
        simpa using congrArg Prod.fst member
      have nameEq : name = "$runtime_y" := by
        simpa using congrArg Prod.snd member
      subst identity
      subst name
      rw [representativeY, runtimeY]
      exact
        (CanonicalRuntimeAgrees.variable
          (alpha := recursiveWitnessAlpha)
          (by simp [recursiveWitnessAlpha, recursiveWitnessX,
            recursiveWitnessY]))
  have representativeCovered :
      TreeSubstitutionVariablesSatisfy
        (AlphaCovers recursiveWitnessAlpha)
        recursiveWitnessRepresentative := by
    intro entry member
    have entryEq :
        entry =
          (recursiveWitnessY, .variable recursiveWitnessX) := by
      simpa [recursiveWitnessRepresentative] using member
    subst entry
    exact
      ⟨⟨"$runtime_y",
          by simp [recursiveWitnessAlpha, recursiveWitnessY]⟩,
        ⟨"$runtime_x",
          by simp [recursiveWitnessAlpha, recursiveWitnessX]⟩⟩
  have cumulative :
      AlphaCumulativeResidualVariantAgreesOn
        recursiveWitnessAlpha recursiveWitnessAlpha
        recursiveWitnessCanonical [] recursiveWitnessRuntime :=
    ⟨recursiveWitnessRepresentative,
      by
        change TreeSubstitutionVariants
          recursiveWitnessCanonical recursiveWitnessRepresentative
        exact variants,
      canonicalTopological, representativeCovered, ⟨runtimeTopological⟩,
      by
        change AlphaValuationAgreesOn
          recursiveWitnessAlpha recursiveWitnessAlpha
          recursiveWitnessRepresentative recursiveWitnessRuntime
        exact valuation⟩
  have rawLeaf :
      AlphaTermAgrees recursiveWitnessAlpha
        (.variable recursiveWitnessX) (.var "$runtime_x") :=
    .variable (by simp [recursiveWitnessAlpha])
  have supported :
      AlphaTermsSupported recursiveWitnessAlpha recursiveWitnessAlpha
        [(.variable recursiveWitnessX : Term)] := by
    intro term member
    simp only [List.mem_singleton] at member
    subst term
    intro name linked
    exact linked
  obtain ⟨representative, related, representativeCovered, applied⟩ :=
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOn.applyTerms
      cumulative
      (AlphaTermsAgree.cons rawLeaf AlphaTermsAgree.nil)
      supported
  have appliedHead :
      CanonicalRuntimeAgrees recursiveWitnessAlpha
        (TreeSubstitution.apply representative
          (.variable recursiveWitnessX))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
          (.var "$runtime_x")) := by
    cases applied with
    | cons head tail =>
        simpa only [Substitution.denote, List.append_nil, Term.denote] using
          head
  refine ⟨cumulative, ⟨representative,
    by
      simpa only [Substitution.denote, List.append_nil] using related,
    representativeCovered,
    appliedHead⟩,
    ?_⟩
  have canonicalApplied :
      TreeSubstitution.apply recursiveWitnessCanonical
          (.variable recursiveWitnessX) =
        .variable recursiveWitnessY := by
    simp [recursiveWitnessCanonical, recursiveWitnessX, recursiveWitnessY,
      TreeSubstitution.apply, Tree.instantiateOne]
  have runtimeApplied :
      Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_x") =
        .var "$runtime_x" := by
    exact Mettapedia.Languages.MeTTa.PLeaTTa.subst_var_of_lookup_none
      recursiveWitnessRuntime "$runtime_x" (by
        simp [recursiveWitnessRuntime, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
  rw [canonicalApplied, runtimeApplied]
  change ¬ CanonicalRuntimeAgrees recursiveWitnessAlpha
    (.variable recursiveWitnessY) (.var "$runtime_x")
  intro impossible
  cases impossible with
  | «variable» linked =>
      simp [recursiveWitnessAlpha, recursiveWitnessX, recursiveWitnessY] at linked

/-- The same opposite-orientation residual state also requires the shared
representative at the other endpoint of the alias.  Thus the first witness
is not accidentally rescued by choosing the runtime-normal endpoint: both
source identities are read consistently only through one semantic
representative, while direct application of the independently oriented
association list fails on each. -/
theorem recursive_call_other_endpoint_requires_representative :
    (∃ representative,
        TreeSubstitutionVariants
          recursiveWitnessCanonical representative ∧
        TreeSubstitutionVariablesSatisfy
          (AlphaCovers recursiveWitnessAlpha) representative ∧
        CanonicalRuntimeAgrees recursiveWitnessAlpha
          (TreeSubstitution.apply representative
            (.variable recursiveWitnessY))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
            (.var "$runtime_y"))) ∧
      ¬ CanonicalRuntimeAgrees recursiveWitnessAlpha
          (TreeSubstitution.apply recursiveWitnessCanonical
            (.variable recursiveWitnessY))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
            (.var "$runtime_y")) := by
  have cumulative :
      AlphaCumulativeResidualVariantAgreesOn
        recursiveWitnessAlpha recursiveWitnessAlpha
        recursiveWitnessCanonical [] recursiveWitnessRuntime :=
    recursive_call_orientation_requires_representative.1
  have rawLeaf :
      AlphaTermAgrees recursiveWitnessAlpha
        (.variable recursiveWitnessY) (.var "$runtime_y") :=
    .variable (by simp [recursiveWitnessAlpha])
  have supported :
      AlphaTermsSupported recursiveWitnessAlpha recursiveWitnessAlpha
        [(.variable recursiveWitnessY : Term)] := by
    intro term member
    simp only [List.mem_singleton] at member
    subst term
    intro name linked
    exact linked
  obtain ⟨representative, related, representativeCovered, applied⟩ :=
    Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge.AlphaCumulativeResidualVariantAgreesOn.applyTerms
      cumulative
      (AlphaTermsAgree.cons rawLeaf AlphaTermsAgree.nil)
      supported
  have appliedHead :
      CanonicalRuntimeAgrees recursiveWitnessAlpha
        (TreeSubstitution.apply representative
          (.variable recursiveWitnessY))
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
          (.var "$runtime_y")) := by
    cases applied with
    | cons head tail =>
        simpa only [Substitution.denote, List.append_nil, Term.denote] using
          head
  constructor
  · exact ⟨representative,
      by simpa only [Substitution.denote, List.append_nil] using related,
      representativeCovered, appliedHead⟩
  · have canonicalApplied :
        TreeSubstitution.apply recursiveWitnessCanonical
            (.variable recursiveWitnessY) =
          .variable recursiveWitnessY := by
      simp [recursiveWitnessCanonical, recursiveWitnessX, recursiveWitnessY,
        TreeSubstitution.apply, Tree.instantiateOne]
    have runtimeTopological :
        Mettapedia.Languages.MeTTa.PLeaTTa.SubstTopological recursiveWitnessRuntime :=
      Mettapedia.Languages.MeTTa.PLeaTTa.SubstTopological.cons_of_fresh []
        Mettapedia.Languages.MeTTa.PLeaTTa.emptySubstTopological "$runtime_y" (.var "$runtime_x")
        (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
        (by simp [Atom.vars])
        (by simp [Mettapedia.Languages.MeTTa.PLeaTTa.AtomAvoids, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
    have runtimeX :
        Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_x") =
          .var "$runtime_x" :=
      Mettapedia.Languages.MeTTa.PLeaTTa.subst_var_of_lookup_none
        recursiveWitnessRuntime "$runtime_x" (by
          simp [recursiveWitnessRuntime, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])
    have runtimeY :
        Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_y") =
          .var "$runtime_x" := by
      rw [runtimeTopological.subst_var_of_lookup
        recursiveWitnessRuntime "$runtime_y" (.var "$runtime_x")
        (by simp [recursiveWitnessRuntime, Mettapedia.Languages.MeTTa.PLeaTTa.Source.Subst.lookup])]
      exact runtimeX
    rw [canonicalApplied, runtimeY]
    intro impossible
    cases impossible with
    | «variable» linked =>
        simp [recursiveWitnessAlpha, recursiveWitnessX,
          recursiveWitnessY] at linked

/-- Minimal call token used to show that the representative relation is
strictly more expressive than syntactic normalized-call agreement. -/
def recursiveWitnessCursor : PreparedCursor where
  callGeneration := 0
  predicate := "recursive"
  arguments := [.variable recursiveWitnessX]
  bindings := [(recursiveWitnessX, .variable recursiveWitnessY)]
  reservationStart := 0
  remaining := []
  reservedUntil := 0

/-- The representation-independent call relation is inhabited on the
opposite-orientation recursive witness, while the old syntactic relation is
not.

This is an anti-vacuity check on the new abstraction itself: it accepts a
real semantic residual variant that `NormalizedCallAgrees` provably cannot
express, rather than merely renaming the older premise. -/
theorem representative_call_strictly_extends_normalized_call :
    RepresentativeNormalizedCallAgrees recursiveWitnessAlpha
        recursiveWitnessCursor []
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_x")) ∧
      ¬ NormalizedCallAgrees recursiveWitnessAlpha
        recursiveWitnessCursor []
        (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime (.var "$runtime_x")) := by
  rcases recursive_call_orientation_requires_representative with
    ⟨_cumulative,
      ⟨representative, variants, representativeCovered, reading⟩,
      notDirect⟩
  constructor
  · refine ⟨representative, [], ?_, representativeCovered, ?_, ?_⟩
    · simpa [recursiveWitnessCursor, recursiveWitnessCanonical,
        Substitution.denote, Term.denote] using variants
    · intro entry member
      simp at member
    · exact .cons
        (by
          simpa only [Substitution.denote, List.append_nil, Term.denote] using
            reading)
        .nil
  · intro syntactic
    have direct :
        CanonicalRuntimeAgrees recursiveWitnessAlpha
          (TreeSubstitution.apply recursiveWitnessCanonical
            (.variable recursiveWitnessX))
          (Mettapedia.Languages.MeTTa.PLeaTTa.subst recursiveWitnessRuntime
            (.var "$runtime_x")) := by
      cases syntactic.arguments with
      | cons head tail =>
          simpa [recursiveWitnessCursor, recursiveWitnessCanonical,
              recursiveWitnessX, recursiveWitnessY,
              TreeSubstitution.apply, Tree.instantiateOne,
              Term.instantiateOne, Term.denote] using
            (Mettapedia.Languages.MeTTa.PLeaTTa.PrologPrefilterBridge.AlphaTermAgrees.canonicalRuntimeAgrees
              head)
    exact notDirect direct

end Mettapedia.Languages.MeTTa.PLeaTTa.PrologRecursiveCallPayloadBridge
