module

public import Mettapedia.GSLT.Dynamics.IsolatedObservation
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.ScopedComputationSpecification

/-!
# Publication of typed results at an arbitrary interruption

The independent primitive world specification fixes the observable results.
The evaluator instead runs the handler and the existing search controller,
one constructor at a time. This comparison shares the operation signature,
context and substitution of the native scoped computation. It applies to
qualified implementations, not arbitrary languages or live external stores.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedPublication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation ScopedComputation ImplementationStudy
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

variable {H O S I M R : Type} {n m : ℕ} {rules : Rules H} {ops : OperationSignature H O}
    (backend : Implementation H O S I m) (ok : (specification rules ops).Satisfies backend)
    (env : Sub H n m) (code : Code H O n) (state : S) (path : BranchTrace)
    (policy : Control S (Tm H m) I M)

def atCut (fuel : ℕ) :=
  run policy (Code.interpret backend.handler env code) state path fuel

include ok in
theorem bag (fuel : ℕ) :
    (published (atCut backend env code state path policy fuel) ++
      pending (atCut backend env code state path policy fuel)).Perm
      (Code.worlds backend.primitive env code state path) := by
  rw [← qualified_worlds backend ok]
  exact frontier_exact ..

include ok in
theorem ordered {fuel : ℕ} (covered : cost (Code.interpret backend.handler env code) state ≤ fuel) :
    published (atCut backend env code state path dfs fuel) =
      Code.worlds backend.primitive env code state path :=
  (ordered_finished _ _ _ covered).trans (qualified_worlds backend ok env code state path)

include ok in
theorem complete {fuel : ℕ} (closed : (atCut backend env code state path policy fuel).search.frontier = []) :
    (published (atCut backend env code state path policy fuel)).Perm
      (Code.worlds backend.primitive env code state path) := by
  have eq := bag backend ok env code state path policy fuel
  simpa only [pending,closed,List.flatMap_nil,List.append_nil] using eq

section Publication

variable {Γ : Ctx H n} {Δ : Ctx H m} {ty : Tm H n}
    (admission : Judgment rules ops Γ code ty)
    (formed : FormationSensitive.ContextFormation rules Δ)
    (typed : FormationSensitive.CtxMor rules Γ Δ env)
    (filter : WorldResult S (Tm H m) I → Bool)
    (mayResume : R → Bool) (revision : R)

def report (fuel : ℕ) :=
  IsolatedObservation.observe policy (Code.interpret backend.handler env code)
    state path filter mayResume revision fuel

include ok admission formed typed in
theorem published_typed {fuel : ℕ} {w : WorldResult S (Tm H m) I}
    (released : w ∈ (report backend env code state path policy filter mayResume revision fuel).occurrences) :
    FormationSensitive.Judgment rules Δ w.answer (subst env ty) := by
  rw [report,IsolatedObservation.received] at released
  exact qualified_interpretation backend ok admission formed typed
    (IsolatedExecution.sound policy _ state path fuel (List.mem_filter.mp released).1)

include ok admission formed typed in
theorem delivered_typed {fuel : ℕ} {residual : IsolatedObservation.Residual S (Tm H m) I M}
    {r : R} (saved : (report backend env code state path policy filter mayResume revision fuel).resume? =
      some (residual,r)) (extra : ℕ) {w : WorldResult S (Tm H m) I}
    (fresh : w ∈ delivered policy residual.snapshot extra) :
    FormationSensitive.Judgment rules Δ w.answer (subst env ty) := by
  have step := IsolatedObservation.resume_pinned _ _ _ _ _ _ _ saved extra
  have member : w ∈ published (advance policy extra residual.snapshot) := by
    rw [← append_delivery]
    exact List.mem_append_right _ fresh
  rw [step.2.2] at member
  exact qualified_interpretation backend ok admission formed typed
    (IsolatedExecution.sound _ _ _ _ _ member)

include ok in
theorem closed_absence (fuel : ℕ) :
    (report backend env code state path policy filter mayResume revision fuel).EstablishesClosedAbsence ↔
      cost (Code.interpret backend.handler env code) state ≤ fuel ∧
        (Code.worlds backend.primitive env code state path).filter filter = [] := by
  rw [report,IsolatedObservation.absence,qualified_worlds backend ok]

end Publication

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedPublication
