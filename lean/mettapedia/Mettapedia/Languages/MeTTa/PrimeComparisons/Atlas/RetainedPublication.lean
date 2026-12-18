module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedInspection
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CombinedObligations
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchIdentification

/-!
# Typed publication and independent observations on one retained interpretation

The admission proof, the operational producer and the semantic quotient
are not interchangeable. We prove that every emitted term, at every
cut, determines a unique dependent semantic value under the given
annotation. Completion, not typing, recovers the full result bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedPublication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation ImplementationStudy
open SharedJudgmentFragment SharedJudgmentQuotientInterpretation
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

variable {m n : ℕ}

def meaning (Δ : SharedJudgmentInterpretation.Context common m) (t A : Tower.Tm m) :=
  ∃! a, (data common).ty Δ A a ∧ ∃! x, (data common).term Δ t A a x

theorem meaning_iff (Δ : SharedJudgmentInterpretation.Context common m) (t A : Tower.Tm m) :
    meaning Δ t A ↔ FormationSensitive.Judgment common.rules Δ.raw t A := by
  rw [admitted_iff_meaning Δ]
  constructor
  · rintro ⟨a,⟨formed,x,represented,_⟩,_⟩
    exact ⟨a,formed,x,represented⟩
  rintro ⟨a,formed,x,represented⟩
  exact ⟨a,⟨formed, x, represented,fun _ e => term_meaning_unique e represented⟩,
    fun _ e => type_meaning_unique e.1 formed⟩

section ArbitraryOperations

variable {Op S I M : Type} {sign : OperationSignature Tower.Head Op}
    (backend : Implementation Tower.Head Op S I m)
    (qualified : (ImplementationStudy.specification common.rules sign).Satisfies backend)
    {Γ : Tower.Ctx n} {ty : Tower.Tm n} {p : Code Tower.Head Op n}
    (admission : Judgment common.rules sign Γ p ty)
    (Δ : SharedJudgmentInterpretation.Context common m) {σ : Sub Tower.Head n m}
    (env : FormationSensitive.CtxMor common.rules Γ Δ.raw σ)
    (s : S) (b : BranchTrace) (c : Control S (Tower.Tm m) I M)

include qualified admission env in
theorem at_publication {nsteps : ℕ} {w : WorldResult S (Tower.Tm m) I}
    (out : w ∈ published (ScopedPublication.atCut backend σ p s b c nsteps)) :
    meaning Δ w.answer (subst σ ty) := by
  rw [meaning_iff]
  apply qualified_interpretation backend qualified admission Δ.formed env
  exact IsolatedExecution.sound c _ s b nsteps out

include qualified admission env in
theorem at_resume {nsteps extra : ℕ} {w : WorldResult S (Tower.Tm m) I}
    (out : w ∈ delivered c (ScopedPublication.atCut backend σ p s b c nsteps) extra) :
    meaning Δ w.answer (subst σ ty) := by
  apply at_publication backend qualified admission Δ env s b c (nsteps := nsteps + extra) (w := w)
  rw [ScopedPublication.atCut, ← IsolatedExecution.resume, ← append_delivery]
  exact List.mem_append_right _ out

end ArbitraryOperations

section Native

open NativeExamples
open PublicObservations (Disclosure)
open BranchDisclosure (channel)

abbrev Provider := Code Tower.Head Operation 2
abbrev Policy (M : Type) := Control Bool (Tower.Tm 2) ℕ M

variable {M : Type} (policy : Policy M) (p : Provider) (s : Bool) (b : BranchTrace)

def cut (n : ℕ) := ScopedPublication.atCut (common.execution 2) ids p s b policy n

/-- All complete schedulers induce the very same public channel,
    including experiments that withdraw results by branch. -/
theorem full_public (d : Disclosure) (allow : Set BranchTrace) {n : ℕ}
    (closed : (cut policy p s b n).search.frontier = []) :
    channel d allow (published (cut policy p s b n)) =
      channel d allow (PublicObservations.run p s b) :=
  BranchDisclosure.unordered d allow _ _
    (ScopedPublication.complete _ (common_execution 2) ids p s b policy closed)

def steps (p : Provider) (s : Bool) := cost (p.interpret (common.execution 2).handler ids) s

theorem coverage (n : ℕ) :
    (cut policy p s b n).search.frontier = [] ↔ steps p s ≤ n :=
  closed_iff ..

/-- The state-dependent producer and its dependent body have
    equal completed results but different release times. -/
theorem prefix_control :
    steps source false = 11 ∧
    (published (cut dfs source false [] 6)).map (·.answer) =
      [.pair older (.refl older)] ∧
    (published (cut fifo source false [] 6)).map (·.answer) = [] ∧
    (published (cut fifo source false [] 11)).map (·.answer) =
      [.pair older (.refl older),.pair newer (.refl newer)] := by
  decide

theorem schedule_independent (d : Disclosure) (allow : Set BranchTrace) :
    channel d allow (published (cut dfs source false [] 11)) =
      channel d allow (published (cut fifo source false [] 11)) :=
  (full_public _ _ _ _ _ _ ((coverage ..).mpr prefix_control.1.le)).trans
    (full_public _ _ _ _ _ _ ((coverage ..).mpr prefix_control.1.le)).symm

end Native

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedPublication
