module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedPublication
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PublicObservations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPresheaf

/-!
# Inspecting scoped programs and observing their execution

Inserting a strict binding that just returns its bound argument is
visible to structural inspection. It is invisible to the actual handler
program, hence even to a controller stopped inside its execution. This
comparison includes all typed changes of context. It gives an external
inspector, not an internal reflective modality or authority to run code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedInspection

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation FormationSensitiveContextual ScopedComputation
open SharedJudgmentFragment DeclarationBased.OpaqueRelatorScopedComputation
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

variable {H O S I M : Type} {n m : ℕ}

def binders : {n : ℕ} → Code H O n → ℕ
  | _, .call _ _ | _, .returnValue _ => 0
  | _, .sequence u v | _, .sequenceSigma u v => binders u + binders v + 1
  | _, .choose u v => binders u + binders v

theorem under_substitution (p : Code H O n) (σ : Sub H n m) :
    binders (p.substitute σ) = binders p := by
  induction p generalizing m <;> simp only [Code.substitute, binders, *]

def wrap (p : Code H O n) : Code H O n := .sequence p (.returnValue (.var 0))

theorem seen (p : Code H O n) : binders p ≠ binders (wrap p) := by
  simp [binders,wrap]

theorem returns (p : Program S (Tm H m) I) : p.bind Program.pure = p := by
  induction p with
  | pure => rfl
  | choose _ _ h g => rw [Program.bind,h,g]
  | read _ h => rw [Program.bind,funext h]
  | write _ _ h | intent _ _ h => rw [Program.bind,h]

theorem same_program (p : Code H O n) (h : O → Tm H m → Program S (Tm H m) I)
    (σ : Sub H n m) :
    (wrap p).interpret h σ = p.interpret h σ := by
  simpa only [wrap,Code.interpret,subst_consSub_var_zero] using returns (p.interpret h σ)

theorem at_every_cut (p : Code H O n)
    (impl : ImplementationStudy.Implementation H O S I m) (σ : Sub H n m)
    (s : S) (b : BranchTrace) (control : Control S (Tm H m) I M) (fuel : ℕ) :
    ScopedPublication.atCut impl σ (wrap p) s b control fuel =
      ScopedPublication.atCut impl σ p s b control fuel := by
  rw [ScopedPublication.atCut,ScopedPublication.atCut,same_program]

open NativeExamples (signature first ground)
open _root_.CategoryTheory Opposite

def here : Context common.rules :=
  ⟨2, NativeExamples.context, context_formed common.declarations⟩

def raw : Admitted signature here :=
  ⟨first,NativeExamples.ground,(source_judgments common.declarations).1.typing⟩

def wrapped : Admitted signature here :=
  ⟨wrap first,ground,(include_native_judgment common.declarations
    (show Judgment Tower.rules signature NativeExamples.context (wrap first) ground from
      ⟨NativeExamples.context_formed, .sequence (.headType .legacyGround) (.sort Tower.zero)
        (.headType .legacyGround) (.sort Tower.zero) NativeExamples.first_typing
        (.returnValue (.var 0))⟩)).typing⟩

def handlers : Admitted.Handlers Tower.Head NativeExamples.Operation Bool ℕ :=
  fun i => (common.execution i).handler

def extensional := (Admitted.behavior common.rules signature handlers).app (op here)

theorem agree : extensional raw = extensional wrapped := by
  refine (Admitted.behavior_iff handlers raw wrapped).mpr ?_
  intro Δ σ s b
  exact congrArg (fun p => runWorldsAt p s b) (same_program first _ _).symm

theorem distinguishes (Δ : Context common.rules) (σ : Δ ⟶ here) :
    binders (Admitted.reindex σ raw).code ≠ binders (Admitted.reindex σ wrapped).code := by
  change binders (Code.substitute _ _) ≠ binders (Code.substitute _ _)
  rw [under_substitution,under_substitution]
  exact seen first

theorem inspection :
    RequiredProperties.HyperintensionalCode
      (fun p : Admitted signature here => binders p.code) extensional :=
  ⟨raw, wrapped, agree, seen first⟩

theorem no_decoder :
    ¬ ∃ decode : _ → ℕ, ∀ p : Admitted signature here, decode (extensional p) = binders p.code := by
  rintro ⟨decode,right⟩
  have eq := (right raw).symm.trans ((congrArg decode agree).trans (right wrapped))
  exact seen first eq

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ScopedInspection
