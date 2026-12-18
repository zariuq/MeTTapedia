module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.CertifiedReview
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionExecution

/-!
# Replaying the common stateful operations on the need machine

The raw answer and the state change of a call are not the same
observation. This compares the common implementation's independent
world semantics with the recovered ordered states of its translation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeActionExecution

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment
open Presentation ScopedComputation ScopedActionTrace

abbrev Op := NativeExamples.Operation

variable {n m v k : ℕ}

def answer : Op → Tower.Tm m → Tower.Tm m
  | .markTrue, x | .markFalse, x => x
  | .reflexivity, x => .refl x

def enact : Action Op Bool ℕ
  | .markTrue, _, _ => (true,[10])
  | .markFalse, _, _ => (false,[20])
  | .reflexivity, s, _ => (s,[if s then 30 else 40])

theorem native (m : ℕ) :
    Factors enact some answer (common.execution m).primitive := by
  intro o x s b
  cases o <;> rfl

theorem implements (m : ℕ) :
    Implements enact some answer (common.execution m).primitive :=
  (implements_iff ..).mpr (native m)

theorem native_primitive (m : ℕ) :
    (common.execution m).primitive = interpreted answer enact := by
  funext o x s b
  cases o <;> rfl

theorem minimal_labels {E : Type} (tag : Op → Option E) (m : ℕ) :
    (∃ interpreter, Implements interpreter tag answer (common.execution m).primitive) ↔
      Function.Injective tag ∧ ∀ o, tag o ≠ none := by
  simp only [implements_iff, native_primitive, factors_iff_step]
  rw [alphabet_iff]
  constructor
  · rintro ⟨distinguish,quiet⟩
    constructor
    · intro a b eq
      have out := congrFun (congrFun (distinguish a b eq) true) []
      cases a <;> cases b <;> first | rfl | simp [enact] at out
    · intro a h
      have out := congrFun (congrFun (quiet a h) true) []
      cases a <;> simp [enact] at out
  · rintro ⟨inj,visible⟩
    exact ⟨fun _ _ h => congrArg enact (inj h), fun a h => (visible a h).elim⟩

/-- No label at all fails, even though no native answer depends on
the Boolean state. -/
theorem erasing_loses (m : ℕ) :
    ¬ ∃ act : Action Op Bool ℕ, Implements act (fun _ => none) answer
      (common.execution m).primitive := by
  intro ok
  exact ((minimal_labels _ _).mp ok).2 .reflexivity rfl

theorem typed (Γ : Tower.Ctx n) (Δ : Fin v → PolarizedNeed.VTy Tower.Head n)
    (Ξ : Fin k → PolarizedNeed.CTy Tower.Head n)
    (p : Code Tower.Head Op n) (A : Tower.Tm n) :
    PolarizedNeed.ComputationTyping common.rules NativeExamples.signature Γ Δ Ξ
      (compile some p) (.returns (.native A)) ↔
      Typing common.rules NativeExamples.signature Γ p A :=
  typed_iff ..

theorem handler_exact (p : Code Tower.Head Op n) (σ : Sub Tower.Head n m) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := run (implementation (F := Empty) (U := Empty) answer)
        ⟨n,0,0,compile some p,σ,Fin.elim0,Fin.elim0⟩ fuel
      out.all NeedReference.isHalted = true ∧
        ∀ s b, out.map (decode enact s b) =
          (runWorldsAt (p.interpret (common.execution m).handler σ) s b).map some := by
  obtain ⟨cut, h⟩ := implements m n p σ
  obtain ⟨same, _⟩ := (ImplementationStudy.satisfies_iff ..).mp (common_execution m)
  refine ⟨cut, fun n hn => ⟨(h n hn).1,fun s b => ?_⟩⟩
  rw [Code.interpret_worlds _ _ same]
  exact (h n hn).2 s b

section Combined

open DeclarationBased ReviewImplementation

/-- Only authority is an input to the specialized service.
The emitted operations and context remain available to playback. -/
def answerAt (w : World) : Joined → Tower.Tm m → Tower.Tm m
  | .inl o => answer o
  | .inr o => ProviderDeclaration.checkService w.1 w.2 o

def enactAt : Action Joined Bool (ℕ ⊕ PolarizedNeedInferenceService.Operation)
  | .inl o, s, b => ((enact o s b).1,(enact o s b).2.map Sum.inl)
  | .inr o, s, _ => (s,[.inr o])

def mount (w : World) (s : Bool) := (s,w)

theorem slice (w : World) (code : Code Tower.Head Joined n)
    (σ : Sub Tower.Head n m) (s : Bool) (b : BranchTrace) :
    (code.worlds (interpreted (answerAt w) enactAt) σ s b).map (pushState (mount w)) =
      code.worlds (joined m).primitive σ (s,w) b := by
  apply push_worlds
  intro o x s b
  cases o with
  | inl o => cases o <;> rfl
  | inr o => rfl

/-- Recompiling the syntax is unnecessary: the parameter is
installed in the primitive answer service, not in the translated code. -/
theorem by_authority (w : World) (p : Code Tower.Head Joined n) (σ : Sub Tower.Head n m) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := run (implementation (F := Empty) (U := Empty) (answerAt w))
        ⟨n,0,0,compile some p,σ,Fin.elim0,Fin.elim0⟩ fuel
      out.all NeedReference.isHalted = true ∧
        ∀ s b, out.map (fun r => (decode enactAt s b r).map (pushState (mount w))) =
          (runWorldsAt (p.interpret (joined m).handler σ) (s,w) b).map some := by
  have law : Implements enactAt some (answerAt w) (interpreted (answerAt (m := m) w) enactAt) := by
    rw [implements_iff, factors_iff_step]
    intro o; rfl
  obtain ⟨cut, h⟩ := law n p σ
  obtain ⟨same, _⟩ := (ImplementationStudy.satisfies_iff ..).mp (joined_qualified m)
  refine ⟨cut, fun n hn => ⟨(h n hn).1,fun s b => ?_⟩⟩
  rw [Code.interpret_worlds _ _ same, ← slice]
  simpa only [List.map_map, Function.comp_def, Option.map_some] using
    congrArg (List.map (Option.map (pushState (mount w)))) ((h n hn).2 s b)

open PolarizedNeedInferenceService PolarizedNeedProviderWorkload

/-- All fixed-service replay interfaces of this shape return
answers independent of the initial state. -/
theorem same_answer {E : Type}
    {act : Action E (Bool × World) (ℕ ⊕ Operation)}
    {tag : Joined → Option E} {fixed : Joined → Tower.Tm m → Tower.Tm m}
    (law : Implements act tag fixed (joined m).primitive) (o : Joined) (t : Tower.Tm m)
    (s s' : Bool × World) (b : BranchTrace) :
    ((joined m).primitive o t s b).map WorldResult.answer =
      ((joined m).primitive o t s' b).map WorldResult.answer := by
  have one := (implements_iff ..).mp law
  rw [one, one]
  cases tag o <;> rfl

/-- Even arbitrary extra event labels cannot move authority out of
the primitive service into playback alone. A real accepted article
would have to survive a change of revision. -/
theorem no_fixed_service {E : Type}
    (act : Action E (Bool × World) (ℕ ⊕ Operation))
    (tag : Joined → Option E) (fixed : Joined → Tower.Tm 0 → Tower.Tm 0) :
    ¬ Implements act tag fixed (joined 0).primitive := by
  intro law
  let next : World := (authority.1, ⟨scope.authority,scope.revision+1⟩)
  let t := admissionArgument acceptedCandidate.request (NativeWireData.encode (n := 0) acceptedReply)
  have both := same_answer law (.inr .qualify) t (false,authority) (false,next) []
  change [ReviewPresheaf.actual authority (NativeWireData.encode acceptedReply)] =
    [ReviewPresheaf.actual next (NativeWireData.encode acceptedReply)] at both
  have wrong : CertifiedReview.allows next acceptedReply :=
    (List.cons.inj both).1.symm.trans ReviewPresheaf.accepted_value
  have eq := CertifiedReview.scope_required wrong
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (fun s : Scope => s.revision) eq)

end Combined

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeActionExecution
