module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ExactIdentityElimination
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommonObservation

/-!
# Call-time choice on the retained record

The Atlas obligation `callTimeChoice` asks that a computation bound once be chosen once, wherever its
value is used.  This module states it as a predicate on the same retained-input record as the twelve
stated obligations (`ExactIdentityElimination.RetainedJoint`), for the definition's own code semantics
(`ScopedComputation.Code.worlds`) with the definition's own primitive world lists.

* **Strict binding is call-time choice, exactly** (`shared_worlds`).  For any primitive world lists,
  stateful and emitting intents, the client that binds a computation once and returns its value twice,
  `(sequenceSigma c (return 0))`, has exactly the worlds of `c`, each answering its value twice with the
  same branch, state and intents.  At the declared observer of `CommonObservation` (in every outcome the
  uses agree) every such client agrees (`shared_agrees`).
* **The predicate** (`CallTimeChoice`) holds for every language definition of the declaration-based
  candidate (`callTimeChoice`), since they share one code semantics and differ in their primitives.  On
  the retained record (`Retained`) it holds together with the twelve for `common`
  (`common_retained_with_callTimeChoice`).
* **It is not met by determinism** (`first_answers`).  The typed native producer
  `(choose (markTrue older) (markFalse newer))` of `common` has two worlds with distinct answers, states
  and intents.
* **Negative control: re-execution is run-time choice** (`first_rerun_worlds`, `rerun_disagrees`).  The
  client that runs the same producer twice, `(sequenceSigma c (rename wk c))`, has four worlds; two of
  them pair distinct answers, and the same observer sees it.  Both clients are typed under `common`'s
  rules (`clients_typed`).

The two clients are the strict pair clients that the computation lane relates to the need machine (by
need and by value the shared one, by name the re-executing one).  This module concerns the definition's
code semantics only: it says nothing about need cells, arbitrary strategies, more than two uses, or
answers that depend on the state; the primitives of `common` answer as functions of their request.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedCallTimeChoice

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation SharedJudgmentFragment
open Mettapedia.GSLT.LanguageDef
open KernelAuthority SemanticEvidence
open ExactIdentityElimination (RetainedJoint retainedAtlasSpecification common_retained_obligations)
open CommonObservation (agreeing uses_agree)

universe u v w w' uIndex uArtifact uEvidence uState uIntent

/-! ## Strict binding, for any primitive world lists -/

section Shared

variable {Head Operation : Type} {State : Type uState} {Intent : Type uIntent}

/-- A world whose answer is used twice. -/
def twice {m : ℕ} (world : WorldResult State (Tm Head m) Intent) : WorldResult State (Tm Head m) Intent :=
  { world with answer := .pair world.answer world.answer }

/-- **Strict binding is call-time choice, exactly**: binding a computation once and returning its value
twice gives the computation's own worlds, each answering its value twice, with the same branch, state and
intents. -/
theorem shared_worlds {n m : ℕ}
    (primitive : Operation → Tm Head m → State → BranchTrace → List (WorldResult State (Tm Head m) Intent))
    (σ : Sub Head n m) (c : ScopedComputation.Code Head Operation n) (state : State) (branch : BranchTrace) :
    ScopedComputation.Code.worlds primitive σ (.sequenceSigma c (.returnValue (.var 0))) state branch =
      (ScopedComputation.Code.worlds primitive σ c state branch).map twice := by
  simp only [ScopedComputation.Code.worlds]
  generalize ScopedComputation.Code.worlds primitive σ c state branch = worlds
  induction worlds with
  | nil => rfl
  | cons world rest ih =>
      rw [List.flatMap_cons, List.map_cons, ih]
      simp only [List.map_cons, List.map_nil, List.append_nil, twice, List.singleton_append]
      rfl

/-- The uses of an answer: the components of a pair. -/
def uses {m : ℕ} : Tm Head m → List (Tm Head m)
  | .pair first second => [first, second]
  | answer => [answer]

/-- What the declared observer reads from a list of worlds: the uses of each answer. -/
def observed {m : ℕ} (worlds : List (WorldResult State (Tm Head m) Intent)) : List (List (Tm Head m)) :=
  worlds.map fun world => uses world.answer

/-- **At the declared observer the shared client agrees in every outcome.** -/
theorem shared_agrees [DecidableEq Head] {n m : ℕ}
    (primitive : Operation → Tm Head m → State → BranchTrace → List (WorldResult State (Tm Head m) Intent))
    (σ : Sub Head n m) (c : ScopedComputation.Code Head Operation n) (state : State) (branch : BranchTrace) :
    agreeing (observed (ScopedComputation.Code.worlds primitive σ (.sequenceSigma c (.returnValue (.var 0)))
      state branch)) = true := by
  rw [shared_worlds]
  simp [agreeing, observed, twice, uses, uses_agree]

end Shared

/-! ## The predicate, on a language definition and on the retained record -/

/-- **Call-time choice of a language definition**: in its own code semantics, with its own primitive
world lists, every computation bound once by strict sequencing and returned twice has exactly the worlds
of the computation, each answering its value twice with that world's branch, state and intents. -/
def CallTimeChoice (language : Assembly) : Prop :=
  ∀ (n m : ℕ) (σ : Sub Tower.Head n m) (c : ScopedComputation.Code Tower.Head ScopedComputation.NativeExamples.Operation n)
    (state : Bool) (branch : BranchTrace),
    ScopedComputation.Code.worlds (language.execution m).primitive σ (.sequenceSigma c (.returnValue (.var 0)))
        state branch =
      (ScopedComputation.Code.worlds (language.execution m).primitive σ c state branch).map twice

/-- Every language definition of the candidate has call-time choice: they share one code semantics. -/
theorem callTimeChoice (language : Assembly) : CallTimeChoice language :=
  fun _ _ σ c state branch => shared_worlds _ σ c state branch

section Retained

variable {C : Cwf.{u, v, w, w'}} {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- **Call-time choice, read from the retained-input record**: the record's language definition has it. -/
def Retained (joint : RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets) : Prop :=
  CallTimeChoice joint.1

end Retained

section Common

open SharedJudgmentServiceRegistry.Controls (targets contract)
open SharedJudgmentQuotientRetainedSemantics.Controls

/-- **With the twelve on the same record**: `common`, on its retained-input record, meets the twelve stated
obligations and call-time choice. -/
theorem common_retained_with_callTimeChoice :
    retainedAtlasSpecification.Satisfies (⟨common, commonCandidate⟩ : RetainedJoint _ targets) ∧
      Retained (⟨common, commonCandidate⟩ : RetainedJoint _ targets) :=
  ⟨common_retained_obligations, callTimeChoice common⟩

end Common

/-! ## Not met by determinism; re-execution as the negative control -/

section Native

open ScopedComputation ScopedComputation.NativeExamples

/-- The worlds of the typed native producer under `common`: marking the older variable true, or the newer
one false. -/
theorem first_worlds {m : ℕ} (σ : Sub Tower.Head 2 m) (state : Bool) (branch : BranchTrace) :
    Code.worlds (common.execution m).primitive σ first state branch =
      [⟨false :: branch, σ 1, true, [10]⟩, ⟨true :: branch, σ 0, false, [20]⟩] :=
  rfl

/-- **The producer chooses between distinct answers** whenever its two variables are distinct, so
call-time choice is not met by determinism. -/
theorem first_answers {m : ℕ} (σ : Sub Tower.Head 2 m) (state : Bool) (branch : BranchTrace) :
    (Code.worlds (common.execution m).primitive σ first state branch).map (·.answer) = [σ 1, σ 0] := by
  rw [first_worlds]
  rfl

/-- **Re-execution**: running the producer twice gives four worlds, each pairing the answers of two
independent choices, the second made in the state the first left. -/
theorem first_rerun_worlds {m : ℕ} (σ : Sub Tower.Head 2 m) (state : Bool) (branch : BranchTrace) :
    Code.worlds (common.execution m).primitive σ (.sequenceSigma first (first.rename wk)) state branch =
      [⟨false :: false :: branch, .pair (σ 1) (σ 1), true, [10, 10]⟩,
       ⟨true :: false :: branch, .pair (σ 1) (σ 0), false, [10, 20]⟩,
       ⟨false :: true :: branch, .pair (σ 0) (σ 1), true, [20, 10]⟩,
       ⟨true :: true :: branch, .pair (σ 0) (σ 0), false, [20, 20]⟩] :=
  rfl

/-- **Negative control: re-execution is run-time choice**, and the declared observer sees it. -/
theorem rerun_disagrees {m : ℕ} (σ : Sub Tower.Head 2 m) (distinct : σ 1 ≠ σ 0) (state : Bool)
    (branch : BranchTrace) :
    agreeing (observed (Code.worlds (common.execution m).primitive σ (.sequenceSigma first (first.rename wk))
      state branch)) = false := by
  rw [first_rerun_worlds]
  simp [agreeing, observed, uses, uses_agree, distinct, Ne.symm distinct]

/-- The shared client of the same producer: two worlds, each answering one choice twice. -/
theorem first_shared_worlds {m : ℕ} (σ : Sub Tower.Head 2 m) (state : Bool) (branch : BranchTrace) :
    Code.worlds (common.execution m).primitive σ (.sequenceSigma first (.returnValue (.var 0))) state branch =
      [⟨false :: branch, .pair (σ 1) (σ 1), true, [10]⟩, ⟨true :: branch, .pair (σ 0) (σ 0), false, [20]⟩] :=
  rfl

/-- **Both clients are typed under `common`'s rules**, at the pair type of the producer's result. -/
theorem clients_typed :
    Typing common.rules signature context (.sequenceSigma first (.returnValue (.var 0))) (.sigma ground ground) ∧
      Typing common.rules signature context (.sequenceSigma first (first.rename wk)) (.sigma ground ground) := by
  have ok : Typing common.rules signature context first ground :=
    (OpaqueRelatorScopedComputation.source_judgments common.declarations).1.2
  have formed : FormationSensitive.Typing common.rules context (.sigma ground ground)
      (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (.headType .legacyGround) (.sort _) (.headType .legacyGround) (.sort _) (.sorts _ _)
  exact ⟨.sequenceSigma formed (.sort _) ok (.returnValue (.var 0)),
    .sequenceSigma formed (.sort _) ok (ok.rename (fun _ => rfl))⟩

/-- **Call-time choice on `common`, with its control**, at the two variables of the native context: the
producer has distinct answers; shared, the uses agree in every outcome; re-executed, they do not. -/
theorem common_call_time_choice :
    (Code.worlds (common.execution 2).primitive ids first false []).map (·.answer) = [.var 1, .var 0] ∧
      agreeing (observed (Code.worlds (common.execution 2).primitive ids
        (.sequenceSigma first (.returnValue (.var 0))) false [])) = true ∧
      agreeing (observed (Code.worlds (common.execution 2).primitive ids
        (.sequenceSigma first (first.rename wk)) false [])) = false :=
  ⟨first_answers ids false [], shared_agrees _ ids first false [],
    rerun_disagrees ids (by simp [ids]) false []⟩

end Native

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedCallTimeChoice
