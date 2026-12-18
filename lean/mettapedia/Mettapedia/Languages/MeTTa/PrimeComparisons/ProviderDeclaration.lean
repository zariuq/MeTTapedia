module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSharing
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformLive
public import Mettapedia.Computability.ContextualExperiments

/-!
# An open inference service at four demand policies

Two native parameters supply proof requests under nested binders.
The provider identity is observable as an effect.
Eager distribution is specific to the two provider alternatives, not an
equation licensing movement of arbitrary effects through lambdas.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderDeclaration
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory

inductive Policy where
  | eager | name | need | delayed
  deriving DecidableEq, Repr

abbrev Code (n k : Nat) := Computation Tower.Head Operation Event n 0 k
abbrev context : Tower.Ctx 2 := .snoc (.snoc .nil NativeWireData.dataType) NativeWireData.dataType

def twice {k} (f : ∀ {n}, Code n k) : Code 2 k :=
  .sequenceSigma (.nativeApply f (.var 1))
    (.nativeApply f (.var 1))

def body : Policy → Code 2 0
  | .eager => .emit .selecting (.choose (twice (provider false)) (twice (provider true)))
  | .name => twice selectProvider
  | .need => .letNeed selectProvider (twice (.forceNeed 0))
  | .delayed => twice (.forceThunk (.thunk selectProvider))

def service (policy : Policy) : Source := .nativeLambda (.nativeLambda (body policy))
def submit (policy : Policy) (c : Candidate) : Source :=
  .nativeApply (.nativeApply (service policy) (candidateTerm c)) (candidateTerm rejectedCandidate)

theorem twice_typed {k} (f : ∀ {n}, Code n k) (v : Fin 0 → VTy Tower.Head 2)
    (needs : Fin k → CTy Tower.Head 2)
    (one : ComputationTyping NativeWireData.rules signature context v needs f providerType)
    (two : ComputationTyping NativeWireData.rules signature (.snoc context NativeWireData.dataType)
      (weakenValueTypes v) (weakenNeedTypes needs) f providerType) :
    ComputationTyping NativeWireData.rules signature context v needs (twice f)
      (.returns (.native pairType)) := by
  apply ComputationTyping.sequenceSigma (pair_type_formed context)
  · exact .nativeApply one (.var 1)
  · exact .nativeApply two (.var 1)

theorem body_typed (p : Policy) (v : Fin 0 → VTy Tower.Head 2)
    (needs : Fin 0 → CTy Tower.Head 2) :
    ComputationTyping NativeWireData.rules signature context v needs (body p)
      (.returns (.native pairType)) := by
  cases p with
  | eager =>
    exact .emit (.choose
      (twice_typed (provider false) _ _ (provider_typed ..) (provider_typed ..))
      (twice_typed (provider true) _ _ (provider_typed ..) (provider_typed ..)))
  | name => exact twice_typed selectProvider _ _ (selectProvider_typed ..) (selectProvider_typed ..)
  | need =>
    apply ComputationTyping.letNeed (provider_type_formed context)
      (.returns (.native (pair_type_formed context))) (selectProvider_typed ..)
    exact twice_typed (.forceNeed 0) _ _ (.forceNeed 0) (.forceNeed 0)
  | delayed =>
    exact twice_typed (.forceThunk (.thunk selectProvider)) _ _
      (.forceThunk (.thunk (selectProvider_typed ..))) (.forceThunk (.thunk (selectProvider_typed ..)))

theorem typed (p : Policy) (c : Candidate) :
    ComputationTyping NativeWireData.rules signature .nil Fin.elim0 Fin.elim0
      (submit p c) (.returns (.native pairType)) :=
  .nativeApply (.nativeApply (.nativeLambda (data_formed .nil)
    (.nativePi (data_formed _) (.returns (.native (pair_type_formed context))))
    (.nativeLambda (data_formed _) (.returns (.native (pair_type_formed context))) (body_typed p _ _)))
    (NativeWireData.encode_typing _ _)) (NativeWireData.encode_typing _ _)

def reply (c : Candidate) : Tower.Tm 0 :=
  .pair (NativeWireData.encode (checkedReply MILCheckedChain.learned.target scope c))
    (NativeWireData.encode (checkedReply MILCheckedChain.learned.target scope rejectedCandidate))

def histories : Policy → List (List Event)
  | .need | .eager =>
    [[.selecting, .called false, .called false], [.selecting, .called true, .called true]]
  | .name | .delayed =>
    [false, true].flatMap fun i => [false, true].map fun j =>
      [.selecting, .called i, .selecting, .called j]

def report (p : Policy) (c : Candidate) := observations scope 96 (submit p c)

def invoke (eval : Operation → Tower.Tm 0 → Tower.Tm 0) (p : Policy) (arg other : Tower.Tm 0) :=
  NeedLocalSteps.runFrontier
    (extension (Operation := Operation) (StableFault := Empty) (NativeFault := Empty)
      (fun op x => .value (eval op x))) 96 [initial (.nativeApply (.nativeApply (service p) arg) other)]

/-- Supply reflexivity on the predicted word. The kernel checks that the
independently executed frontier reduces to it. Elaborator unification would
repeatedly unfold the suspended heap. -/
meta def byConversion : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Eq 3 do throwError "expected equality"
  g.assign (← Lean.Meta.mkEqRefl t.getAppArgs[2]!)

set_option maxHeartbeats 600000 in
theorem invoke_exact (eval : Operation → Tower.Tm 0 → Tower.Tm 0) (p : Policy) (arg other : Tower.Tm 0) :
    (invoke eval p arg other).map (fun m => (nativeResult m, effects m)) =
      (histories p).map (fun h => (some (Presentation.Tm.pair (eval .check (subst Fin.elim0 arg))
        (eval .check (subst Fin.elim0 other))), h)) := by
  cases p <;> run_tac byConversion

/-- Every checked primitive produces a wire data result, including
malformed and rejected inputs. Project it to a pure service. -/
def checkService {m : ℕ} (lang : Mettapedia.GSLT.LanguageDef.ValidatedCalculusLanguageDef) (place : Scope)
    (op : Operation) (x : Tower.Tm m) : Tower.Tm m :=
  match h : primitive lang place op x with
  | .value v => v
  | .stableFault f => nomatch f
  | .retryableFault _ => by cases op <;> cases h

theorem service_spec {m : ℕ} (lang : Mettapedia.GSLT.LanguageDef.ValidatedCalculusLanguageDef) (place : Scope) :
    primitive (n := m) lang place = fun op x => .value (checkService lang place op x) := by
  funext op x
  cases op <;> rfl

theorem service_reply {m : ℕ} (lang : Mettapedia.GSLT.LanguageDef.ValidatedCalculusLanguageDef)
    (place : Scope) (c : Candidate) :
    checkService (m := m) lang place .check (candidateTerm c) =
      NativeWireData.encode (checkedReply lang place c) := by
  have reply := primitive_check (n := m) lang place c
  rw [service_spec] at reply
  exact NeedReference.Produced.value.inj reply

def valueAt := checkService (m := 0) MILCheckedChain.learned.target scope

theorem primitive_value :
    primitive (n := 0) MILCheckedChain.learned.target scope =
      fun op x => .value (valueAt op x) :=
  service_spec _ _

theorem check_request (c : Candidate) :
    valueAt .check (subst Fin.elim0 (candidateTerm c)) =
      NativeWireData.encode (checkedReply MILCheckedChain.learned.target scope c) := by
  simp only [candidateTerm, NativeWireData.subst_encode]
  exact service_reply ..

theorem report_exact (p : Policy) (c : Candidate) :
    report p c = (histories p).map (fun h => (some (reply c), h)) := by
  unfold report observations PolarizedNeedProviderWorkload.frontier
  rw [primitive_value]
  have h := invoke_exact valueAt p (candidateTerm c) (candidateTerm rejectedCandidate)
  rw [check_request, check_request] at h
  exact h

def steps : Policy → Nat
  | .eager => 25
  | .name => 30
  | .need | .delayed => 32

theorem work_exact (p : Policy) (c : Candidate) :
    (frontier scope 96 (submit p c)).map (fun m => (NeedReference.isHalted m, m.work.transitions)) =
      (histories p).map (fun _ => (true, steps p)) := by
  unfold PolarizedNeedProviderWorkload.frontier
  rw [primitive_value]
  cases p <;> run_tac byConversion

/-- Package the answer *after* the two effects with a native witness
whose type mentions that answer. This witnesses its own endpoint, not
that the inference engine is sound. -/
def attest (s : Source) : Source :=
  .sequenceSigma s (.returnValue (.native (.refl (.var 0))))

def attested : Tower.Tm 0 :=
  .sigma pairType (.id pairType (.var 0) (.var 0))

theorem attest_typed (p : Policy) (c : Candidate) :
    ComputationTyping NativeWireData.rules signature .nil Fin.elim0 Fin.elim0
      (attest (submit p c)) (.returns (.native attested)) := by
  have pairU {n} (Γ : Tower.Ctx n) : FormationSensitive.Typing NativeWireData.rules Γ
      pairType (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (NativeWireData.dataType_formed Γ) (.sort _)
      (NativeWireData.dataType_formed _) (.sort _) (.sorts _ _)
  exact .sequenceSigma
    ⟨_, .sort _, .sigmaForm (pairU _) (.sort _)
      (.idForm (pairU _) (.sort _) (.var 0) (.var 0)) (.sort _) (.sorts _ _)⟩
    (typed p c) (.returnValue (.native (.reflIntro (.var 0))))

def witness (t : Tower.Tm 0) : Tower.Tm 0 := .pair t (.refl t)

set_option maxHeartbeats 600000 in
theorem attest_exact (p : Policy) (c : Candidate) :
    observations scope 96 (attest (submit p c)) =
      (histories p).map (fun h => (some (witness (reply c)), h)) := by
  unfold observations PolarizedNeedProviderWorkload.frontier
  rw [primitive_value]
  let eval := fun (arg other : Tower.Tm 0) =>
    NeedLocalSteps.runFrontier
      (extension (Operation := Operation) (StableFault := Empty) (NativeFault := Empty)
        (fun op x => .value (valueAt op x))) 96
      [initial (attest (.nativeApply (.nativeApply (service p) arg) other))]
  have word (arg other : Tower.Tm 0) :
      (eval arg other).map (fun m => (nativeResult m, effects m)) =
        (histories p).map (fun h => (some (witness (.pair
          (valueAt .check (subst Fin.elim0 arg)) (valueAt .check (subst Fin.elim0 other)))), h)) := by
    unfold eval
    cases p <;> run_tac byConversion
  have h := word (candidateTerm c) (candidateTerm rejectedCandidate)
  rw [check_request, check_request] at h
  exact h

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderDeclaration
