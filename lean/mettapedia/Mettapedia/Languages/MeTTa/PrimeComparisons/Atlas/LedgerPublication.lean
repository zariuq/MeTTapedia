module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedPublication
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerService

/-!
# One open ledger program from source admission to resumed evidence

An isolated branch may add a key before a later read. The selected
projection becomes the first component of a dependent pair; its second
component is evidence at that projection. The comparison uses the
existing quotient of the same declaration rules. The ledger is an
extension of the operational interface, not a new definitional equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerPublication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation NativeExamples
open SharedJudgmentFragment LedgerService
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

abbrev Source := Code Tower.Head ServiceOp 2
abbrev World := WorldResult (ServiceState 2) (Tower.Tm 2) ℕ

def trial : Source := .sequenceSigma branchProgram (body.relabel Sum.inl)

def response : Tower.Tm 2 := .sigma ground identityFamily

theorem formation (op : LedgerOp) : OperationFormation Tower.rules serviceSignature (.inr op) := by
  constructor
  · cases op with
    | add | withdraw => exact ⟨.sort Tower.zero,.sort Tower.zero,.headType .legacyGround⟩
    | read =>
      refine ⟨.sort (.max Tower.zero Tower.zero),.sort _,?_⟩
      change FormationSensitive.Typing Tower.rules .nil (.sigma ground ground)
        (.head (.sort (.max Tower.zero Tower.zero)))
      exact .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
        (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)
  exact ⟨.sort Tower.zero,.sort Tower.zero,by cases op <;> exact .headType .legacyGround⟩

theorem branch_typed : Typing Tower.rules serviceSignature context branchProgram ground := by
  have pairFormed : FormationSensitive.Typing Tower.rules (.snoc context ground)
      (.sigma ground ground) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)
  exact .sequence (.headType .legacyGround) (.sort Tower.zero)
    (.headType .legacyGround) (.sort Tower.zero)
    (.choose (.call (formation .add) (.var 1)) (.returnValue (.var 1)))
    (.call (formation .read)
      (.pairIntro pairFormed (.sort _) (.var 2) (.var 1)))

theorem admitted : Judgment common.rules serviceSignature context trial response := by
  have initial : Judgment Tower.rules serviceSignature context trial response :=
    ⟨context_formed,.sequenceSigma sigma_formed (.sort _) branch_typed
      (old_typing_iff.mpr body_typing)⟩
  exact (initial.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations

def chosen (present : Bool) : Tower.Tm 2 :=
  if present then .fst (.pair keyTerm fallback) else .snd (.pair keyTerm fallback)

def checked (a : Tower.Tm 2) : Tower.Tm 2 := .pair a (.refl a)

/-- The two branches are run in their own states. The older ground
    term is the lookup key. The native body reads the original bit
    and records its own intent. -/
theorem direct (bit : Bool) (ledger : Multiset (Tower.Tm 2)) (b : BranchTrace) :
    trial.worlds servicePrimitive ids (bit,ledger) b =
      [⟨false :: b, checked (chosen true), (bit,ledger + {keyTerm}), [if bit then 30 else 40]⟩,
       ⟨true :: b, checked (chosen (decide (keyTerm ∈ ledger))), (bit,ledger),
         [if bit then 30 else 40]⟩] := by
  let argument := Tm.pair keyTerm fallback
  change ([⟨false :: b, checked (readAnswer (ledger + {keyTerm}) argument),
      (bit,ledger + {keyTerm}), [if bit then 30 else 40]⟩,
    ⟨true :: b, checked (readAnswer ledger argument), (bit,ledger),
      [if bit then 30 else 40]⟩] : List World) = _
  by_cases h : keyTerm ∈ ledger <;> simp [readAnswer,argument,key,chosen,h]

def ctx : SharedJudgmentInterpretation.Context common 2 := ⟨context,admitted.context⟩

abbrev Controller (M : Type) := Control (ServiceState 2) (Tower.Tm 2) ℕ M

def checkpoint {M : Type} (control : Controller M) (initial : ServiceState 2) (path : BranchTrace)
    (fuel : ℕ) :=
  ScopedPublication.atCut (serviceImplementation 2) ids trial initial path control fuel

theorem identity : FormationSensitive.CtxMor common.rules context ctx.raw ids := by
  intro i
  simpa only [ctx,ids,subst_ids] using
    (FormationSensitive.Typing.var (R := common.rules) (Γ := context) i)

variable {M : Type} (control : Controller M) (initial : ServiceState 2) (path : BranchTrace)

theorem interpreted {fuel : ℕ} {w : World}
    (appears : w ∈ published (checkpoint control initial path fuel)) :
    RetainedPublication.meaning ctx w.answer response := by
  have meaning := RetainedPublication.at_publication _ (service_qualified_common 2)
    admitted ctx identity initial path control (w := w) (nsteps := fuel) appears
  rwa [subst_ids] at meaning

theorem resumed {fuel extra : ℕ} {w : World}
    (appears : w ∈ delivered control (checkpoint control initial path fuel) extra) :
    RetainedPublication.meaning ctx w.answer response := by
  have meaning := RetainedPublication.at_resume _ (service_qualified_common 2)
    admitted ctx identity initial path control (w := w) (nsteps := fuel) (extra := extra) appears
  rwa [subst_ids] at meaning

theorem once (fuel extra : ℕ) :
    ((published (checkpoint control initial path fuel) ++
      delivered control (checkpoint control initial path fuel) extra ++
      pending (checkpoint control initial path (fuel + extra))).map (·.branch)).Nodup :=
  addresses ..

theorem cost_trial : cost (trial.interpret (serviceImplementation 2).handler ids) initial = 11 := by
  rcases initial with ⟨_|_,ledger⟩ <;> rfl

theorem coverage (fuel : ℕ) :
    (checkpoint control initial path fuel).search.frontier = [] ↔ 11 ≤ fuel := by
  rw [checkpoint,ScopedPublication.atCut,closed_iff,cost_trial]

theorem complete {fuel : ℕ} (h : 11 ≤ fuel) :
    (published (checkpoint control initial path fuel)).Perm
      (trial.worlds servicePrimitive ids initial path) :=
  ScopedPublication.complete _ (service_qualified_common 2) ids trial initial path control
    ((coverage ..).mpr h)

/-- The selected scope asks for an answer supported by the fallback projection.
    The authorization bit governs capture, not whether an occurrence is found. -/
def fallbackOnly (w : World) := decide (w.answer = checked (chosen false))

def ask (permit : Bool) (fuel : ℕ) :=
  ScopedPublication.report (serviceImplementation 2) ids trial initial path control
    fallbackOnly id permit fuel

theorem absence (bit permit : Bool) (ledger : Multiset (Tower.Tm 2)) (fuel : ℕ) :
    (ask control (bit,ledger) path permit fuel).EstablishesClosedAbsence ↔
      11 ≤ fuel ∧ keyTerm ∈ ledger := by
  rw [ask,ScopedPublication.closed_absence _ (service_qualified_common 2),cost_trial]
  change (11 ≤ fuel ∧ (trial.worlds servicePrimitive ids (bit,ledger) path).filter fallbackOnly = []) ↔ _
  rw [direct]
  by_cases h : keyTerm ∈ ledger <;> simp [h,fallbackOnly,checked,chosen]

theorem capture (permit : Bool) (fuel : ℕ) :
    (ask control initial path permit fuel).resume?.isSome = true ↔ fuel < 11 ∧ permit = true := by
  rw [ask,ScopedPublication.report,IsolatedObservation.captured_iff,cost_trial]
  rfl

theorem delayed :
    (published (checkpoint dfs (false,0) [] 9)).map (·.answer) = [checked (chosen true)] ∧
    (ask dfs (false,0) [] true 9).occurrences = [] ∧
    ¬ (ask dfs (false,0) [] true 9).EstablishesClosedAbsence ∧
    (ask dfs (false,0) [] true 9).resume?.isSome = true ∧
    (ask dfs (false,0) [] false 9).resume? = none ∧
    (delivered dfs (checkpoint dfs (false,0) [] 9) 2).map (·.answer) = [checked (chosen false)] ∧
    (ask fifo (false,0) [] false 9).occurrences.map (·.answer) = [checked (chosen false)] := by
  refine ⟨rfl,?_,?_,?_,rfl,rfl,?_⟩
  · rw [ask,ScopedPublication.report,IsolatedObservation.received]
    rfl
  · rw [absence]
    exact fun h => (by decide : ¬ 11 ≤ 9) h.1
  · rw [capture]
    decide
  rw [ask,ScopedPublication.report,IsolatedObservation.received]
  rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerPublication
