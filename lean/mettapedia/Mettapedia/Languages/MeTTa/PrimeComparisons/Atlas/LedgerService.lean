module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationExtension
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentFragment
public import Mettapedia.Logic.WorldModel.CommitmentLedger

/-!
# A ledger of commitments as a typed service of the declaration-based execution

The declaration-based candidate fixes its execution state to one bit and its operations to three.  The
execution itself is generic in both, and extends conservatively along a lens and a sum of operations
(`ScopedComputationExtension`).  This module adds a ledger of commitments
(`Logic.WorldModel.CommitmentLedger`) beside the bit, with three typed operations: `add` and `withdraw`
one copy of a ground term, and `read` a pair of ground terms, answering its first component when the
ledger backs the first component's key and its second otherwise (`ledgerPrimitive`, `servicePrimitive`).

* **Old programs run unchanged** (`old_worlds`, `old_typing_iff`): a program of the native operations has
  exactly its old worlds, each keeping the ledger it started with, and its old typing.
* **The service is qualified** in the candidate's own sense, under the native rules and under the rules
  of the definition `common` (`serviceImplementation`, `service_qualified`, `service_qualified_common`):
  its handler realizes its worlds exactly, and every answer has its declared type; the read's answers
  are projections of its argument, whose second component lives in a constant fibre.
* **Controls on actual runs**:
  - copies count: after adding a key twice and withdrawing it once, the read still finds it
    (`copy_control`);
  - reads are not stale: after adding and withdrawing it once, the read no longer finds it
    (`stale_control`);
  - branches keep their own ledgers: in the branch that added the key the read finds it, in the other
    it does not (`branch_control`).
* **Merge law** (`readAnswer_eq_of_support_eq`, `readAnswer_add`): a read depends only on the support of
  the ledger, and on merged ledgers it finds a key backed by either.
* **Keys are compared as syntax.**  Membership is reflected by a map of keys exactly when the map is
  injective (`keys_reflected_iff_injective`).  Restricted to the keys a read can address, it is reflected
  exactly when no addressable key collides with any other key (`keys_reflected_on_iff`); collisions among
  unaddressable keys do not matter (`Control.unaddressable_collision`).  Every term is addressable by this
  service's read, as the key of a pair; reads restricted to other arguments address only first
  projections.  A substitution that identifies two keys changes a read
  (`substitution_merges_keys`), and a key convertible to a backed one but syntactically different is
  not found (`conversion_not_identification`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.Algebra.FocusedAccess

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerService

open Presentation Presentation.ScopedComputation Presentation.ScopedComputation.NativeExamples
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.Logic.WorldModel.CommitmentLedger (support)

/-- The operations of the ledger service. -/
inductive LedgerOp where
  | add
  | withdraw
  | read
  deriving DecidableEq, Repr

/-- The declared types: `add` and `withdraw` take and return a ground term; `read` takes a pair of
ground terms, whose second component lives in the constant fibre `ground`, and returns a ground term. -/
def ledgerSignature : OperationSignature Tower.Head LedgerOp where
  input
    | .add => ground
    | .withdraw => ground
    | .read => .sigma ground ground
  output
    | .add => ground
    | .withdraw => ground
    | .read => ground

/-- The operations of the service: the native ones and the ledger's. -/
abbrev ServiceOp := Operation ⊕ LedgerOp

/-- The declared types of the service. -/
def serviceSignature : OperationSignature Tower.Head ServiceOp := signature.merge ledgerSignature

/-- The state of the service: the native bit beside a ledger of terms. -/
abbrev ServiceState (m : ℕ) := Bool × Multiset (Tower.Tm m)

/-- The key of a read: the first component of a pair, or the first projection of anything else. -/
def key {m : ℕ} : Tower.Tm m → Tower.Tm m
  | .pair first _ => first
  | argument => .fst argument

/-- The answer of a read on a ledger: the first projection of the argument when the ledger backs its
key, and the second projection otherwise. -/
def readAnswer {m : ℕ} (ledger : Multiset (Tower.Tm m)) (argument : Tower.Tm m) : Tower.Tm m :=
  if key argument ∈ ledger then .fst argument else .snd argument

/-- **The ledger's primitive worlds.** -/
def ledgerPrimitive {m : ℕ} : Worlds Tower.Head LedgerOp (ServiceState m) ℕ m
  | .add, argument, state, branch => [⟨branch, argument, (state.1, state.2 + {argument}), []⟩]
  | .withdraw, argument, state, branch => [⟨branch, argument, (state.1, state.2.erase argument), []⟩]
  | .read, argument, state, branch => [⟨branch, readAnswer state.2 argument, state, []⟩]

/-- **The service's primitive worlds**: the native operations act on the bit through the left slot,
the ledger's on the ledger. -/
def servicePrimitive {m : ℕ} : Worlds Tower.Head ServiceOp (ServiceState m) ℕ m :=
  Sum.elim (framed Slots.left id (primitiveWorlds (n := m))) ledgerPrimitive

/-! ## Old programs run unchanged -/

/-- **Old programs run unchanged**: a program of the native operations, relabelled into the service, has
exactly its old worlds, each keeping the ledger it started with. -/
theorem old_worlds {n m : ℕ} (σ : Sub Tower.Head n m) (program : Code Tower.Head Operation n)
    (state : ServiceState m) (branch : BranchTrace) :
    (program.relabel Sum.inl).worlds servicePrimitive σ state branch =
      (program.worlds (primitiveWorlds (n := m)) σ state.1 branch).map (WorldResult.frame Slots.left id state) :=
  Code.worlds_focus Slots.left id (primitiveWorlds (n := m)) servicePrimitive Sum.inl (fun _ => rfl) σ program
    state branch

/-- **And keep their typing.** -/
theorem old_typing_iff {R : Rules Tower.Head} {n : ℕ} {Γ : Ctx Tower.Head n}
    {program : Code Tower.Head Operation n} {A : Tm Tower.Head n} :
    Typing R serviceSignature Γ (program.relabel Sum.inl) A ↔ Typing R signature Γ program A :=
  typing_relabel_iff Sum.inl (fun _ => rfl) (fun _ => rfl)

/-! ## The service is qualified -/

/-- **Every answer of the ledger has its declared type**, under any rules: `add` and `withdraw` return
their argument, and `read` a projection of its pair. -/
theorem ledger_preserves (R : Rules Tower.Head) {m : ℕ} (Δ : Ctx Tower.Head m) :
    PrimitivePreserves R ledgerSignature Δ (ledgerPrimitive (m := m)) := by
  intro operation argument state branch output _ typed member
  cases operation with
  | add =>
      rw [List.mem_singleton.mp member]
      exact typed
  | withdraw =>
      rw [List.mem_singleton.mp member]
      exact typed
  | read =>
      rw [List.mem_singleton.mp member]
      have pairTyped : FormationSensitive.Typing R Δ argument (.sigma ground ground) := typed
      show FormationSensitive.Typing R Δ (readAnswer state.2 argument) ground
      unfold readAnswer
      split
      · exact .fstElim pairTyped
      · exact .sndElim pairTyped

/-- The handler of the ledger's operations. -/
def ledgerHandler {m : ℕ} : LedgerOp → Tower.Tm m → Program (ServiceState m) (Tower.Tm m) ℕ
  | .add, argument => .read fun state => .write (state.1, state.2 + {argument}) (.pure argument)
  | .withdraw, argument => .read fun state => .write (state.1, state.2.erase argument) (.pure argument)
  | .read, argument => .read fun state => .pure (readAnswer state.2 argument)

/-- **The service implementation**: the native handler focused on the bit, beside the ledger's. -/
def serviceImplementation (m : ℕ) :
    ImplementationStudy.Implementation Tower.Head ServiceOp (ServiceState m) ℕ m where
  handler
    | .inl operation, argument => (handler operation argument).focus Slots.left id
    | .inr operation, argument => ledgerHandler operation argument
  primitive := servicePrimitive

/-- **The handler realizes the worlds exactly.** -/
theorem service_realizes (m : ℕ) : ImplementationStudy.Realizes (serviceImplementation m) := by
  intro operation argument state branch
  cases operation with
  | inl operation =>
      show runWorldsAt ((handler operation argument).focus Slots.left id) state branch =
        (primitiveWorlds operation argument state.1 branch).map (WorldResult.frame Slots.left id state)
      rw [run_focus, handler_realizes]
      rfl
  | inr operation => cases operation <;> rfl

/-- The native primitives keep their types under the rules of any qualified native execution. -/
theorem service_preserves_of {R : Rules Tower.Head} {m : ℕ}
    (native : ∀ Δ : Ctx Tower.Head m, PrimitivePreserves R signature Δ (primitiveWorlds (n := m))) :
    ImplementationStudy.Preserves R serviceSignature (serviceImplementation m) := fun Δ =>
  (primitive_merge_iff _ _).mpr ⟨(native Δ).frame Slots.left id, ledger_preserves R Δ⟩

/-- **The service is qualified under the native rules.** -/
theorem service_qualified (m : ℕ) :
    (ImplementationStudy.specification Tower.rules serviceSignature).Satisfies (serviceImplementation m) := by
  intro requirement _
  cases requirement with
  | exactWorlds => exact service_realizes m
  | nativeResults =>
      exact service_preserves_of fun Δ =>
        (ImplementationStudy.Native.qualified m) .nativeResults (by simp [ImplementationStudy.specification]) Δ

/-- **And under the rules of the definition `common`**, whose execution is the native one. -/
theorem service_qualified_common (m : ℕ) :
    (ImplementationStudy.specification SharedJudgmentFragment.common.rules serviceSignature).Satisfies
      (serviceImplementation m) := by
  intro requirement _
  cases requirement with
  | exactWorlds => exact service_realizes m
  | nativeResults =>
      exact service_preserves_of fun Δ =>
        (SharedJudgmentFragment.common_execution m) .nativeResults
          (by simp [ImplementationStudy.specification]) Δ

/-! ## Merge law -/

/-- **A read depends only on the support of the ledger.** -/
theorem readAnswer_eq_of_support_eq {m : ℕ} {first second : Multiset (Tower.Tm m)}
    (same : support first = support second) (argument : Tower.Tm m) :
    readAnswer first argument = readAnswer second argument := by
  have member : key argument ∈ first ↔ key argument ∈ second := by
    change key argument ∈ support first ↔ key argument ∈ support second
    rw [same]
  unfold readAnswer
  simp only [member]

/-- **On merged ledgers a read finds a key backed by either.** -/
theorem readAnswer_add {m : ℕ} (first second : Multiset (Tower.Tm m)) (argument : Tower.Tm m) :
    readAnswer (first + second) argument =
      if key argument ∈ first ∨ key argument ∈ second then .fst argument else .snd argument := by
  unfold readAnswer
  simp only [Multiset.mem_add]

/-! ## Controls on actual runs -/

/-- The older and newer variables of the native context, as the key and the fallback of a read. -/
abbrev keyTerm : Tower.Tm 2 := .var 1
abbrev fallback : Tower.Tm 2 := .var 0

/-- Add the key twice, withdraw it once, then read. -/
def copyProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) (.var 1))
    (.sequence (.call (.inr .add) (.var 2))
      (.sequence (.call (.inr .withdraw) (.var 3))
        (.call (.inr .read) (.pair (.var 4) (.var 3)))))

/-- Add the key once, withdraw it once, then read. -/
def staleProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) (.var 1))
    (.sequence (.call (.inr .withdraw) (.var 2))
      (.call (.inr .read) (.pair (.var 3) (.var 2))))

/-- Choose between adding the key and returning it, then read. -/
def branchProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.choose (.call (.inr .add) (.var 1)) (.returnValue (.var 1)))
    (.call (.inr .read) (.pair (.var 2) (.var 1)))

/-- **Copies count**: after adding the key twice and withdrawing it once, the read still finds it. -/
theorem copy_control (bit : Bool) :
    (copyProgram.worlds servicePrimitive ids (bit, 0) []).map (·.answer) =
      [.fst (.pair keyTerm fallback)] := by
  cases bit <;> decide

/-- **Reads are not stale**: after adding the key and withdrawing it, the read no longer finds it. -/
theorem stale_control (bit : Bool) :
    (staleProgram.worlds servicePrimitive ids (bit, 0) []).map (·.answer) =
      [.snd (.pair keyTerm fallback)] := by
  cases bit <;> decide

/-- **Branches keep their own ledgers**: the branch that added the key finds it, the other does not. -/
theorem branch_control (bit : Bool) :
    (branchProgram.worlds servicePrimitive ids (bit, 0) []).map (·.answer) =
      [.fst (.pair keyTerm fallback), .snd (.pair keyTerm fallback)] := by
  cases bit <;> decide

/-! ## Keys are compared as syntax -/

/-- **Membership is reflected by a map of keys exactly when the map is injective.** -/
theorem keys_reflected_iff_injective {α β : Type*} [DecidableEq β] (f : α → β) :
    (∀ (ledger : Multiset α) (k : α), f k ∈ ledger.map f → k ∈ ledger) ↔ Function.Injective f := by
  constructor
  · intro reflected first second same
    have member := reflected {first} second (by rw [Multiset.map_singleton, same]; exact Multiset.mem_singleton_self _)
    exact (Multiset.mem_singleton.mp member).symm
  · intro injective ledger k member
    obtain ⟨other, otherMember, same⟩ := Multiset.mem_map.mp member
    rwa [← injective same]

/-- **Only addressable keys matter**: membership tests of addressable keys are reflected by a map of keys
exactly when no addressable key collides with any other key under the map. -/
theorem keys_reflected_on_iff {α β : Type*} [DecidableEq β] (addressable : α → Prop) (f : α → β) :
    (∀ (ledger : Multiset α) (k : α), addressable k → f k ∈ ledger.map f → k ∈ ledger) ↔
      ∀ a b, addressable a → f a = f b → a = b := by
  constructor
  · intro reflected a b reachable same
    have member := reflected {b} a reachable (by rw [Multiset.map_singleton, same]; exact Multiset.mem_singleton_self _)
    exact Multiset.mem_singleton.mp member
  · intro separated ledger k reachable member
    obtain ⟨other, otherMember, same⟩ := Multiset.mem_map.mp member
    rwa [separated k other reachable same.symm]

namespace Control

/-- Three keys, of which only the last can be addressed; the map identifies the first two. -/
def identifyFirstTwo : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- **Collisions among unaddressable keys do not matter**: identifying the two unaddressable keys
reflects every test of the addressable one, though the map is not injective. -/
theorem unaddressable_collision :
    (∀ (ledger : Multiset (Fin 3)) (k : Fin 3), k = 2 → identifyFirstTwo k ∈ ledger.map identifyFirstTwo →
        k ∈ ledger) ∧
      ¬ Function.Injective identifyFirstTwo := by
  refine ⟨(keys_reflected_on_iff (· = 2) identifyFirstTwo).mpr ?_, fun injective => ?_⟩
  · intro a b reachable same
    subst reachable
    revert same
    fin_cases b <;> decide
  · exact absurd (injective (show identifyFirstTwo 0 = identifyFirstTwo 1 from rfl)) (by decide)

end Control

/-- Add the older variable, then read the newer one against the older. -/
def mergeProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) (.var 1)) (.call (.inr .read) (.pair (.var 1) (.var 2)))

/-- The substitution sending both variables to the newer one. -/
def collapse : Sub Tower.Head 2 2 := fun _ => .var 0

/-- **A substitution that identifies two keys changes a read**: run directly, the read misses its key;
run after substituting both variables by one, it finds it.  Substituting into the direct answers gives
the other projection. -/
theorem substitution_merges_keys :
    ((mergeProgram.substitute collapse).worlds servicePrimitive ids (false, 0) []).map (·.answer) =
        [.fst (.pair (.var 0) (.var 0))] ∧
      ((mergeProgram.worlds servicePrimitive ids (false, 0) []).map (·.answer)).map (subst collapse) =
        [.snd (.pair (.var 0) (.var 0))] := by
  constructor <;> decide

/-- Add the key, then read a convertible but different key. -/
def conversionProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) (.var 1))
    (.call (.inr .read) (.pair (.fst (.pair (.var 2) (.var 1))) (.var 1)))

/-- **Keys are not identified up to conversion**: the first projection of a pair whose first component is
the backed key converts to it, yet the read does not find it. -/
theorem conversion_not_identification :
    (conversionProgram.worlds servicePrimitive ids (false, 0) []).map (·.answer) =
      [.snd (.pair (.fst (.pair keyTerm fallback)) fallback)] := by
  decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerService
