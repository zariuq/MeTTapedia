module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerService
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextualCategory

/-!
# Which context maps commute with the ledger service

A context map `τ : Sub m k` acts on a run of the ledger service (`Atlas.LedgerService`) in two places:
on its answers, which are terms of the context, and on its state, whose ledger holds terms of the
context (`reindexState`).  The run commutes with `τ` when running under `τ` from the reindexed state
gives the reindexed worlds of the original run.

* **Through every program** (`worlds_reindex`, `worlds_reindex_iff`): for any primitive worlds and
  any action on states, every scoped program commutes with a context map exactly when the primitives
  do.  This extends commutation of answers under a fixed state to states that mention the context.
* **The exact condition for the service** (`service_commutes_iff`, `programs_commute_iff`): a context
  map commutes with the service exactly when it is injective on terms and sends no variable to a pair.
  The native operations and `add` commute with every map (`native_commutes`, `add_commutes`); `withdraw`
  needs injectivity (`withdraw_commutes_iff`); `read` needs both (`read_commutes_iff`).
* **Positive**: injective renamings commute, weakening among them (`rename_injective`,
  `renaming_commutes`, `weakening_commutes`).
* **Two distinct failures, on typed programs and typed context maps** (`alias_control`, `pair_control`,
  `failures_distinct`):
  - identifying two ground variables sends no variable to a pair, yet a withdrawal of one removes the
    other's entry;
  - sending a pair variable to a pair of ground variables reflects membership of every term on the
    ledger its program builds, yet the key the read extracts is no longer the substituted key.
* **Other key disciplines** (`uniform_read_commutes_iff`, `uniform_misses_pair_key`, `named_commutes`):
  a read that never inspects its argument commutes with every injective map but misses a key presented
  inside a pair; keys drawn from names outside the term language commute with every context map.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerReindexing

open Presentation Presentation.ScopedComputation Presentation.ScopedComputation.NativeExamples
open LedgerService

/-! ## Reindexing runs whose state mentions the context -/

section Generic

variable {H O : Type} {S T I : Type*} {n m k : ℕ}

/-- A world of scope `m` read in scope `k`: its answer substituted, its state reindexed, its branch and
intents kept. -/
def reindexWorld (τ : Sub H m k) (act : S → T) (world : WorldResult S (Tm H m) I) :
    WorldResult T (Tm H k) I :=
  { branch := world.branch, answer := subst τ world.answer, state := act world.state,
    intents := world.intents }

/-- Primitive worlds commute with a context map `τ` acting on states by `act`. -/
def CommutesAt (τ : Sub H m k) (act : S → T) (source : Worlds H O S I m)
    (target : Worlds H O T I k) : Prop :=
  ∀ operation argument state branch,
    target operation (subst τ argument) (act state) branch =
      (source operation argument state branch).map (reindexWorld τ act)

/-- **Through every program**: primitives that commute with a context map make every scoped program
commute with it, under every environment. -/
theorem worlds_reindex {τ : Sub H m k} {act : S → T} {source : Worlds H O S I m}
    {target : Worlds H O T I k} (commutes : CommutesAt τ act source target)
    (σ : Sub H n m) (program : Code H O n) (state : S) (branch : BranchTrace) :
    program.worlds target (subComp τ σ) (act state) branch =
      (program.worlds source σ state branch).map (reindexWorld τ act) := by
  induction program generalizing state branch with
  | returnValue value =>
      simp only [Code.worlds, List.map_cons, List.map_nil, reindexWorld, subst_subComp]
  | call operation argument =>
      simp only [Code.worlds]
      rw [← subst_subComp]
      exact commutes operation (subst σ argument) state branch
  | choose left right ihLeft ihRight =>
      simp only [Code.worlds, List.map_append, ihLeft, ihRight]
  | sequence first body ihFirst ihBody =>
      simp only [Code.worlds, ihFirst, List.flatMap_map, List.map_flatMap]
      congr 1
      funext prior
      simp only [reindexWorld]
      rw [← subComp_consSub, ihBody, List.map_map, List.map_map]
      rfl
  | sequenceSigma first body ihFirst ihBody =>
      simp only [Code.worlds, ihFirst, List.flatMap_map, List.map_flatMap]
      congr 1
      funext prior
      simp only [reindexWorld]
      rw [← subComp_consSub, ihBody, List.map_map, List.map_map]
      rfl

/-- **Programs commute exactly when primitives do**, since every call is a program. -/
theorem worlds_reindex_iff {τ : Sub H m k} {act : S → T} {source : Worlds H O S I m}
    {target : Worlds H O T I k} :
    (∀ (program : Code H O m) (state : S) (branch : BranchTrace),
        program.worlds target τ (act state) branch =
          (program.worlds source ids state branch).map (reindexWorld τ act)) ↔
      CommutesAt τ act source target := by
  constructor
  · intro all operation argument state branch
    have call := all (.call operation argument) state branch
    simp only [Code.worlds, subst_ids] at call
    exact call
  · intro commutes program state branch
    exact worlds_reindex commutes ids program state branch

/-- Running a substituted program is running the program under the composed environment. -/
theorem worlds_substitute (primitive : Worlds H O S I k) (earlier : Sub H n m)
    (later : Sub H m k) (program : Code H O n) (state : S) (branch : BranchTrace) :
    (program.substitute earlier).worlds primitive later state branch =
      program.worlds primitive (subComp later earlier) state branch := by
  induction program generalizing m state branch with
  | returnValue value => simp only [Code.substitute, Code.worlds, subst_subComp]
  | call operation argument => simp only [Code.substitute, Code.worlds, subst_subComp]
  | choose left right ihLeft ihRight =>
      simp only [Code.substitute, Code.worlds, ihLeft, ihRight]
  | sequence first body ihFirst ihBody =>
      simp only [Code.substitute, Code.worlds, ihFirst]
      congr 1
      funext prior
      rw [ihBody, Code.consSub_liftSub_comp]
  | sequenceSigma first body ihFirst ihBody =>
      simp only [Code.substitute, Code.worlds, ihFirst]
      congr 1
      funext prior
      rw [ihBody, Code.consSub_liftSub_comp]

end Generic

/-! ## The exact condition for the ledger service -/

/-- A context map acts on service states: the bit is kept and every ledger entry is substituted. -/
def reindexState {m k : ℕ} (τ : Sub Tower.Head m k) (state : ServiceState m) : ServiceState k :=
  (state.1, state.2.map (subst τ))

/-- A term is a pair. -/
def IsPair {m : ℕ} (term : Tower.Tm m) : Prop :=
  ∃ first second, term = .pair first second

/-- The service commutes with a context map. -/
abbrev ServiceCommutes {m k : ℕ} (τ : Sub Tower.Head m k) : Prop :=
  CommutesAt τ (reindexState τ) (servicePrimitive (m := m)) (servicePrimitive (m := k))

/-- A first component is never the first projection of its own pair. -/
theorem ne_fst_pair {m : ℕ} (first second : Tower.Tm m) : first ≠ .fst (.pair first second) := by
  intro same
  have size := congrArg sizeOf same
  simp only [Tm.fst.sizeOf_spec, Tm.pair.sizeOf_spec] at size
  omega

theorem key_pair {m : ℕ} (first second : Tower.Tm m) : key (.pair first second) = first := rfl

theorem key_var {m : ℕ} (index : Fin m) : key (.var index : Tower.Tm m) = .fst (.var index) := rfl

/-- Keys commute with every context map that sends no variable to a pair. -/
theorem key_subst {m k : ℕ} {τ : Sub Tower.Head m k} (pairFree : ∀ index, ¬ IsPair (τ index))
    (argument : Tower.Tm m) : key (subst τ argument) = subst τ (key argument) := by
  cases argument with
  | var index =>
      show key (τ index) = .fst (τ index)
      cases image : τ index with
      | pair first second => exact absurd ⟨first, second, image⟩ (pairFree index)
      | _ => rfl
  | pair first second => rfl
  | _ => rfl

/-- **The native operations commute with every context map.** -/
theorem native_commutes {m k : ℕ} (τ : Sub Tower.Head m k) (operation : Operation)
    (argument : Tower.Tm m) (state : ServiceState m) (branch : BranchTrace) :
    servicePrimitive (.inl operation) (subst τ argument) (reindexState τ state) branch =
      (servicePrimitive (.inl operation) argument state branch).map
        (reindexWorld τ (reindexState τ)) := by
  cases operation <;> rfl

/-- **So does `add`.** -/
theorem add_commutes {m k : ℕ} (τ : Sub Tower.Head m k) (argument : Tower.Tm m)
    (state : ServiceState m) (branch : BranchTrace) :
    servicePrimitive (.inr .add) (subst τ argument) (reindexState τ state) branch =
      (servicePrimitive (.inr .add) argument state branch).map
        (reindexWorld τ (reindexState τ)) := by
  simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld]

/-- **`withdraw` commutes exactly with the maps injective on terms.** -/
theorem withdraw_commutes_iff {m k : ℕ} (τ : Sub Tower.Head m k) :
    (∀ argument state branch,
        servicePrimitive (.inr .withdraw) (subst τ argument) (reindexState τ state) branch =
          (servicePrimitive (.inr .withdraw) argument state branch).map
            (reindexWorld τ (reindexState τ))) ↔
      Function.Injective (subst τ) := by
  constructor
  · intro commutes first second same
    by_contra different
    have run := commutes first (false, {second}) []
    have absent : first ∉ ({second} : Multiset (Tower.Tm m)) := by
      simpa only [Multiset.mem_singleton] using different
    simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, same,
      Multiset.erase_singleton, Multiset.erase_of_notMem absent] at run
  · intro injective argument state branch
    simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld,
      Multiset.map_erase _ injective]

/-- **`read` commutes exactly with the maps injective on terms that send no variable to a pair.** -/
theorem read_commutes_iff {m k : ℕ} (τ : Sub Tower.Head m k) :
    (∀ argument state branch,
        servicePrimitive (.inr .read) (subst τ argument) (reindexState τ state) branch =
          (servicePrimitive (.inr .read) argument state branch).map
            (reindexWorld τ (reindexState τ))) ↔
      Function.Injective (subst τ) ∧ ∀ index, ¬ IsPair (τ index) := by
  constructor
  · intro commutes
    refine ⟨fun first second same => ?_, fun index ⟨first, second, image⟩ => ?_⟩
    · by_contra different
      have run := commutes (.pair first first) (false, {second}) []
      simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, readAnswer, key_pair,
        subst, same, different] at run
    · have run := commutes (.var index) (false, {.fst (.var index)}) []
      simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, readAnswer, key_pair,
        key_var, subst, image, ne_fst_pair] at run
  · rintro ⟨injective, pairFree⟩ argument state branch
    have member : key (subst τ argument) ∈ state.2.map (subst τ) ↔ key argument ∈ state.2 := by
      rw [key_subst pairFree]
      exact Multiset.mem_map_of_injective injective
    by_cases backed : key argument ∈ state.2 <;>
      simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, readAnswer, member,
        backed, subst]

/-- **Exactly the context maps injective on terms that send no variable to a pair commute with the
service.** -/
theorem service_commutes_iff {m k : ℕ} (τ : Sub Tower.Head m k) :
    ServiceCommutes τ ↔ Function.Injective (subst τ) ∧ ∀ index, ¬ IsPair (τ index) := by
  constructor
  · intro commutes
    exact (read_commutes_iff τ).mp fun argument state branch =>
      commutes (.inr .read) argument state branch
  · intro conditions operation argument state branch
    rcases operation with operation | operation
    · exact native_commutes τ operation argument state branch
    · cases operation with
      | add => exact add_commutes τ argument state branch
      | withdraw => exact (withdraw_commutes_iff τ).mpr conditions.1 argument state branch
      | read => exact (read_commutes_iff τ).mpr conditions argument state branch

/-- **Through every program of the service.** -/
theorem programs_commute_iff {m k : ℕ} (τ : Sub Tower.Head m k) :
    (∀ (program : Code Tower.Head ServiceOp m) (state : ServiceState m) (branch : BranchTrace),
        program.worlds servicePrimitive τ (reindexState τ state) branch =
          (program.worlds servicePrimitive ids state branch).map
            (reindexWorld τ (reindexState τ))) ↔
      Function.Injective (subst τ) ∧ ∀ index, ¬ IsPair (τ index) :=
  worlds_reindex_iff.trans (service_commutes_iff τ)

/-! ## Injective renamings commute -/

/-- Renaming along an injective map of variables is injective on terms: a substitution undoes it. -/
theorem rename_injective {H : Type} {n m : ℕ} {r : Ren n m} (injective : Function.Injective r) :
    Function.Injective (rename r : Tm H n → Tm H m) := by
  classical
  let back : Sub H m n := fun index =>
    ((Function.partialInv r index).map Tm.var).getD (.lam (.var 0))
  have inverse : subComp back (renSub r) = ids := by
    funext index
    show back (r index) = .var index
    simp [back, Function.partialInv_left injective]
  intro first second same
  have image := congrArg (subst back) same
  rwa [← subst_renSub, ← subst_renSub, subst_subComp, subst_subComp, inverse, subst_ids,
    subst_ids] at image

/-- **Every injective renaming commutes with the service**, through every program. -/
theorem renaming_commutes {m k : ℕ} {r : Ren m k} (injective : Function.Injective r) :
    ServiceCommutes (renSub (Head := Tower.Head) r) := by
  refine (service_commutes_iff _).mpr ⟨fun first second same => ?_, ?_⟩
  · rw [subst_renSub, subst_renSub] at same
    exact rename_injective injective same
  · rintro index ⟨first, second, image⟩
    simp [renSub] at image

/-- **Weakening commutes**: a ledger program runs in a context extended by an unused variable exactly
as before. -/
theorem weakening_commutes {m : ℕ} : ServiceCommutes (renSub (Head := Tower.Head) (wk : Ren m (m + 1))) :=
  renaming_commutes (Fin.succ_injective m)

/-! ## Two distinct failures, on typed programs and typed context maps -/

/-- One ground variable. -/
def oneGround : Tower.Ctx 1 := .snoc .nil ground

theorem oneGround_formed : FormationSensitive.ContextFormation Tower.rules oneGround :=
  .snoc .nil (.headType .legacyGround) (.sort Tower.zero)

/-- The pair type `Σ ground ground`, whose fibre is constant. -/
theorem pairType_formed {n : ℕ} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing Tower.rules Γ (.sigma ground ground)
      (.head (.sort (.max Tower.zero Tower.zero))) :=
  .sigmaForm (.headType .legacyGround) (.sort Tower.zero) (.headType .legacyGround)
    (.sort Tower.zero) (.sorts Tower.zero Tower.zero)

/-- One variable of the pair type. -/
def onePair : Tower.Ctx 1 := .snoc .nil (.sigma ground ground)

theorem onePair_formed : FormationSensitive.ContextFormation Tower.rules onePair :=
  .snoc .nil pairType_formed (.sort _)

/-- The two ground variables of the native context, identified. -/
def identify : Sub Tower.Head 2 1 := fun _ => .var 0

theorem identify_typed : FormationSensitive.CtxMor Tower.rules context oneGround identify := by
  intro index
  fin_cases index <;> exact .var 0

/-- The pair variable, sent to the pair of the two ground variables. -/
def pairing : Sub Tower.Head 1 2 := fun _ => .pair (.var 1) (.var 0)

theorem pairing_typed : FormationSensitive.CtxMor Tower.rules onePair context pairing := by
  intro index
  fin_cases index
  exact .pairIntro pairType_formed (.sort _) (.var 1) (.var 0)

/-- The native context, one ground variable and one pair variable, as formed contexts. -/
def twoGrounds : FormationSensitiveContextual.Context Tower.rules := ⟨2, context, context_formed⟩
def groundOne : FormationSensitiveContextual.Context Tower.rules := ⟨1, oneGround, oneGround_formed⟩
def pairOne : FormationSensitiveContextual.Context Tower.rules := ⟨1, onePair, onePair_formed⟩

/-- The identification, as a morphism of formed contexts. -/
def identifyMap : FormationSensitiveContextual.Hom groundOne twoGrounds := ⟨identify, identify_typed⟩

/-- The pairing, as a morphism of formed contexts. -/
def pairingMap : FormationSensitiveContextual.Hom twoGrounds pairOne := ⟨pairing, pairing_typed⟩

/-- The ledger's operations are formed by the native rules. -/
theorem ledger_formation (operation : LedgerOp) :
    OperationFormation Tower.rules serviceSignature (.inr operation) := by
  cases operation with
  | add => exact ⟨⟨_, .sort Tower.zero, .headType .legacyGround⟩, ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩
  | withdraw =>
      exact ⟨⟨_, .sort Tower.zero, .headType .legacyGround⟩, ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩
  | read => exact ⟨⟨_, .sort _, pairType_formed⟩, ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩

/-- Add `y`, withdraw `z`, then read the pair `(y, z)`, in the context `y z : ground`. -/
def aliasProgram : Code Tower.Head ServiceOp 2 :=
  .sequence (.call (.inr .add) (.var 1))
    (.sequence (.call (.inr .withdraw) (.var 1)) (.call (.inr .read) (.pair (.var 3) (.var 2))))

theorem aliasProgram_typed : Typing Tower.rules serviceSignature context aliasProgram ground :=
  .sequence (.headType .legacyGround) (.sort Tower.zero) (.headType .legacyGround) (.sort Tower.zero)
    (.call (ledger_formation .add) (.var 1))
    (.sequence (.headType .legacyGround) (.sort Tower.zero) (.headType .legacyGround)
      (.sort Tower.zero) (.call (ledger_formation .withdraw) (.var 1))
      (.call (ledger_formation .read) (.pairIntro pairType_formed (.sort _) (.var 3) (.var 2))))

/-- Add the first projection of `x`, then read `x`, in the context `x : Σ ground ground`. -/
def pairProgram : Code Tower.Head ServiceOp 1 :=
  .sequence (.call (.inr .add) (.fst (.var 0))) (.call (.inr .read) (.var 1))

theorem pairProgram_typed : Typing Tower.rules serviceSignature onePair pairProgram ground :=
  .sequence (.headType .legacyGround) (.sort Tower.zero) (.headType .legacyGround) (.sort Tower.zero)
    (.call (ledger_formation .add) (.fstElim (.var 0))) (.call (ledger_formation .read) (.var 1))

/-- **Aliasing.** Run directly, withdrawing `z` leaves `y` backed and the read finds it; run after
identifying `y` and `z`, the withdrawal removes the only copy and the read misses. -/
theorem alias_control :
    ((aliasProgram.substitute identify).worlds servicePrimitive ids
        (reindexState identify (false, 0)) []).map (fun world => (world.answer, world.state)) =
        [(.snd (.pair (.var 0) (.var 0)), (false, 0))] ∧
      (aliasProgram.worlds servicePrimitive ids ((false, 0) : ServiceState 2) []).map
          (fun world => (subst identify world.answer, world.state)) =
        [(.fst (.pair (.var 0) (.var 0)), (false, {.var 1}))] := by
  constructor <;> decide

/-- **A variable turned into a pair.** Run directly, the read finds the key `fst x` it added; run after
sending `x` to `(a, b)`, it extracts the key `a`, which is not the added `fst (a, b)`.  Both runs build
the ledger of that one added entry. -/
theorem pair_control :
    ((pairProgram.substitute pairing).worlds servicePrimitive ids
        (reindexState pairing (false, 0)) []).map (fun world => (world.answer, world.state)) =
        [(.snd (.pair (.var 1) (.var 0)), (false, {.fst (.pair (.var 1) (.var 0))}))] ∧
      (pairProgram.worlds servicePrimitive ids ((false, 0) : ServiceState 1) []).map
          (fun world => (subst pairing world.answer, world.state)) =
        [(.fst (.pair (.var 1) (.var 0)), (false, {.fst (.var 0)}))] := by
  constructor <;> decide

/-- The only term the pairing sends to `fst (a, b)` is `fst x`. -/
theorem pairing_fibre (term : Tower.Tm 1)
    (same : subst pairing term = .fst (.pair (.var 1) (.var 0))) : term = .fst (.var 0) := by
  cases term with
  | fst inner =>
      cases inner with
      | var index =>
          fin_cases index
          rfl
      | pair first second =>
          simp only [subst, Tm.fst.injEq, Tm.pair.injEq] at same
          exfalso
          cases first with
          | var index =>
              fin_cases index
              simp [pairing] at same
          | _ => simp [subst] at same
      | _ => simp [subst] at same
  | var index =>
      fin_cases index
      simp [subst, pairing] at same
  | _ => simp [subst] at same

/-- **The two failures are distinct.**  The identification sends no variable to a pair, yet is not
injective; the pairing sends a variable to a pair, yet reflects membership of every term on the ledger
its program builds. -/
theorem failures_distinct :
    (∀ index, ¬ IsPair (identify index)) ∧ ¬ Function.Injective (subst identify) ∧
      IsPair (pairing 0) ∧
      ∀ term : Tower.Tm 1, subst pairing term ∈ ({.fst (.var 0)} : Multiset (Tower.Tm 1)).map (subst pairing) →
        term ∈ ({.fst (.var 0)} : Multiset (Tower.Tm 1)) := by
  refine ⟨?_, fun injective => ?_, ⟨_, _, rfl⟩, fun term member => ?_⟩
  · rintro index ⟨first, second, image⟩
    simp [identify] at image
  · have same : subst identify (.var 0 : Tower.Tm 2) = subst identify (.var 1) := rfl
    exact absurd (injective same) (by decide)
  · rw [Multiset.map_singleton, Multiset.mem_singleton] at member
    rw [Multiset.mem_singleton]
    exact pairing_fibre term member

/-! ## Other key disciplines -/

/-- A read whose key is the first projection of its argument, never inspected. -/
def uniformRead {m : ℕ} (ledger : Multiset (Tower.Tm m)) (argument : Tower.Tm m) : Tower.Tm m :=
  if .fst argument ∈ ledger then .fst argument else .snd argument

/-- **Uniform keys commute exactly with the maps injective on terms**, whether or not a variable is
sent to a pair. -/
theorem uniform_read_commutes_iff {m k : ℕ} (τ : Sub Tower.Head m k) :
    (∀ ledger argument,
        subst τ (uniformRead ledger argument) = uniformRead (ledger.map (subst τ)) (subst τ argument)) ↔
      Function.Injective (subst τ) := by
  constructor
  · intro commutes first second same
    by_contra different
    have run := commutes {.fst second} first
    simp [uniformRead, subst, same, different] at run
  · intro injective ledger argument
    have member : Tm.fst (subst τ argument) ∈ ledger.map (subst τ) ↔ Tm.fst argument ∈ ledger := by
      show subst τ (Tm.fst argument) ∈ ledger.map (subst τ) ↔ Tm.fst argument ∈ ledger
      exact Multiset.mem_map_of_injective injective
    by_cases backed : Tm.fst argument ∈ ledger <;> simp [uniformRead, member, backed, subst]

/-- **But a uniform read misses a key presented inside a pair**, which the service's read finds;
finding it would need keys compared up to conversion. -/
theorem uniform_misses_pair_key {m : ℕ} (added fallback : Tower.Tm m) :
    uniformRead {added} (.pair added fallback) = .snd (.pair added fallback) ∧
      readAnswer {added} (.pair added fallback) = .fst (.pair added fallback) := by
  constructor
  · simp [uniformRead, (ne_fst_pair added fallback).symm]
  · simp [readAnswer, key_pair]

/-- Ledger operations whose keys are names outside the term language. -/
inductive NamedOp (Name : Type) where
  | add (name : Name)
  | withdraw (name : Name)
  | read (name : Name)

/-- The worlds of named keys: the ledger holds names; terms are only passed through. -/
def namedPrimitive {Name : Type} [DecidableEq Name] {m : ℕ} :
    Worlds Tower.Head (NamedOp Name) (Bool × Multiset Name) ℕ m
  | .add name, argument, state, branch => [⟨branch, argument, (state.1, state.2 + {name}), []⟩]
  | .withdraw name, argument, state, branch =>
      [⟨branch, argument, (state.1, state.2.erase name), []⟩]
  | .read name, argument, state, branch =>
      [⟨branch, if name ∈ state.2 then .fst argument else .snd argument, state, []⟩]

/-- **Named keys commute with every context map**, pairs and identifications included. -/
theorem named_commutes {Name : Type} [DecidableEq Name] {m k : ℕ} (τ : Sub Tower.Head m k) :
    CommutesAt τ id (namedPrimitive (Name := Name) (m := m)) (namedPrimitive (m := k)) := by
  intro operation argument state branch
  cases operation with
  | add name => rfl
  | withdraw name => rfl
  | read name =>
      by_cases backed : name ∈ state.2 <;> simp [namedPrimitive, reindexWorld, backed, subst]

/-- **Through every program.** -/
theorem named_programs_commute {Name : Type} [DecidableEq Name] {m k : ℕ} (τ : Sub Tower.Head m k)
    (program : Code Tower.Head (NamedOp Name) m) (state : Bool × Multiset Name)
    (branch : BranchTrace) :
    program.worlds namedPrimitive τ state branch =
      (program.worlds namedPrimitive ids state branch).map (reindexWorld τ id) :=
  worlds_reindex_iff.mpr (named_commutes τ) program state branch

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerReindexing
