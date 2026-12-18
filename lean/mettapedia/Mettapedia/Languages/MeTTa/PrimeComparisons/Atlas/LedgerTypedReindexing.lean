module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerReindexing
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPreservation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativePreservation

/-!
# Typed runs of the ledger service under a context map

`Atlas.LedgerReindexing` characterizes the context maps that commute with the ledger service on every
state and every argument.  Typed programs started from an empty ledger reach fewer states and pass
fewer arguments: every ledger entry has the ground type, and every read argument has the pair type
`Σ ground ground`.  This module gives the exact condition for them.

* **Typed runs commute through every program** (`worlds_reindex_typed`, `worlds_keep_typed`): if the
  primitives commute with a context map on every typed call from a state satisfying an invariant, keep
  the invariant, and give answers their declared types, then every typed program commutes, under every
  typed environment, from every state satisfying the invariant.
* **Sufficiency for the service** (`typed_runs_commute`): from any ledger of ground terms, a context map
  commutes with every typed run when it is injective on the terms of the ground type
  (`GroundInjective`) and sends no variable of the pair type to a pair (`PairVariablesKept`).  The proof
  needs only that the first component of a typed pair has the ground type (`PairKeys`), which both rule
  packages provide by subject reduction (`tower_pairKeys`, `common_pairKeys`).
* **Necessity from the empty ledger, observing answers only** (`groundInjective_of_answers`,
  `pairVariablesKept_of_answers`): `add t; read (s, s)` separates two identified ground terms, and
  `add (fst x); read x` separates a pair variable sent to a pair.
* **The exact condition** (`typed_runs_commute_iff`, `typed_answers_commute_iff`), for the native rules
  and for the rules of the definition `common`: complete worlds and answers alone give the same
  condition, and commuting from the empty ledger already gives commuting from every ledger of ground
  terms (`commute_from_ground_ledgers`).  The identification and the pairing of `Atlas.LedgerReindexing`
  each violate one condition (`typed_controls_fail`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTypedReindexing

open Presentation Presentation.ScopedComputation Presentation.ScopedComputation.NativeExamples
open Mettapedia.Languages.MeTTa.PrimeCandidates
open LedgerService LedgerReindexing

/-! ## Typed runs commute through every program -/

theorem flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (same : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [same x List.mem_cons_self, ih fun y member => same y (List.mem_cons_of_mem x member)]

section Generic

variable {H O : Type} {S T I : Type*} {R : Rules H} {sig : OperationSignature H O}

/-- **An invariant kept by every typed call is kept along every typed run.** -/
theorem worlds_keep_typed {l n : ℕ} {Θ : Ctx H l} {Γ : Ctx H n} {code : Code H O l}
    {A : Tm H l} (typing : Typing R sig Θ code A) {source : Worlds H O S I n} (Good : S → Prop)
    (preserves : PrimitivePreserves R sig Γ source)
    (keeps : ∀ operation argument state branch output, OperationFormation R sig operation →
      FormationSensitive.Typing R Γ argument (liftClosed (sig.input operation)) → Good state →
      output ∈ source operation argument state branch → Good output.state) :
    ∀ {environment : Sub H l n} {state : S} {branch : BranchTrace}
      {output : WorldResult S (Tm H n) I},
      FormationSensitive.CtxMor R Θ Γ environment → Good state →
      output ∈ code.worlds source environment state branch → Good output.state := by
  induction typing with
  | returnValue _ =>
      intro environment state branch output _ good member
      simp only [Code.worlds, List.mem_singleton] at member
      subst output
      exact good
  | sequence _ _ _ _ firstTyping _ ihFirst ihBody =>
      intro environment state branch output typed good member
      obtain ⟨prior, priorMember, laterMember⟩ := List.mem_flatMap.mp member
      obtain ⟨later, laterIn, rfl⟩ := List.mem_map.mp laterMember
      have answer := firstTyping.worlds_preserve typed preserves priorMember
      have kept := ihBody (extendEnvironment typed answer) (ihFirst typed good priorMember) laterIn
      exact kept
  | sequenceSigma _ _ firstTyping _ ihFirst ihBody =>
      intro environment state branch output typed good member
      obtain ⟨prior, priorMember, laterMember⟩ := List.mem_flatMap.mp member
      obtain ⟨later, laterIn, rfl⟩ := List.mem_map.mp laterMember
      have answer := firstTyping.worlds_preserve typed preserves priorMember
      have kept := ihBody (extendEnvironment typed answer) (ihFirst typed good priorMember) laterIn
      exact kept
  | choose _ _ ihLeft ihRight =>
      intro environment state branch output typed good member
      rcases List.mem_append.mp member with left | right
      · exact ihLeft typed good left
      · exact ihRight typed good right
  | call declared admitted =>
      intro environment state branch output typed good member
      have argument := admitted.substitute typed
      rw [subst_liftClosed] at argument
      exact keeps _ _ state branch output declared argument good member
  | conv _ _ _ _ ih =>
      intro environment state branch output typed good member
      exact ih typed good member

/-- **Typed runs commute through every program**: primitives that commute with a context map on every
typed call from a good state, keep good states good and give answers their declared types make every
typed program commute with it, under every typed environment, from every good state. -/
theorem worlds_reindex_typed {l n k : ℕ} {Θ : Ctx H l} {Γ : Ctx H n} {code : Code H O l}
    {A : Tm H l} (typing : Typing R sig Θ code A) {τ : Sub H n k} {act : S → T}
    {source : Worlds H O S I n} {target : Worlds H O T I k} (Good : S → Prop)
    (preserves : PrimitivePreserves R sig Γ source)
    (keeps : ∀ operation argument state branch output, OperationFormation R sig operation →
      FormationSensitive.Typing R Γ argument (liftClosed (sig.input operation)) → Good state →
      output ∈ source operation argument state branch → Good output.state)
    (commutes : ∀ operation argument state branch, OperationFormation R sig operation →
      FormationSensitive.Typing R Γ argument (liftClosed (sig.input operation)) → Good state →
      target operation (subst τ argument) (act state) branch =
        (source operation argument state branch).map (reindexWorld τ act)) :
    ∀ {environment : Sub H l n} {state : S} {branch : BranchTrace},
      FormationSensitive.CtxMor R Θ Γ environment → Good state →
      code.worlds target (subComp τ environment) (act state) branch =
        (code.worlds source environment state branch).map (reindexWorld τ act) := by
  induction typing with
  | returnValue _ =>
      intro environment state branch _ _
      simp only [Code.worlds, List.map_cons, List.map_nil, reindexWorld, subst_subComp]
  | sequence _ _ _ _ firstTyping _ ihFirst ihBody =>
      intro environment state branch typed good
      simp only [Code.worlds]
      rw [ihFirst typed good, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_mem
      intro prior member
      have answer := firstTyping.worlds_preserve typed preserves member
      have kept := worlds_keep_typed firstTyping Good preserves keeps typed good member
      simp only [reindexWorld]
      rw [← subComp_consSub, ihBody (extendEnvironment typed answer) kept, List.map_map,
        List.map_map]
      rfl
  | sequenceSigma _ _ firstTyping _ ihFirst ihBody =>
      intro environment state branch typed good
      simp only [Code.worlds]
      rw [ihFirst typed good, List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_mem
      intro prior member
      have answer := firstTyping.worlds_preserve typed preserves member
      have kept := worlds_keep_typed firstTyping Good preserves keeps typed good member
      simp only [reindexWorld]
      rw [← subComp_consSub, ihBody (extendEnvironment typed answer) kept, List.map_map,
        List.map_map]
      rfl
  | choose _ _ ihLeft ihRight =>
      intro environment state branch typed good
      simp only [Code.worlds, List.map_append, ihLeft typed good, ihRight typed good]
  | call declared admitted =>
      intro environment state branch typed good
      have argument := admitted.substitute typed
      rw [subst_liftClosed] at argument
      simp only [Code.worlds]
      rw [← subst_subComp]
      exact commutes _ _ state branch declared argument good
  | conv _ _ _ _ ih =>
      intro environment state branch typed good
      exact ih typed good

end Generic

/-! ## The conditions -/

section Conditions

variable {n k : ℕ}

/-- Every ledger entry has the ground type. -/
def GroundLedger (R : Rules Tower.Head) (Γ : Tower.Ctx n) (state : ServiceState n) : Prop :=
  ∀ entry ∈ state.2, FormationSensitive.Typing R Γ entry ground

/-- The context map identifies no two distinct terms of the ground type. -/
def GroundInjective (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ first second, FormationSensitive.Typing R Γ first ground →
    FormationSensitive.Typing R Γ second ground → subst τ first = subst τ second → first = second

/-- The context map sends no variable of the read's input type `Σ ground ground` to a pair. -/
def PairVariablesKept (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ index, FormationSensitive.Typing R Γ (.var index) (.sigma ground ground) → ¬ IsPair (τ index)

/-- The first component of a pair of the read's input type has the ground type. -/
def PairKeys (R : Rules Tower.Head) (Γ : Tower.Ctx n) : Prop :=
  ∀ first second, FormationSensitive.Typing R Γ (.pair first second) (.sigma ground ground) →
    FormationSensitive.Typing R Γ first ground

/-- **The native rules type pair keys**, by subject reduction of the first projection. -/
theorem tower_pairKeys {Γ : Tower.Ctx n} (formed : FormationSensitive.ContextFormation Tower.rules Γ) :
    PairKeys Tower.rules Γ := fun first second typed =>
  (FormationSensitive.Judgment.steps_preserve_tower ⟨formed, .fstElim typed⟩
    (.single (.betaSigmaFst first second))).typing

/-- **So do the rules of the definition `common`.** -/
theorem common_pairKeys {Γ : Tower.Ctx n}
    (formed : FormationSensitive.ContextFormation SharedJudgmentFragment.common.rules Γ) :
    PairKeys SharedJudgmentFragment.common.rules Γ := fun first second typed =>
  (SharedJudgmentFragment.common_conversion.2.2.1 n Γ (.fst (.pair first second)) first ground
    ⟨formed, .fstElim typed⟩ (.betaSigmaFst first second)).typing

/-- The key of a typed read argument has the ground type. -/
theorem key_typed {R : Rules Tower.Head} {Γ : Tower.Ctx n} (pairKeys : PairKeys R Γ)
    {argument : Tower.Tm n}
    (typed : FormationSensitive.Typing R Γ argument (.sigma ground ground)) :
    FormationSensitive.Typing R Γ (key argument) ground := by
  cases argument with
  | pair first second => exact pairKeys first second typed
  | var index => exact .fstElim typed
  | _ => exact .fstElim typed

/-- The key of a typed read argument commutes with a map that keeps the pair variables. -/
theorem key_subst_typed {R : Rules Tower.Head} {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k}
    (kept : PairVariablesKept R Γ τ) {argument : Tower.Tm n}
    (typed : FormationSensitive.Typing R Γ argument (.sigma ground ground)) :
    key (subst τ argument) = subst τ (key argument) := by
  cases argument with
  | var index =>
      show key (τ index) = .fst (τ index)
      cases image : τ index with
      | pair first second => exact absurd ⟨first, second, image⟩ (kept index typed)
      | _ => rfl
  | pair first second => rfl
  | _ => rfl

end Conditions

/-! ## Sufficiency -/

section Sufficiency

variable {R : Rules Tower.Head} {n k : ℕ} {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k}

/-- **Typed calls from a ground ledger keep it ground.** -/
theorem service_keeps (operation : ServiceOp) (argument : Tower.Tm n) (state : ServiceState n)
    (branch : BranchTrace) (output : WorldResult (ServiceState n) (Tower.Tm n) ℕ)
    (typed : FormationSensitive.Typing R Γ argument (liftClosed (serviceSignature.input operation)))
    (good : GroundLedger R Γ state) (member : output ∈ servicePrimitive operation argument state branch) :
    GroundLedger R Γ output.state := by
  rcases operation with operation | operation
  · obtain ⟨world, -, rfl⟩ := List.mem_map.mp member
    exact good
  · cases operation with
    | add =>
        rw [List.mem_singleton.mp member]
        intro entry entryMember
        rcases Multiset.mem_add.mp entryMember with old | new
        · exact good entry old
        · rw [Multiset.mem_singleton.mp new]
          exact typed
    | withdraw =>
        rw [List.mem_singleton.mp member]
        intro entry entryMember
        exact good entry (Multiset.mem_of_mem_erase entryMember)
    | read =>
        rw [List.mem_singleton.mp member]
        exact good

/-- **Typed calls from a ground ledger commute** with a map injective on ground terms that keeps the
pair variables. -/
theorem service_commutes_typed (pairKeys : PairKeys R Γ) (injective : GroundInjective R Γ τ)
    (kept : PairVariablesKept R Γ τ) (operation : ServiceOp) (argument : Tower.Tm n)
    (state : ServiceState n) (branch : BranchTrace)
    (typed : FormationSensitive.Typing R Γ argument (liftClosed (serviceSignature.input operation)))
    (good : GroundLedger R Γ state) :
    servicePrimitive operation (subst τ argument) (reindexState τ state) branch =
      (servicePrimitive operation argument state branch).map (reindexWorld τ (reindexState τ)) := by
  rcases operation with operation | operation
  · exact native_commutes τ operation argument state branch
  · cases operation with
    | add => exact add_commutes τ argument state branch
    | withdraw =>
        have erase : (state.2.erase argument).map (subst τ) =
            (state.2.map (subst τ)).erase (subst τ argument) := by
          by_cases present : argument ∈ state.2
          · exact Multiset.map_erase_of_mem _ _ present
          · have absent : subst τ argument ∉ state.2.map (subst τ) := by
              intro image
              obtain ⟨entry, entryMember, same⟩ := Multiset.mem_map.mp image
              exact present (injective entry argument (good entry entryMember) typed same ▸ entryMember)
            rw [Multiset.erase_of_notMem present, Multiset.erase_of_notMem absent]
        simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, erase]
    | read =>
        have pairTyped : FormationSensitive.Typing R Γ argument (.sigma ground ground) := typed
        have keyTyped := key_typed pairKeys pairTyped
        have member : key (subst τ argument) ∈ state.2.map (subst τ) ↔ key argument ∈ state.2 := by
          rw [key_subst_typed kept pairTyped]
          constructor
          · intro image
            obtain ⟨entry, entryMember, same⟩ := Multiset.mem_map.mp image
            exact injective entry (key argument) (good entry entryMember) keyTyped same ▸ entryMember
          · exact Multiset.mem_map_of_mem _
        by_cases backed : key argument ∈ state.2 <;>
          simp [servicePrimitive, ledgerPrimitive, reindexState, reindexWorld, readAnswer, member,
            backed, subst]

/-- **Sufficiency**: a map injective on ground terms that keeps the pair variables commutes with every
typed run, under every typed environment, from every ledger of ground terms. -/
theorem typed_runs_commute
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) (injective : GroundInjective R Γ τ) (kept : PairVariablesKept R Γ τ)
    {l : ℕ} {Θ : Tower.Ctx l} {code : Code Tower.Head ServiceOp l} {A : Tower.Tm l}
    (typing : Typing R serviceSignature Θ code A) {environment : Sub Tower.Head l n}
    (typed : FormationSensitive.CtxMor R Θ Γ environment) {state : ServiceState n}
    (good : GroundLedger R Γ state) (branch : BranchTrace) :
    code.worlds servicePrimitive (subComp τ environment) (reindexState τ state) branch =
      (code.worlds servicePrimitive environment state branch).map
        (reindexWorld τ (reindexState τ)) :=
  worlds_reindex_typed typing (GroundLedger R Γ) (service_preserves_of native Γ)
    (fun operation argument state branch output _ typedArgument goodState member =>
      service_keeps operation argument state branch output typedArgument goodState member)
    (fun operation argument state branch _ typedArgument goodState =>
      service_commutes_typed pairKeys injective kept operation argument state branch typedArgument
        goodState)
    typed good

end Sufficiency

/-! ## Necessity from the empty ledger, observing answers only -/

section Necessity

variable {n k : ℕ}

/-- What the separating programs need from a rule package: the ground type and the pair type are
formed, and so are the ledger's operations. -/
structure LedgerFormed (R : Rules Tower.Head) : Prop where
  ground_formed : ∀ {m : ℕ} {Δ : Tower.Ctx m},
    FormationSensitive.Typing R Δ ground (.head (.sort Tower.zero))
  ground_universe : R.isUniverse (.sort Tower.zero)
  pair_formed : ∀ {m : ℕ} {Δ : Tower.Ctx m},
    ∃ u, R.isUniverse u ∧ FormationSensitive.Typing R Δ (.sigma ground ground) (.head u)
  operations : ∀ operation : LedgerOp, OperationFormation R serviceSignature (.inr operation)

theorem tower_ledgerFormed : LedgerFormed Tower.rules where
  ground_formed := .headType .legacyGround
  ground_universe := .sort Tower.zero
  pair_formed := ⟨_, .sort _, pairType_formed⟩
  operations := ledger_formation

/-- Weakening by one variable is a typed context map. -/
theorem weakening_typed (R : Rules Tower.Head) (Γ : Tower.Ctx n) (A : Tower.Tm n) :
    FormationSensitive.CtxMor R Γ (.snoc Γ A) projection := by
  intro index
  rw [subst_projection]
  exact .var index.succ

/-- The identity is a typed context map. -/
theorem identity_typed (R : Rules Tower.Head) (Γ : Tower.Ctx n) :
    FormationSensitive.CtxMor R Γ Γ ids := by
  intro index
  rw [subst_ids]
  exact .var index

/-- Typed programs commute with `τ` from the empty ledger, observing answers only. -/
def AnswersCommute (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ (code : Code Tower.Head ServiceOp n) (A : Tower.Tm n),
    Typing R serviceSignature Γ code A → ∀ (bit : Bool) (branch : BranchTrace),
      (code.worlds servicePrimitive τ (bit, 0) branch).map (·.answer) =
        (code.worlds servicePrimitive ids (bit, 0) branch).map (fun world => subst τ world.answer)

/-- Typed programs commute with `τ` from the empty ledger, observing complete worlds. -/
def WorldsCommute (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ (code : Code Tower.Head ServiceOp n) (A : Tower.Tm n),
    Typing R serviceSignature Γ code A → ∀ (bit : Bool) (branch : BranchTrace),
      code.worlds servicePrimitive τ (bit, 0) branch =
        (code.worlds servicePrimitive ids (bit, 0) branch).map (reindexWorld τ (reindexState τ))

theorem answersCommute_of_worlds {R : Rules Tower.Head} {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k}
    (commute : WorldsCommute R Γ τ) : AnswersCommute R Γ τ := by
  intro code A typing bit branch
  rw [commute code A typing bit branch, List.map_map]
  rfl

/-- **Identified ground terms separate**: `add t; read (s, s)` misses `s` directly and finds it after
`s` and `t` are identified. -/
theorem groundInjective_of_answers {R : Rules Tower.Head} (formedRules : LedgerFormed R)
    {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k} (commute : AnswersCommute R Γ τ) :
    GroundInjective R Γ τ := by
  intro first second firstTyped secondTyped same
  by_contra different
  have firstWeak : FormationSensitive.Typing R (.snoc Γ ground) (rename wk first) ground := by
    have weak := firstTyped.substitute (weakening_typed R Γ ground)
    simp only [subst_projection] at weak
    exact weak
  obtain ⟨u, sorted, pairFormed⟩ := formedRules.pair_formed (Δ := .snoc Γ ground)
  have typing : Typing R serviceSignature Γ
      (.sequence (.call (.inr .add) second)
        (.call (.inr .read) (.pair (rename wk first) (rename wk first)))) ground :=
    .sequence formedRules.ground_formed formedRules.ground_universe formedRules.ground_formed
      formedRules.ground_universe (.call (formedRules.operations .add) secondTyped)
      (.call (formedRules.operations .read) (.pairIntro pairFormed sorted firstWeak firstWeak))
  have run := commute _ _ typing false []
  simp [Code.worlds, servicePrimitive, ledgerPrimitive, readAnswer, key_pair, same, different,
    subst] at run

/-- **A pair variable sent to a pair separates**: `add (fst x); read x` finds `fst x` directly and misses
the substituted key after `x` becomes a pair. -/
theorem pairVariablesKept_of_answers {R : Rules Tower.Head} (formedRules : LedgerFormed R)
    {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k} (commute : AnswersCommute R Γ τ) :
    PairVariablesKept R Γ τ := by
  rintro index typed ⟨first, second, image⟩
  have varWeak : FormationSensitive.Typing R (.snoc Γ ground) (.var index.succ)
      (.sigma ground ground) := typed.substitute (weakening_typed R Γ ground)
  have typing : Typing R serviceSignature Γ
      (.sequence (.call (.inr .add) (.fst (.var index))) (.call (.inr .read) (.var index.succ)))
      ground :=
    .sequence formedRules.ground_formed formedRules.ground_universe formedRules.ground_formed
      formedRules.ground_universe (.call (formedRules.operations .add) (.fstElim typed))
      (.call (formedRules.operations .read) varWeak)
  have run := commute _ _ typing false []
  simp [Code.worlds, servicePrimitive, ledgerPrimitive, readAnswer, key_pair, key_var, image,
    subst, ids, ne_fst_pair] at run

end Necessity

/-! ## The exact condition -/

section Exact

variable {R : Rules Tower.Head} {n k : ℕ} {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k}

theorem reindexState_empty (bit : Bool) : reindexState τ (bit, 0) = (bit, 0) := by
  simp [reindexState]

/-- From the sufficient conditions, typed programs commute from the empty ledger. -/
theorem worldsCommute_of_conditions
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) (injective : GroundInjective R Γ τ) (kept : PairVariablesKept R Γ τ) :
    WorldsCommute R Γ τ := by
  intro code A typing bit branch
  have run := typed_runs_commute native pairKeys injective kept typing (identity_typed R Γ)
    (state := (bit, 0)) (fun _ absent => absurd absent (Multiset.notMem_zero _)) branch
  rwa [reindexState_empty] at run

/-- **The exact condition**, for any rules that type pair keys, form the ledger and type the native
answers: typed programs commute from the empty ledger, observing complete worlds, exactly when the map
is injective on ground terms and keeps the pair variables. -/
theorem worlds_commute_iff (formedRules : LedgerFormed R)
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) :
    WorldsCommute R Γ τ ↔ GroundInjective R Γ τ ∧ PairVariablesKept R Γ τ :=
  ⟨fun commute => ⟨groundInjective_of_answers formedRules (answersCommute_of_worlds commute),
      pairVariablesKept_of_answers formedRules (answersCommute_of_worlds commute)⟩,
    fun conditions => worldsCommute_of_conditions native pairKeys conditions.1 conditions.2⟩

/-- **Answers alone give the same condition.** -/
theorem answers_commute_iff (formedRules : LedgerFormed R)
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) :
    AnswersCommute R Γ τ ↔ GroundInjective R Γ τ ∧ PairVariablesKept R Γ τ :=
  ⟨fun commute => ⟨groundInjective_of_answers formedRules commute,
      pairVariablesKept_of_answers formedRules commute⟩,
    fun conditions => answersCommute_of_worlds
      (worldsCommute_of_conditions native pairKeys conditions.1 conditions.2)⟩

/-- **Commuting from the empty ledger already gives commuting from every ledger of ground terms**,
under every typed environment. -/
theorem commute_from_ground_ledgers (formedRules : LedgerFormed R)
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) (commute : AnswersCommute R Γ τ)
    {l : ℕ} {Θ : Tower.Ctx l} {code : Code Tower.Head ServiceOp l} {A : Tower.Tm l}
    (typing : Typing R serviceSignature Θ code A) {environment : Sub Tower.Head l n}
    (typed : FormationSensitive.CtxMor R Θ Γ environment) {state : ServiceState n}
    (good : GroundLedger R Γ state) (branch : BranchTrace) :
    code.worlds servicePrimitive (subComp τ environment) (reindexState τ state) branch =
      (code.worlds servicePrimitive environment state branch).map
        (reindexWorld τ (reindexState τ)) :=
  typed_runs_commute native pairKeys (groundInjective_of_answers formedRules commute)
    (pairVariablesKept_of_answers formedRules commute) typing typed good branch

/-- The native answers are typed under the native rules. -/
theorem tower_native (Δ : Tower.Ctx n) :
    PrimitivePreserves Tower.rules signature Δ (primitiveWorlds (n := n)) :=
  (ImplementationStudy.Native.qualified n) .nativeResults
    (by simp [ImplementationStudy.specification]) Δ

/-- **The exact condition under the native rules**, for complete worlds. -/
theorem typed_runs_commute_iff (formed : FormationSensitive.ContextFormation Tower.rules Γ) :
    WorldsCommute Tower.rules Γ τ ↔
      GroundInjective Tower.rules Γ τ ∧ PairVariablesKept Tower.rules Γ τ :=
  worlds_commute_iff tower_ledgerFormed tower_native (tower_pairKeys formed)

/-- **And for answers alone.** -/
theorem typed_answers_commute_iff (formed : FormationSensitive.ContextFormation Tower.rules Γ) :
    AnswersCommute Tower.rules Γ τ ↔
      GroundInjective Tower.rules Γ τ ∧ PairVariablesKept Tower.rules Γ τ :=
  answers_commute_iff tower_ledgerFormed tower_native (tower_pairKeys formed)

/-- The native answers are typed under the rules of the definition `common`. -/
theorem common_native (Δ : Tower.Ctx n) :
    PrimitivePreserves SharedJudgmentFragment.common.rules signature Δ (primitiveWorlds (n := n)) :=
  (SharedJudgmentFragment.common_execution n) .nativeResults
    (by simp [ImplementationStudy.specification]) Δ

/-- **Sufficiency under the rules of `common`**, from every ledger of ground terms. -/
theorem common_typed_runs_commute
    (formed : FormationSensitive.ContextFormation SharedJudgmentFragment.common.rules Γ)
    (injective : GroundInjective SharedJudgmentFragment.common.rules Γ τ)
    (kept : PairVariablesKept SharedJudgmentFragment.common.rules Γ τ)
    {l : ℕ} {Θ : Tower.Ctx l} {code : Code Tower.Head ServiceOp l} {A : Tower.Tm l}
    (typing : Typing SharedJudgmentFragment.common.rules serviceSignature Θ code A)
    {environment : Sub Tower.Head l n}
    (typed : FormationSensitive.CtxMor SharedJudgmentFragment.common.rules Θ Γ environment)
    {state : ServiceState n} (good : GroundLedger SharedJudgmentFragment.common.rules Γ state)
    (branch : BranchTrace) :
    code.worlds servicePrimitive (subComp τ environment) (reindexState τ state) branch =
      (code.worlds servicePrimitive environment state branch).map
        (reindexWorld τ (reindexState τ)) :=
  typed_runs_commute common_native (common_pairKeys formed) injective kept typing typed good branch

theorem common_ledgerFormed : LedgerFormed SharedJudgmentFragment.common.rules where
  ground_formed := .headType .legacyGround
  ground_universe := .sort Tower.zero
  pair_formed := ⟨_, .sort _, .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
    (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)⟩
  operations operation := by
    cases operation with
    | add =>
        exact ⟨⟨_, .sort Tower.zero, .headType .legacyGround⟩,
          ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩
    | withdraw =>
        exact ⟨⟨_, .sort Tower.zero, .headType .legacyGround⟩,
          ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩
    | read =>
        exact ⟨⟨_, .sort _, .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
          (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)⟩,
          ⟨_, .sort Tower.zero, .headType .legacyGround⟩⟩

/-- **The exact condition under the rules of `common`**, for complete worlds. -/
theorem common_runs_commute_iff
    (formed : FormationSensitive.ContextFormation SharedJudgmentFragment.common.rules Γ) :
    WorldsCommute SharedJudgmentFragment.common.rules Γ τ ↔
      GroundInjective SharedJudgmentFragment.common.rules Γ τ ∧
        PairVariablesKept SharedJudgmentFragment.common.rules Γ τ :=
  worlds_commute_iff common_ledgerFormed common_native (common_pairKeys formed)

/-- **And for answers alone.** -/
theorem common_answers_commute_iff
    (formed : FormationSensitive.ContextFormation SharedJudgmentFragment.common.rules Γ) :
    AnswersCommute SharedJudgmentFragment.common.rules Γ τ ↔
      GroundInjective SharedJudgmentFragment.common.rules Γ τ ∧
        PairVariablesKept SharedJudgmentFragment.common.rules Γ τ :=
  answers_commute_iff common_ledgerFormed common_native (common_pairKeys formed)

end Exact

/-! ## The typed controls, against the conditions -/

/-- The identification of the two ground variables violates the ground condition. -/
theorem identify_not_groundInjective : ¬ GroundInjective Tower.rules context identify := by
  intro injective
  exact absurd (injective (.var 1) (.var 0) (.var 1) (.var 0) rfl) (by decide)

/-- The pairing violates the pair condition. -/
theorem pairing_not_kept : ¬ PairVariablesKept Tower.rules onePair pairing :=
  fun kept => kept 0 (.var 0) ⟨_, _, rfl⟩

/-- **So neither commutes with the typed runs**, already observing answers only. -/
theorem typed_controls_fail :
    ¬ AnswersCommute Tower.rules context identify ∧ ¬ AnswersCommute Tower.rules onePair pairing :=
  ⟨fun commute => identify_not_groundInjective ((typed_answers_commute_iff context_formed).mp commute).1,
    fun commute => pairing_not_kept ((typed_answers_commute_iff onePair_formed).mp commute).2⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTypedReindexing
