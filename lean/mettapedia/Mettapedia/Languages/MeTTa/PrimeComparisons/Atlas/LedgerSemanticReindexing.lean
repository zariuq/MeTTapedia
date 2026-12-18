module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTypedReindexing

/-!
# Typed runs of the ledger service, observed up to conversion

`Atlas.LedgerTypedReindexing` gives the exact condition for typed runs from an empty ledger to commute
with a context map `τ` when answers are compared as syntax: `τ` identifies no two distinct ground terms
and sends no variable of the pair type to a pair.  Here the service still keys its ledger by syntax, but
an observer compares each answer of the reindexed run with the substituted answer of the original run up
to the conversion of the rules (`SemanticallyCommutes`).

* **Runs correspond through every typed program** (`worlds_correspond_typed`): if each typed call relates
  convertible arguments to worlds with the same branch, related states and convertible answers, then so
  does every typed program, under environments that agree up to conversion.
* **A poor image commutes** (`semantic_of_poor`): when the images of all source ground terms are
  convertible (`PoorImage`), the two answers a read can give are convertible, and every typed run commutes
  up to conversion, whatever the ledgers hold.
* **Otherwise the syntactic conditions are needed** (`conditions_of_semantic`): with two source ground
  terms whose images are not convertible, an identification of two ground terms is separated by
  `add t; read (s, k)` (`not_semantic_of_alias`), and a pair variable sent to a pair by the nested read
  `add (fst x); r ← read x; read (r, k)`, even when the two projections are convertible
  (`not_semantic_of_pairing`).
* **The exact condition** (`semantic_commute_iff`, `tower_semantic_commute_iff`,
  `common_semantic_commute_iff`): typed runs from an empty ledger commute up to conversion exactly when
  the syntactic conditions hold or the image is poor.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerSemanticReindexing

open Presentation Presentation.ScopedComputation Presentation.ScopedComputation.NativeExamples
open Mettapedia.Languages.MeTTa.PrimeCandidates
open LedgerService LedgerReindexing LedgerTypedReindexing

/-! ## Runs that correspond up to conversion -/

theorem forall₂_flatMap {α β γ δ : Type*} {related : α → β → Prop} {inner : γ → δ → Prop}
    {left : List α} {right : List β} {f : α → List γ} {g : β → List δ}
    (outer : List.Forall₂ related left right)
    (each : ∀ a b, b ∈ right → related a b → List.Forall₂ inner (f a) (g b)) :
    List.Forall₂ inner (left.flatMap f) (right.flatMap g) := by
  induction outer with
  | nil => exact .nil
  | cons headRelated _ ih =>
      simp only [List.flatMap_cons]
      exact List.rel_append (each _ _ List.mem_cons_self headRelated)
        (ih fun a b member r => each a b (List.mem_cons_of_mem _ member) r)

section Generic

variable {H O : Type} {S T I : Type*} {R : Rules H} {sig : OperationSignature H O}

/-- Two worlds correspond: the same branch, related states, and the target answer convertible to the
substituted source answer. -/
def Corresponds {n k : ℕ} (R : Rules H) (τ : Sub H n k) (stateRel : T → S → Prop)
    (target : WorldResult T (Tm H k) I) (source : WorldResult S (Tm H n) I) : Prop :=
  target.branch = source.branch ∧ stateRel target.state source.state ∧
    Conv R.headEq target.answer (subst τ source.answer) R.computation

/-- **Runs correspond through every typed program**: calls that relate convertible typed arguments to
corresponding worlds make every typed program run to corresponding worlds, under environments that agree
up to conversion. -/
theorem worlds_correspond_typed {l n k : ℕ} {Θ : Ctx H l} {Γ : Ctx H n} {code : Code H O l}
    {A : Tm H l} (typing : Typing R sig Θ code A) {τ : Sub H n k}
    {source : Worlds H O S I n} {target : Worlds H O T I k} (stateRel : T → S → Prop)
    (preserves : PrimitivePreserves R sig Γ source)
    (calls : ∀ operation argument' argument state' state branch, OperationFormation R sig operation →
      FormationSensitive.Typing R Γ argument (liftClosed (sig.input operation)) →
      Conv R.headEq argument' (subst τ argument) R.computation → stateRel state' state →
      List.Forall₂ (Corresponds R τ stateRel) (target operation argument' state' branch)
        (source operation argument state branch)) :
    ∀ {environment : Sub H l n} {environment' : Sub H l k} {state : S} {state' : T}
      {branch : BranchTrace},
      FormationSensitive.CtxMor R Θ Γ environment →
      (∀ index, Conv R.headEq (environment' index) (subst τ (environment index)) R.computation) →
      stateRel state' state →
      List.Forall₂ (Corresponds R τ stateRel) (code.worlds target environment' state' branch)
        (code.worlds source environment state branch) := by
  induction typing with
  | returnValue _ =>
      intro environment environment' state state' branch _ related states
      refine .cons ⟨rfl, states, ?_⟩ .nil
      show Conv R.headEq (subst environment' _) (subst τ (subst environment _)) R.computation
      rw [subst_subComp]
      exact Conv.substitutePointwise (target := subComp τ environment) related _
  | call declared admitted =>
      intro environment environment' state state' branch typed related states
      have argument := admitted.substitute typed
      rw [subst_liftClosed] at argument
      refine calls _ _ _ state' state branch declared argument ?_ states
      rw [subst_subComp]
      exact Conv.substitutePointwise (target := subComp τ environment) related _
  | choose _ _ ihLeft ihRight =>
      intro environment environment' state state' branch typed related states
      exact List.rel_append (ihLeft typed related states) (ihRight typed related states)
  | sequence _ _ _ _ firstTyping _ ihFirst ihBody =>
      intro environment environment' state state' branch typed related states
      apply forall₂_flatMap (ihFirst typed related states)
      intro prior' prior member corresponds
      obtain ⟨sameBranch, priorStates, answerConv⟩ := corresponds
      have answerTyped := firstTyping.worlds_preserve typed preserves member
      have pointwise : ∀ index, Conv R.headEq (consSub prior'.answer environment' index)
          (subst τ (consSub prior.answer environment index)) R.computation := by
        intro index
        refine Fin.cases ?_ (fun earlier => ?_) index
        · exact answerConv
        · exact related earlier
      have body := ihBody (extendEnvironment typed answerTyped) pointwise priorStates
        (branch := prior.branch)
      rw [sameBranch, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact body.imp fun _ _ later => later
  | sequenceSigma _ _ firstTyping _ ihFirst ihBody =>
      intro environment environment' state state' branch typed related states
      apply forall₂_flatMap (ihFirst typed related states)
      intro prior' prior member corresponds
      obtain ⟨sameBranch, priorStates, answerConv⟩ := corresponds
      have answerTyped := firstTyping.worlds_preserve typed preserves member
      have pointwise : ∀ index, Conv R.headEq (consSub prior'.answer environment' index)
          (subst τ (consSub prior.answer environment index)) R.computation := by
        intro index
        refine Fin.cases ?_ (fun earlier => ?_) index
        · exact answerConv
        · exact related earlier
      have body := ihBody (extendEnvironment typed answerTyped) pointwise priorStates
        (branch := prior.branch)
      rw [sameBranch, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact body.imp fun _ _ later => ⟨later.1, later.2.1, Conv.congPair answerConv later.2.2⟩
  | conv _ _ _ _ ih =>
      intro environment environment' state state' branch typed related states
      exact ih typed related states

end Generic

/-! ## The ledger service -/

section Service

variable {R : Rules Tower.Head} {n k : ℕ} {Γ : Tower.Ctx n} {τ : Sub Tower.Head n k}

/-- Typed runs from an empty ledger commute with `τ` up to conversion: each answer of the reindexed run
is convertible to the substituted answer of the original run. -/
def SemanticallyCommutes (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ (code : Code Tower.Head ServiceOp n) (A : Tower.Tm n),
    Typing R serviceSignature Γ code A → ∀ (bit : Bool) (branch : BranchTrace),
      List.Forall₂ (fun target source => Conv R.headEq target (subst τ source) R.computation)
        ((code.worlds servicePrimitive τ (bit, 0) branch).map (·.answer))
        ((code.worlds servicePrimitive ids (bit, 0) branch).map (·.answer))

/-- The images of all source ground terms are convertible. -/
def PoorImage (R : Rules Tower.Head) (Γ : Tower.Ctx n) (τ : Sub Tower.Head n k) : Prop :=
  ∀ first second, FormationSensitive.Typing R Γ first ground →
    FormationSensitive.Typing R Γ second ground →
      Conv R.headEq (subst τ first) (subst τ second) R.computation

/-- Service states correspond when their bits agree. -/
def sameBit (target : ServiceState k) (source : ServiceState n) : Prop := target.1 = source.1

theorem conv_fst {m : ℕ} {left right : Tower.Tm m}
    (conversion : Conv R.headEq left right R.computation) :
    Conv R.headEq (.fst left) (.fst right) R.computation :=
  Conv.mapCompatible (fun term => .fst term) (fun step => .congFst step) conversion

theorem conv_snd {m : ℕ} {left right : Tower.Tm m}
    (conversion : Conv R.headEq left right R.computation) :
    Conv R.headEq (.snd left) (.snd right) R.computation :=
  Conv.mapCompatible (fun term => .snd term) (fun step => .congSnd step) conversion

theorem conv_refl {m : ℕ} {left right : Tower.Tm m}
    (conversion : Conv R.headEq left right R.computation) :
    Conv R.headEq (.refl left) (.refl right) R.computation :=
  Conv.mapCompatible (fun term => .refl term) (fun step => .congRefl step) conversion

/-- **In a poor image every typed call corresponds**, whatever the two ledgers hold: a read's two possible
answers are convertible after `τ`. -/
theorem service_calls_correspond (poor : PoorImage R Γ τ) (operation : ServiceOp)
    (argument' : Tower.Tm k) (argument : Tower.Tm n) (state' : ServiceState k)
    (state : ServiceState n) (branch : BranchTrace)
    (typed : FormationSensitive.Typing R Γ argument (liftClosed (serviceSignature.input operation)))
    (conversion : Conv R.headEq argument' (subst τ argument) R.computation)
    (bits : sameBit state' state) :
    List.Forall₂ (Corresponds R τ sameBit) (servicePrimitive operation argument' state' branch)
      (servicePrimitive operation argument state branch) := by
  rcases operation with operation | operation
  · cases operation with
    | markTrue => exact .cons ⟨rfl, rfl, conversion⟩ .nil
    | markFalse => exact .cons ⟨rfl, rfl, conversion⟩ .nil
    | reflexivity => exact .cons ⟨rfl, bits, conv_refl conversion⟩ .nil
  · cases operation with
    | add => exact .cons ⟨rfl, bits, conversion⟩ .nil
    | withdraw => exact .cons ⟨rfl, bits, conversion⟩ .nil
    | read =>
        have pairTyped : FormationSensitive.Typing R Γ argument (.sigma ground ground) := typed
        have fstTyped : FormationSensitive.Typing R Γ (.fst argument) ground := .fstElim pairTyped
        have sndTyped : FormationSensitive.Typing R Γ (.snd argument) ground := .sndElim pairTyped
        have projections := poor _ _ fstTyped sndTyped
        have fstConv : Conv R.headEq (.fst argument') (subst τ (.fst argument)) R.computation :=
          conv_fst conversion
        have sndConv : Conv R.headEq (.snd argument') (subst τ (.snd argument)) R.computation :=
          conv_snd conversion
        have answer : Conv R.headEq (readAnswer state'.2 argument')
            (subst τ (readAnswer state.2 argument)) R.computation := by
          unfold readAnswer
          split <;> split
          · exact fstConv
          · exact .trans _ _ _ fstConv projections
          · exact .trans _ _ _ sndConv (.symm _ _ projections)
          · exact sndConv
        exact .cons ⟨rfl, bits, answer⟩ .nil

/-- **A poor image commutes up to conversion.** -/
theorem semantic_of_poor
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (poor : PoorImage R Γ τ) : SemanticallyCommutes R Γ τ := by
  intro code A typing bit branch
  have related := worlds_correspond_typed typing sameBit (service_preserves_of native Γ)
    (fun operation argument' argument state' state branch _ typedArgument conversion bits =>
      service_calls_correspond poor operation argument' argument state' state branch typedArgument
        conversion bits)
    (environment := ids) (environment' := τ) (state := (bit, 0)) (state' := (bit, 0))
    (branch := branch) (identity_typed R Γ) (fun _ => .refl _) rfl
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact related.imp fun _ _ corresponds => corresponds.2.2

/-- **Commuting as syntax implies commuting up to conversion.** -/
theorem semantic_of_worlds (commute : WorldsCommute R Γ τ) : SemanticallyCommutes R Γ τ := by
  intro code A typing bit branch
  rw [commute code A typing bit branch, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr fun _ _ => .refl _

/-! ## Separating programs in a rich image -/

theorem weakened {Γ : Tower.Ctx n} {term : Tower.Tm n}
    (typed : FormationSensitive.Typing R Γ term ground) :
    FormationSensitive.Typing R (.snoc Γ ground) (rename wk term) ground := by
  have weak := typed.substitute (weakening_typed R Γ ground)
  simp only [subst_projection] at weak
  exact weak

theorem fst_pair_conv {m : ℕ} (first second : Tower.Tm m) :
    Conv R.headEq (.fst (.pair first second)) first R.computation :=
  .rel _ _ (.betaSigmaFst first second)

theorem snd_pair_conv {m : ℕ} (first second : Tower.Tm m) :
    Conv R.headEq (.snd (.pair first second)) second R.computation :=
  .rel _ _ (.betaSigmaSnd first second)

/-- **An identification of two ground terms is separated in a rich image**: `add t; read (s, k)` misses
`s` directly and finds it after `s` and `t` are identified, and the two answers are the convertible
forms of `τ k` and `τ s`. -/
theorem not_semantic_of_alias (formedRules : LedgerFormed R) {s t fallback : Tower.Tm n}
    (sTyped : FormationSensitive.Typing R Γ s ground) (tTyped : FormationSensitive.Typing R Γ t ground)
    (fallbackTyped : FormationSensitive.Typing R Γ fallback ground)
    (identified : subst τ s = subst τ t) (different : s ≠ t)
    (apart : ¬ Conv R.headEq (subst τ s) (subst τ fallback) R.computation) :
    ¬ SemanticallyCommutes R Γ τ := by
  intro commute
  obtain ⟨u, sorted, pairFormed⟩ := formedRules.pair_formed (Δ := .snoc Γ ground)
  have typing : Typing R serviceSignature Γ
      (.sequence (.call (.inr .add) t)
        (.call (.inr .read) (.pair (rename wk s) (rename wk fallback)))) ground :=
    .sequence formedRules.ground_formed formedRules.ground_universe formedRules.ground_formed
      formedRules.ground_universe (.call (formedRules.operations .add) tTyped)
      (.call (formedRules.operations .read)
        (.pairIntro pairFormed sorted (weakened sTyped) (weakened fallbackTyped)))
  have run := commute _ _ typing false []
  simp only [Code.worlds, servicePrimitive, ledgerPrimitive, Sum.elim_inr, readAnswer, subst,
    subst_consSub_rename_wk, subst_ids, key_pair, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, zero_add, Multiset.mem_singleton, identified,
    different, ite_true, ite_false] at run
  cases run with
  | cons head _ =>
      have answers : Conv R.headEq (Tm.fst (.pair (subst τ t) (subst τ fallback)))
          (Tm.snd (.pair (subst τ s) (subst τ fallback))) R.computation := head
      rw [identified] at answers
      apply apart
      rw [identified]
      exact .trans _ _ _ (.symm _ _ (fst_pair_conv _ _)) (.trans _ _ _ answers (snd_pair_conv _ _))

/-- **A pair variable sent to a pair is separated in a rich image**, by the nested read
`add (fst x); r ← read x; read (r, k)`: directly `r` is the added key and the last read finds it; after
`x` becomes `(a, b)`, `r` is `snd (a, b)`, which is not the added `fst (a, b)`, and the last read misses. -/
theorem not_semantic_of_pairing (formedRules : LedgerFormed R) {index : Fin n}
    {first second : Tower.Tm k} {fallback : Tower.Tm n}
    (typed : FormationSensitive.Typing R Γ (.var index) (.sigma ground ground))
    (image : τ index = .pair first second)
    (fallbackTyped : FormationSensitive.Typing R Γ fallback ground)
    (apart : ¬ Conv R.headEq (subst τ (.fst (.var index))) (subst τ fallback) R.computation) :
    ¬ SemanticallyCommutes R Γ τ := by
  intro commute
  have varWeak : FormationSensitive.Typing R (.snoc Γ ground) (.var index.succ)
      (.sigma ground ground) := typed.substitute (weakening_typed R Γ ground)
  obtain ⟨u, sorted, pairFormed⟩ := formedRules.pair_formed (Δ := .snoc (.snoc Γ ground) ground)
  have typing : Typing R serviceSignature Γ
      (.sequence (.call (.inr .add) (.fst (.var index)))
        (.sequence (.call (.inr .read) (.var index.succ))
          (.call (.inr .read) (.pair (.var 0) (rename wk (rename wk fallback)))))) ground :=
    .sequence formedRules.ground_formed formedRules.ground_universe formedRules.ground_formed
      formedRules.ground_universe (.call (formedRules.operations .add) (.fstElim typed))
      (.sequence formedRules.ground_formed formedRules.ground_universe formedRules.ground_formed
        formedRules.ground_universe (.call (formedRules.operations .read) varWeak)
        (.call (formedRules.operations .read)
          (.pairIntro pairFormed sorted (.var 0) (weakened (weakened fallbackTyped)))))
  have run := commute _ _ typing false []
  have idsVar : ∀ position : Fin n, (ids position : Tower.Tm n) = .var position := fun _ => rfl
  have missFirst : (first = Tm.fst (.pair first second)) = False :=
    eq_false (ne_fst_pair first second)
  simp only [Code.worlds, servicePrimitive, ledgerPrimitive, Sum.elim_inr, readAnswer, subst,
    subst_ids, idsVar, consSub_zero, consSub_succ, subst_consSub_rename_wk, key_pair, key_var,
    image, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    zero_add, Multiset.mem_singleton, missFirst, ite_true, ite_false, reduceCtorEq] at run
  cases run with
  | cons head _ =>
      have answers : Conv R.headEq (Tm.snd (.pair (Tm.snd (.pair first second)) (subst τ fallback)))
          (Tm.fst (.pair (Tm.fst (τ index)) (subst τ fallback))) R.computation := head
      rw [image] at answers
      apply apart
      show Conv R.headEq (.fst (τ index)) (subst τ fallback) R.computation
      rw [image]
      exact .trans _ _ _ (.symm _ _ (fst_pair_conv _ _))
        (.trans _ _ _ (.symm _ _ answers) (snd_pair_conv _ _))

/-- **In a rich image the syntactic conditions are necessary**: commuting up to conversion forces them
unless the image is poor. -/
theorem conditions_of_semantic (formedRules : LedgerFormed R) (commute : SemanticallyCommutes R Γ τ) :
    (GroundInjective R Γ τ ∧ PairVariablesKept R Γ τ) ∨ PoorImage R Γ τ := by
  by_cases poor : PoorImage R Γ τ
  · exact .inr poor
  · left
    have rich : ∃ first second, FormationSensitive.Typing R Γ first ground ∧
        FormationSensitive.Typing R Γ second ground ∧
          ¬ Conv R.headEq (subst τ first) (subst τ second) R.computation := by
      by_contra none
      exact poor fun first second firstTyped secondTyped => by
        by_contra apart
        exact none ⟨first, second, firstTyped, secondTyped, apart⟩
    obtain ⟨first, second, firstTyped, secondTyped, apart⟩ := rich
    have pick : ∀ term : Tower.Tm n, ∃ fallback, FormationSensitive.Typing R Γ fallback ground ∧
        ¬ Conv R.headEq (subst τ term) (subst τ fallback) R.computation := by
      intro term
      by_cases near : Conv R.headEq (subst τ term) (subst τ first) R.computation
      · exact ⟨second, secondTyped, fun far => apart (.trans _ _ _ (.symm _ _ near) far)⟩
      · exact ⟨first, firstTyped, near⟩
    constructor
    · intro s t sTyped tTyped identified
      by_contra different
      obtain ⟨fallback, fallbackTyped, fallbackApart⟩ := pick s
      exact not_semantic_of_alias formedRules sTyped tTyped fallbackTyped identified different
        fallbackApart commute
    · rintro index typed ⟨a, b, image⟩
      obtain ⟨fallback, fallbackTyped, fallbackApart⟩ := pick (.fst (.var index))
      exact not_semantic_of_pairing formedRules typed image fallbackTyped fallbackApart commute

/-! ## The exact condition -/

/-- **The exact condition up to conversion**: typed runs from an empty ledger commute with `τ` up to
conversion exactly when `τ` is injective on ground terms and keeps the pair variables, or the images of all
source ground terms are convertible. -/
theorem semantic_commute_iff (formedRules : LedgerFormed R)
    (native : ∀ Δ : Tower.Ctx n, PrimitivePreserves R signature Δ (primitiveWorlds (n := n)))
    (pairKeys : PairKeys R Γ) :
    SemanticallyCommutes R Γ τ ↔
      (GroundInjective R Γ τ ∧ PairVariablesKept R Γ τ) ∨ PoorImage R Γ τ :=
  ⟨conditions_of_semantic formedRules, fun conditions => conditions.elim
    (fun syntactic => semantic_of_worlds
      ((worlds_commute_iff formedRules native pairKeys).mpr syntactic))
    (semantic_of_poor native)⟩

/-- **Under the native rules.** -/
theorem tower_semantic_commute_iff (formed : FormationSensitive.ContextFormation Tower.rules Γ) :
    SemanticallyCommutes Tower.rules Γ τ ↔
      (GroundInjective Tower.rules Γ τ ∧ PairVariablesKept Tower.rules Γ τ) ∨
        PoorImage Tower.rules Γ τ :=
  semantic_commute_iff tower_ledgerFormed tower_native (tower_pairKeys formed)

/-- **Under the rules of the definition `common`.** -/
theorem common_semantic_commute_iff
    (formed : FormationSensitive.ContextFormation SharedJudgmentFragment.common.rules Γ) :
    SemanticallyCommutes SharedJudgmentFragment.common.rules Γ τ ↔
      (GroundInjective SharedJudgmentFragment.common.rules Γ τ ∧
          PairVariablesKept SharedJudgmentFragment.common.rules Γ τ) ∨
        PoorImage SharedJudgmentFragment.common.rules Γ τ :=
  semantic_commute_iff common_ledgerFormed common_native (common_pairKeys formed)

end Service

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerSemanticReindexing
