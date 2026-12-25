module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionTests
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InductionInNumbers

/-!
# Judgments with one answer

Many judgments of a logic are functions: some of their terms are asked, and the others are told. This file shows by
induction over derivations that what is told is the same, however it is derived. A part of the work is a test. An
inference is well moded if its premises can be asked one after the other: what a premise asks is known from what the
conclusion asks and from what the premises before it told. What cannot be tested is left as conditions: which lists of
hypotheses occur, that a hypothesis or a line is the only one with what it asks, and that two inferences never answer
the same question.

* `questionOf`: what a judgment asks, where some of its fields are marked. A judgment may have several modes.
* `InferenceCode.moded`: the test. `same_of_moded`: two instances of one inference with the same question are the same.
* `Stated`: derivations in numbers, as far as they are about some judgments. `stated_of_derived`: what a page derives
  from lines is stated.
* `OneAnswer` and `OneAnswer.unique`: **what is stated is the only answer to what it asks.**
* `two_answers`: without the condition on two inferences this is not so.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs hiding supplied

/-! ## What is asked -/

section Asked
variable {Q : Type}

/-- The marked fields. -/
def marked : List Bool → SignatureIndexedABT.Fields Q → SignatureIndexedABT.Fields Q
  | true :: m, .cons b t rest => .cons b t (marked m rest)
  | false :: m, .cons _ _ rest => marked m rest
  | _, _ => .nil

/-- **What a judgment asks**, where the marked fields are those that are known. -/
def questionOf (m : List Bool) : SignatureIndexedABT.Term Q → SignatureIndexedABT.Term Q
  | .node h fields => .node h (marked m fields)
  | .idx i => .idx i
end Asked

theorem fillFields_marked (ρ : Nat → Tree) (depth : Nat) : ∀ (m : List Bool)
    (fields : SignatureIndexedABT.Fields (HeadCode ⊕ Nat)),
    fillFields id ρ depth (marked m fields) = marked m (fillFields id ρ depth fields)
  | [], .nil | [], .cons .. | true :: _, .nil | false :: _, .nil => rfl
  | true :: m, .cons b _ rest => congrArg (SignatureIndexedABT.Fields.cons b _) (fillFields_marked ρ depth m rest)
  | false :: m, .cons _ _ rest => fillFields_marked ρ depth m rest

/-- What an instance of a judgment asks is an instance of what the judgment asks. -/
theorem fill_questionOf (ρ : Nat → Tree) (depth : Nat) (m : List Bool) : ∀ {t : SchemeTree} {i : Nat},
    judgmentOf t = some i → fill id ρ depth (questionOf m t) = questionOf m (fill id ρ depth t)
  | .node (.inl (.judgment _ _)) fields, _, _ => congrArg _ (fillFields_marked ρ depth m fields)

theorem statedBy_questionOf (m : List Bool) : ∀ t : Tree, statedBy (questionOf m t) = statedBy t
  | .idx _ => rfl
  | .node h _ => by cases h <;> rfl

/-! ## What is known -/

/-- The unknowns of a scheme. -/
def unknownsOf (t : SchemeTree) : List Nat := (heads t).filterMap Sum.getRight?

/-- The unknowns that an instance of a scheme below `depth` variables determines. -/
def determinedBy (depth : Nat) (t : SchemeTree) : List Nat := (rigid depth t).filterMap Sum.getRight?

theorem fill_same {ρ ρ' : Nat → Tree} (depth : Nat) {t : SchemeTree} (same : ∀ n ∈ unknownsOf t, ρ n = ρ' n) :
    fill id ρ depth t = (fill id ρ' depth t : Tree) :=
  fill_congr depth t ⟨fun _ _ => rfl, fun n mem => same n (List.mem_filterMap.mpr ⟨.inr n, mem, rfl⟩)⟩

theorem same_of_fill {ρ ρ' : Nat → Tree} (depth : Nat) {t : SchemeTree}
    (same : fill id ρ depth t = (fill id ρ' depth t : Tree)) : ∀ n ∈ determinedBy depth t, ρ n = ρ' n := by
  intro n mem
  obtain ⟨h, mem, is⟩ := List.mem_filterMap.mp mem
  match h, is with
  | .inr _, rfl => exact (fill_determines depth t same).values _ mem

/-- Schemes that clash have no common instance. -/
theorem differ_of_clash (ρ ρ' : Nat → Tree) (depth : Nat) {s t : SchemeTree} (clashes : clash s t = true) :
    fill id ρ depth s ≠ (fill id ρ' depth t : Tree) := by
  intro same
  have both := congrArg (SignatureIndexedABT.mapHeads (HeadCode.subst [])) same
  rw [mapHeads_fill, mapHeads_fill] at both
  exact fill_ne [] [] _ _ depth s t clashes both

/-- **The modes of the judgments**: for each number the markings of the fields that can be asked. -/
abbrev Modes := Nat → List (List Bool)

/-- Whether all unknowns of a scheme are known. -/
def allKnown (known : List Nat) (t : SchemeTree) : Bool := (unknownsOf t).all known.contains

/-- **What is known after a premise.** If its hypotheses and what it asks are known, then it tells the rest. -/
def learned (modes : Modes) (known : List Nat) (p : PremiseCode) : List Nat :=
  bif (judgmentOf p.judgment).any (fun i => (modes i).any fun m => allKnown known (questionOf m p.judgment)) &&
      p.hypotheses.all (allKnown known) then
    determinedBy p.binders.length p.judgment ++ known else known

/-- **Whether an inference is well moded** for a mode of its conclusion: the premises are asked one after the other, and
in the end the whole conclusion is known. -/
def InferenceCode.moded (modes : Modes) (m : List Bool) (c : InferenceCode) : Bool :=
  allKnown (c.premises.foldl (learned modes) (determinedBy 0 (questionOf m c.conclusion))) c.conclusion

/-- What a premise states, for values of the unknowns. -/
def PremiseCode.stated (p : PremiseCode) (ρ : Nat → Tree) : Tree := fill id ρ p.binders.length p.judgment

/-- The list of hypotheses under which a premise is asked, where the conclusion is asked under `hyps`. -/
def PremiseCode.under (p : PremiseCode) (ρ : Nat → Tree) (hyps : List Tree) : List Tree :=
  p.hypotheses.map (fill id ρ p.binders.length) ++ hyps.map (·.lift 0 p.binders.length)

section Moded
variable {modes : Modes} {m : List Bool} {c : InferenceCode} {ρ ρ' : Nat → Tree}

theorem allKnown_same {known : List Nat} (same : ∀ n ∈ known, ρ n = ρ' n) (depth : Nat) {t : SchemeTree}
    (all : allKnown known t = true) : fill id ρ depth t = (fill id ρ' depth t : Tree) :=
  fill_same depth fun n mem => same n (List.contains_iff_mem.mp (List.all_eq_true.mp all n mem))

/-- **Two instances of a well moded inference that ask the same are the same**, if this holds for its premises. -/
theorem same_of_moded (moded : c.moded modes m = true) (concludes : (judgmentOf c.conclusion).isSome = true)
    (start : questionOf m (fill id ρ 0 c.conclusion) = questionOf m (fill id ρ' 0 c.conclusion))
    (step : ∀ p ∈ c.premises, ∀ i m', judgmentOf p.judgment = some i → m' ∈ modes i →
      (∀ hyps, p.under ρ hyps = p.under ρ' hyps) → questionOf m' (p.stated ρ) = questionOf m' (p.stated ρ') →
        p.stated ρ = p.stated ρ') : fill id ρ 0 c.conclusion = (fill id ρ' 0 c.conclusion : Tree) := by
  have learn : ∀ (ps : List PremiseCode) (known : List Nat), (∀ p ∈ ps, p ∈ c.premises) →
      (∀ n ∈ known, ρ n = ρ' n) → ∀ n ∈ ps.foldl (learned modes) known, ρ n = ρ' n := by
    intro ps
    induction ps with
    | nil => exact fun _ _ same => same
    | cons p ps ih =>
        intro known inside same
        refine ih (learned modes known p) (fun q mem => inside q (List.mem_cons_of_mem _ mem)) fun n mem => ?_
        rw [learned, Bool.cond_eq_ite] at mem
        split at mem
        · rename_i passes
          obtain ⟨asks, hyps⟩ := Bool.and_eq_true_iff.mp passes
          obtain ⟨i, states, asks⟩ := exists_judgment asks
          obtain ⟨m', mode, asks⟩ := List.any_eq_true.mp asks
          refine (List.mem_append.mp mem).elim (fun mem => ?_) (same n)
          refine same_of_fill p.binders.length (step p (inside p List.mem_cons_self) i m' states mode (fun hyps' => ?_)
            ?_) n mem
          · refine congrArg (· ++ _) (List.map_congr_left fun h mem => ?_)
            exact allKnown_same same _ (List.all_eq_true.mp hyps h mem)
          · rw [PremiseCode.stated, PremiseCode.stated, ← fill_questionOf ρ _ m' states,
              ← fill_questionOf ρ' _ m' states]
            exact allKnown_same same _ asks
        · exact same n mem
  obtain ⟨i, states⟩ := Option.isSome_iff_exists.mp concludes
  rw [← fill_questionOf ρ 0 m states, ← fill_questionOf ρ' 0 m states] at start
  exact allKnown_same (learn c.premises _ (fun _ => id) (same_of_fill 0 start)) 0 moded
end Moded

/-! ## Derivations in numbers -/

/-- **What is stated under a list of hypotheses**: a hypothesis, a line, or the conclusion of a rule whose premises are
stated. Only the premises about the judgments `about` are looked at. -/
inductive Stated (about : Nat → Bool) (rules : List InferenceCode) (lines : Tree → Prop) : List Tree → Tree → Prop
  | hypothesis {hyps t} (mem : t ∈ hyps) : Stated about rules lines hyps t
  | line {hyps t} (line : lines t) : Stated about rules lines hyps t
  | inference {hyps} (c : InferenceCode) (mem : c ∈ rules) (ρ : Nat → Tree)
      (premises : ∀ p ∈ c.premises, (judgmentOf p.judgment).any about = true →
        Stated about rules lines (p.under ρ hyps) (p.stated ρ)) :
      Stated about rules lines hyps (fill id ρ 0 c.conclusion)

/-- What is stated and neither given nor a line is the conclusion of a rule. -/
theorem Stated.concluded {about : Nat → Bool} {rules : List InferenceCode} {lines : Tree → Prop} {hyps : List Tree}
    {t : Tree} (stated : Stated about rules lines hyps t) (given : t ∉ hyps) (line : ¬ lines t) :
    ∃ c ∈ rules, ∃ ρ, t = fill id ρ 0 c.conclusion ∧ ∀ p ∈ c.premises, (judgmentOf p.judgment).any about = true →
      Stated about rules lines (p.under ρ hyps) (p.stated ρ) := by
  cases stated with
  | hypothesis mem => exact (given mem).elim
  | line is => exact (line is).elim
  | inference c mem ρ premises => exact ⟨c, mem, ρ, rfl, premises⟩

section Derived
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation} {N : Numbers H cs own (nothing H)}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
  {K : Page cs own (nothing H)} {A' : ClosedJudgment (table own (nothing H)) B → Prop}

/-- **What a page derives from lines is stated**, by its inferences in numbers. -/
theorem stated_of_derived {about : Nat → Bool} {rules : List InferenceCode}
    (coded : ∀ s : K.Site, about (N.place (K.conclusion s).head.index) = true →
      ∃ c ∈ rules, Nonempty (CodeOf N K s c) ∧ c.parameters = 0)
    {Γ : List (Ty H V)} {hs : Facts (table own (nothing H)) B Γ} {t : Tree}
    (derived : derivedFrom N X M (K.DerivesBy (Lines A')) hs t) (states : (statedBy t).any about = true) :
    Stated about rules (fun t => ∃ j, A' j ∧ codeJudgment N X M j = t) (hs.map (codeJudgment N X M)) t := by
  refine derivesBy_numbers (P := fun hs t => Stated about rules (fun t => ∃ j, A' j ∧ codeJudgment N X M j = t)
    (hs.map (codeJudgment N X M)) t) coded (fun mem _ => .hypothesis (List.mem_map_of_mem mem))
      (fun {Γ} _ j line _ => .line ⟨j, line, (code_everywhere Γ j).symm⟩)
      (fun c mem _ hs ρ _ _ premises => .inference c mem ρ fun p inside is => ?_) derived states
  obtain ⟨bs, js, count, hyps, _, claim⟩ := premises p inside
  have same : (js ++ hs.map (·.weaken bs)).map (codeJudgment N X M) = p.under ρ (hs.map (codeJudgment N X M)) := by
    rw [List.map_append, hyps, List.map_map, PremiseCode.under, List.map_map]
    refine congrArg _ (List.map_congr_left fun h _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, code_weaken, count]
  exact same ▸ claim is
end Derived

/-! ## One answer -/

section Unique
variable (about : Nat → Bool) (modes : Modes) (rules : List InferenceCode) (lines : Tree → Prop)
  (Region : List Tree → Tree → Prop)

/-- **A judgment is the only answer to what it asks** under a list of hypotheses. -/
def Only (hyps : List Tree) (t : Tree) : Prop :=
  ∀ i m t', statedBy t = some i → m ∈ modes i → Stated about rules lines hyps t' → Region hyps t' →
    questionOf m t = questionOf m t' → t = t'

/-- **What has to hold of some rules so that each judgment has one answer.** `Region` says which judgments are asked
under which hypotheses. -/
structure OneAnswer : Prop where
  known : ∀ i m, m ∈ modes i → about i = true
  concludes : ∀ c ∈ rules, (judgmentOf c.conclusion).isSome = true
  moded : ∀ c ∈ rules, ∀ i m, judgmentOf c.conclusion = some i → m ∈ modes i →
    ∀ hyps ρ, Region hyps (fill id ρ 0 c.conclusion) → c.moded modes m = true
  closed : ∀ c ∈ rules, ∀ hyps ρ, Region hyps (fill id ρ 0 c.conclusion) →
    ∀ p ∈ c.premises, (judgmentOf p.judgment).any about = true → Region (p.under ρ hyps) (p.stated ρ)
  /-- No rule concludes what a hypothesis or a line may state. -/
  apart : ∀ hyps t, Region hyps t → t ∈ hyps ∨ lines t → ∀ c ∈ rules, judgmentOf c.conclusion ≠ statedBy t
  given : ∀ hyps t t', Region hyps t → t ∈ hyps ∨ lines t → t' ∈ hyps ∨ lines t' →
    ∀ i m, statedBy t = some i → m ∈ modes i → questionOf m t = questionOf m t' → t = t'
  /-- Two rules never answer the same question. -/
  different : ∀ c ∈ rules, ∀ c' ∈ rules, c ≠ c' → ∀ i m, judgmentOf c.conclusion = some i → m ∈ modes i →
    ∀ hyps ρ ρ', Region hyps (fill id ρ 0 c.conclusion) → Region hyps (fill id ρ' 0 c'.conclusion) →
      questionOf m (fill id ρ 0 c.conclusion) = questionOf m (fill id ρ' 0 c'.conclusion) →
      (∀ p ∈ c.premises, (judgmentOf p.judgment).any about = true →
        Stated about rules lines (p.under ρ hyps) (p.stated ρ) ∧
          Only about modes rules lines Region (p.under ρ hyps) (p.stated ρ)) →
      ¬ ∀ p ∈ c'.premises, (judgmentOf p.judgment).any about = true →
        Stated about rules lines (p.under ρ' hyps) (p.stated ρ')

variable {about modes rules lines Region}

/-- **What is stated is the only answer to what it asks.** -/
theorem OneAnswer.unique (one : OneAnswer about modes rules lines Region) {hyps : List Tree} {t : Tree}
    (stated : Stated about rules lines hyps t) :
    Region hyps t → Only about modes rules lines Region hyps t := by
  have mixed {hyps : List Tree} {t t' : Tree} {m : List Bool} (region : Region hyps t) (given : t ∈ hyps ∨ lines t)
      (same : questionOf m t = questionOf m t') (stated' : Stated about rules lines hyps t') :
      t' ∈ hyps ∨ lines t' := by
    cases stated' with
    | hypothesis mem => exact .inl mem
    | line line => exact .inr line
    | inference c mem ρ _ =>
        obtain ⟨i, states⟩ := Option.isSome_iff_exists.mp (one.concludes c mem)
        refine (one.apart _ _ region given c mem ?_).elim
        have both := congrArg statedBy same
        rw [statedBy_questionOf, statedBy_questionOf, statedBy_fill ρ 0 states] at both
        exact states.trans both.symm
  induction stated with
  | hypothesis mem =>
      intro region i m t' states mode stated' _ same
      exact one.given _ _ _ region (.inl mem) (mixed region (.inl mem) same stated') i m states mode same
  | line line =>
      intro region i m t' states mode stated' _ same
      exact one.given _ _ _ region (.inr line) (mixed region (.inr line) same stated') i m states mode same
  | @inference hyps c mem ρ premises ih =>
      intro region i m t' states mode stated' region' same
      have concludes : judgmentOf c.conclusion = some i := by
        obtain ⟨k, concludes⟩ := Option.isSome_iff_exists.mp (one.concludes c mem)
        rw [concludes, ← states, statedBy_fill ρ 0 concludes]
      have back (given : t' ∈ hyps ∨ lines t') : fill id ρ 0 c.conclusion = t' := by
        refine (one.apart _ _ region' given c mem ?_).elim
        have both := congrArg statedBy same
        rw [statedBy_questionOf, statedBy_questionOf, states] at both
        exact concludes.trans both
      cases stated' with
      | hypothesis mem => exact back (.inl mem)
      | line line => exact back (.inr line)
      | inference c' mem' ρ' premises' =>
          by_cases is : c = c'
          · subst is
            refine same_of_moded (one.moded c mem i m concludes mode hyps ρ region) (one.concludes c mem) same
              fun p inside k m' asks mode' under same => ?_
            have asked : (judgmentOf p.judgment).any about = true := by
              rw [asks]
              exact one.known k m' mode'
            refine ih p inside asked (one.closed c mem hyps ρ region p inside asked) k m' _
              (statedBy_fill ρ _ asks) mode' ?_ ?_ same
            · rw [under]
              exact premises' p inside asked
            · rw [under]
              exact one.closed c mem hyps ρ' region' p inside asked
          · exact (one.different c mem c' mem' is i m concludes mode hyps ρ ρ' region region' same
              (fun p inside asked => ⟨premises p inside asked, ih p inside asked
                (one.closed c mem hyps ρ region p inside asked)⟩) premises').elim
end Unique

/-! ## Examples -/

section Examples

/-- An unknown without arguments. -/
def plainUnknown (n : Nat) : SchemeTree := .node (.inr n) .nil

/-- The judgment `n` about two terms. -/
def aboutTwo (n : Nat) (t s : SchemeTree) : SchemeTree := .node (.inl (.judgment n [])) (.cons 0 t (.cons 0 s .nil))

/-- The first of two terms is asked. -/
def firstAsked : Modes := fun _ => [[true, false]]

/-- Two steps: the second premise asks what the first tells. -/
def twoSteps : InferenceCode :=
  ⟨0, [],
    [⟨[], [], aboutTwo 0 (plainUnknown 0) (plainUnknown 1)⟩, ⟨[], [], aboutTwo 0 (plainUnknown 1) (plainUnknown 2)⟩],
    aboutTwo 1 (plainUnknown 0) (plainUnknown 2)⟩

/-- Two steps are well moded. -/
example : twoSteps.moded firstAsked [true, false] = true := by decide

/-- In the other order the first premise asks something that is not known. -/
example : { twoSteps with premises := twoSteps.premises.reverse }.moded firstAsked [true, false] = false := by decide

/-- Each term is its own answer. -/
def ownAnswer : InferenceCode := ⟨0, [], [], aboutTwo 0 (plainUnknown 0) (plainUnknown 0)⟩

/-- One term is the answer to all questions. -/
def sameAnswer : InferenceCode := ⟨0, [], [], aboutTwo 0 (plainUnknown 0) (.node (.inl (.operation 0 [])) .nil)⟩

/-- **Each of these rules is well moded, and together they give two answers.** -/
theorem two_answers : (∀ c ∈ [ownAnswer, sameAnswer], c.moded firstAsked [true, false] = true) ∧
    ¬ OneAnswer (fun _ => true) firstAsked [ownAnswer, sameAnswer] (fun _ => False) (fun _ _ => True) := by
  refine ⟨by decide, fun one => ?_⟩
  have first : Stated (fun _ => true) [ownAnswer, sameAnswer] (fun _ => False) []
      (fill id (fun _ => .idx 0) 0 ownAnswer.conclusion) :=
    .inference ownAnswer List.mem_cons_self _ (fun _ mem => (List.not_mem_nil mem).elim)
  have second : Stated (fun _ => true) [ownAnswer, sameAnswer] (fun _ => False) []
      (fill id (fun _ => .idx 0) 0 sameAnswer.conclusion) :=
    .inference sameAnswer (List.mem_cons_of_mem _ List.mem_cons_self) _ (fun _ mem => (List.not_mem_nil mem).elim)
  exact absurd (one.unique first trivial 0 [true, false] _ rfl List.mem_cons_self second trivial rfl) (by decide)
end Examples

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
