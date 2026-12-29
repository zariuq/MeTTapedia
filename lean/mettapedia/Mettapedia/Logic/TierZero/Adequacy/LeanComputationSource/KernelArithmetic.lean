module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Differences

/-!
# Arithmetic with the inferences of Lean's kernel

The kernel's page has the 54 inferences of the logic about numbers and 26 of its own, from `FollowingZero` to `Divided`.
They conclude twenty judgments: the eleven of the logic, and nine that find differences and quotients.

* `fine_of_derives`: **what is derived about numbers is true**, on the whole page or with only a part of its inferences.
  It is said for judgments `p` that ask only for each other, where nothing is assumed about `p`. The last condition is
  needed: under a wrong assumption the page derives more.
* `has_of_numbers`: **what these 80 inferences compute for numbers is derived**, on every page that has them, whatever
  is assumed.

The questions are written in numbers here, as the text is (`tree`): `said Label.sum [a, b, c]` is the judgment `sum(a, b, c)`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children lift_nothing)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open ParametricSource (objects)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-- **What no inference of a page assumes, is not assumed on the way**, if the question does not assume it. -/
theorem asked_without {places : List Nat} (inside : ∀ i ∈ places, i < text.rules.length) {p : Nat → Bool}
    (none : ∀ c ∈ part codes places, c.assumesNo p = true) {V : Type} {B : Frame (ParametricSource.objects text V)}
    {q q' : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B}
    (asks : (pageOf (partOf places)).AsksFor q q')
    (given : ∀ h ∈ q.hypotheses,
      p ((provedNumbers formers text.constructors text.judgments).judgment h.head.index) = false) :
    ∀ h ∈ q'.hypotheses,
      p ((provedNumbers formers text.constructors text.judgments).judgment h.head.index) = false :=
  hypotheses_asked (F := formers) (readings_found (accepted_part text_coded.1 inside))
    (fun c mem => none c ((congrArg (c ∈ ·) (codes_part text_coded.1 inside formers text_coded.2)).mp mem)) asks given

/-- **So nothing that the page asks for a question has a hypothesis about numbers**, if the question has none. -/
theorem asked_without_numbers {V : Type} {B : Frame (ParametricSource.objects text V)}
    {q q' : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B}
    (asks : (pageOf (partOf kernelPlaces)).AsksFor q q')
    (given : ∀ h ∈ q.hypotheses,
      isNumeric ((provedNumbers formers text.constructors text.judgments).judgment h.head.index) = false) :
    ∀ h ∈ q'.hypotheses,
      isNumeric ((provedNumbers formers text.constructors text.judgments).judgment h.head.index) = false :=
  asked_without kernel_inside numbers_not_assumed asks given

namespace Kernel

/-! ## Questions as trees -/

/-- The judgment with the number `i` of these trees. -/
def said (i : Nat) (ts : List Tree) : Tree := .node (.judgment i []) (fields ts)
where fields : List Tree → Fields HeadCode
  | [] => .nil
  | t :: ts => .cons 0 t (fields ts)

/-- A binary digit. -/
def bitTree : Bool → Tree
  | false => .node (.operation 84 []) .nil
  | true => .node (.operation 85 []) .nil

/-- An operation of Lean's library, with the trees `bits` of the binary digits. -/
def operationTree (bits : Bool → Tree) : Operation → Tree
  | .add => .node (.operation 73 []) .nil
  | .sub => .node (.operation 74 []) .nil
  | .mul => .node (.operation 75 []) .nil
  | .pow => .node (.operation 76 []) .nil
  | .div => .node (.operation 77 []) .nil
  | .mod => .node (.operation 78 []) .nil
  | .shiftLeft => .node (.operation 79 []) .nil
  | .shiftRight => .node (.operation 80 []) .nil
  | .gcd => .node (.operation 81 []) .nil
  | .digitwise i j k =>
      .node (.operation 83 []) (.cons 0 (bits i) (.cons 0 (bits j) (.cons 0 (bits k) .nil)))

/-- **A question about numbers as a judgment of the kernel's page**, in numbers. -/
def tree (bits : Bool → Tree) : Question Tree → Tree
  | .logic (.next a b) => said Label.next [a, b]
  | .logic (.sum a b c) => said Label.sum [a, b, c]
  | .logic (.less a b) => said Label.less [a, b]
  | .logic (.product a b c) => said Label.product [a, b, c]
  | .logic (.power a b c) => said Label.power [a, b, c]
  | .logic (.quotient a b q r) => said Label.quotient [a, b, q, r]
  | .logic (.behind a b c) => said Label.behind [a, b, c]
  | .logic (.residue a b m r) => said Label.residue [a, b, m, r]
  | .logic (.logarithm a b) => said Label.logarithm [a, b]
  | .logic (.follows i a b) => said Label.follows [bits i, a, b]
  | .logic (.gives o a b c) => said Label.gives [operationTree bits o, a, b, c]
  | .following a b => said Label.following [a, b]
  | .previous a b => said Label.previous [a, b]
  | .doubled a b => said Label.doubled [a, b]
  | .positive a => said Label.positive [a]
  | .difference a b c => said Label.difference [a, b, c]
  | .smaller a b => said Label.smaller [a, b]
  | .dividing a b q r => said Label.dividing [a, b, q, r]
  | .divided a b q r => said Label.divided [a, b, q, r]
  | .reduced a b i c => said Label.reduced [a, b, bits i, c]

theorem question_names : (judgmentNames.drop Label.following).take 9 = ["following", "previous", "doubled", "positive",
    "difference", "smaller", "dividing", "divided", "reduced"] := by decide +kernel

/-- Whether the number `i` belongs to one of the twenty judgments about numbers. -/
def isArithmetic (i : Nat) : Bool := isNumeric i || (Nat.ble Label.following i && Nat.ble i Label.reduced)

/-- The digits that a tree shows, up to a tree that begins with no digit. -/
def digitsOf : Tree → Digits Tree
  | .node (.operation 64 []) .nil => .zero
  | .node (.operation 65 []) (.cons 0 n .nil) => .even (digitsOf n)
  | .node (.operation 66 []) (.cons 0 n .nil) => .odd (digitsOf n)
  | t => .other t

/-- The question that a tree shows. -/
def questionOf : Tree → Option (Question Tree)
  | .node (.judgment Label.following []) (.cons 0 a (.cons 0 b .nil)) => some (.following a b)
  | .node (.judgment Label.previous []) (.cons 0 a (.cons 0 b .nil)) => some (.previous a b)
  | .node (.judgment Label.doubled []) (.cons 0 a (.cons 0 b .nil)) => some (.doubled a b)
  | .node (.judgment Label.difference []) (.cons 0 a (.cons 0 b (.cons 0 c .nil))) => some (.difference a b c)
  | .node (.judgment Label.smaller []) (.cons 0 a (.cons 0 b .nil)) => some (.smaller a b)
  | .node (.judgment Label.divided []) (.cons 0 a (.cons 0 b (.cons 0 q (.cons 0 r .nil)))) => some (.divided a b q r)
  | t => (statementOf t).map .logic

/-- **What a tree says about numbers holds.** A tree that says nothing about them is fine, too. -/
def Fine (t : Tree) : Prop := match questionOf t with
  | some q => (q.map digitsOf).Means
  | none => True

theorem fine_of_none {t : Tree} (shows : questionOf t = none) : Fine t := by
  unfold Fine
  rw [shows]
  trivial

theorem arithmetic_of_question {t : Tree} {q : Question Tree} (shows : questionOf t = some q) :
    (statedBy t).any isArithmetic = true := by
  unfold questionOf at shows
  split at shows <;> try rfl
  obtain ⟨x, shows, _⟩ := Option.map_eq_some_iff.mp shows
  unfold statementOf at shows
  split at shows <;> first | rfl | cases shows

/-! ## The inferences about numbers -/

/-- The inferences of the kernel, from `FollowingZero` to `Divided`. -/
def kernelCodes : List InferenceCode := evaluated% ((codes.drop firstOwn).take 26)

/-- The inferences that say what the further judgments mean, from `MeansFollowing` on, and their definitions. -/
def meaningCodes : List InferenceCode :=
  evaluated% ((codes.drop (names.idxOf "MeansFollowing")).take 6 ++ (codes.drop (names.idxOf "DefFollowing")).take 9)

/-- Only these inferences and the 54 of the logic conclude a judgment about numbers. -/
theorem arithmetic_conclusions : (codes.all fun c => (judgmentOf c.conclusion).any fun i => !isArithmetic i ||
    decide (c ∈ arithmeticCodes ++ (kernelCodes ++ meaningCodes))) = true := by
  kernel_reflexivity

theorem plain_arithmetic : ∀ c ∈ arithmeticCodes ++ (kernelCodes ++ meaningCodes), c.isPlain = true := by
  decide +kernel

/-! ## What holds of every derivation -/

/-- What trees say about numbers, for the inference `c`: its conclusion is fine if its premises are. -/
def Passes (c : InferenceCode) : Prop := ∀ (sorts : List SortCode) (v : Nat → Tree),
  (∀ a ∈ c.premises, Fine (fill (HeadCode.subst sorts) v 0 a.judgment)) →
    Fine (fill (HeadCode.subst sorts) v 0 c.conclusion)

/-- Write out what the inferences say. -/
macro "spelled_out" : tactic => `(tactic| (
  simp only [Passes, arithmeticCodes, kernelCodes, meaningCodes, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_implies, fill, fillFields, children, HeadCode.subst, SortCode.substAll, here,
    forall_const, Nat.reduceAdd]))

open Derived in
/-- **What the kernel's inferences conclude means something true**, if this is so of their premises. -/
theorem kernel_passes : ∀ c ∈ kernelCodes, Passes c := by
  spelled_out
  refine ⟨?followingZero, ?followingEven, ?followingOdd, ?previousOne, ?previousOddEven, ?previousOddOdd, ?previousEven,
    ?doubledZero, ?doubledEven, ?doubledOdd, ?positiveEven, ?positiveOdd, ?differenceNone, ?differenceSame,
    ?differenceEven, ?differenceOdd, ?differenceOddEven, ?differenceEvenOdd, ?smaller, ?reducedOff, ?reducedOn,
    ?dividingNone, ?dividingEven, ?dividingOdd, ?dividedByNone, ?divided⟩
  case followingZero => exact fun _ => nextZero
  case followingEven => exact fun _ => nextEven
  case followingOdd => exact fun _ => nextOdd
  case previousOne => exact fun _ => nextZero
  case previousOddEven => exact fun _ => nextEven
  case previousOddOdd => exact fun _ => nextEven
  case previousEven => exact fun _ => nextOdd
  case doubledZero => exact fun _ => followsZero
  case doubledEven => exact fun _ => followsEven
  case doubledOdd => exact fun _ => followsOdd
  case positiveEven => exact fun _ => trivial
  case positiveOdd => exact fun _ => trivial
  case differenceNone => exact fun _ => ⟨sumZero, zeroSum⟩
  case differenceSame => exact fun _ => ⟨zeroSum, sumZero⟩
  case differenceEven => exact fun _ p => ⟨sumEvenEven p.1.1, sumEvenEven p.1.2⟩
  case differenceOdd => exact fun _ p => ⟨sumEvenOdd p.1.1, sumOddEven p.1.2⟩
  case differenceOddEven => exact fun _ p => ⟨sumOddEven p.1, sumEvenOdd p.2⟩
  case differenceEvenOdd => exact fun _ p => ⟨sumOddOdd p.2.1 p.1, sumOddOdd p.2.2 p.1⟩
  case smaller => exact fun _ p => less p.2.2 p.1
  case reducedOff => exact fun _ _ => trivial
  case reducedOn => exact fun _ _ => trivial
  case dividingNone => exact fun _ => trivial
  case dividingEven => exact fun _ _ => trivial
  case dividingOdd => exact fun _ _ => trivial
  case dividedByNone => exact fun _ => quotientZero
  case divided => exact fun _ p => quotient p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- **The judgments mean what the page says they mean.** -/
theorem meaning_passes : ∀ c ∈ meaningCodes, Passes c := by
  spelled_out
  exact ⟨fun _ p => p, fun _ p => p, fun _ p => p.1, fun _ p => p.2, fun _ p => p, fun _ p => p,
    fun _ p => p, fun _ p => p, fun _ p => p, fun _ => trivial, fun _ p => p, fun _ p => p, fun _ p => p,
    fun _ => trivial, fun _ => trivial⟩

/-- `follows(i, a, b)` says something only if `i` is a digit. -/
theorem fine_follows {i a b : Tree} : Fine (said Label.follows [i, a, b]) ↔
    ∀ i', bitOf i = some i' → Derived (.follows i' (digitsOf a) (digitsOf b)) := by
  change Fine (.node (.judgment Label.follows []) (.cons 0 i (.cons 0 a (.cons 0 b .nil)))) ↔ _
  cases shown : bitOf i with
  | none => simp [Fine, questionOf, statementOf, shown]
  | some i' => simp [Fine, questionOf, statementOf, shown, Question.map, Statement.map, Question.Means]

/-- `gives(Digitwise i j k, a, b, c)` says something only if `i`, `j` and `k` are digits. -/
theorem fine_digitwise {i j k a b c : Tree} :
    Fine (said Label.gives [.node (.operation 83 []) (.cons 0 i (.cons 0 j (.cons 0 k .nil))), a, b, c]) ↔
      ∀ i' j' k', bitOf i = some i' → bitOf j = some j' → bitOf k = some k' →
        Derived (.gives (.digitwise i' j' k') (digitsOf a) (digitsOf b) (digitsOf c)) := by
  change Fine (.node (.judgment Label.gives []) (.cons 0 (.node (.operation 83 []) (.cons 0 i (.cons 0 j (.cons 0 k .nil))))
    (.cons 0 a (.cons 0 b (.cons 0 c .nil))))) ↔ _
  cases first : bitOf i <;> cases second : bitOf j <;> cases third : bitOf k <;>
    simp [Fine, questionOf, statementOf, operationOf, first, second, third, Question.map, Statement.map,
      Question.Means]

/-- One step of an operation that goes digit by digit, where `n` is one of `i`, `j` and `k`, or 0. -/
theorem fine_step {i j k n a b c d a' b' : Tree}
    (premises : Fine (said Label.gives [.node (.operation 83 []) (.cons 0 i (.cons 0 j (.cons 0 k .nil))), a, b, c]) ∧
      Fine (said Label.follows [n, c, d]))
    (step : ∀ i' j' k', bitOf i = some i' → bitOf j = some j' → bitOf k = some k' →
      Derived (.gives (.digitwise i' j' k') (digitsOf a) (digitsOf b) (digitsOf c)) →
      (∀ n', bitOf n = some n' → Derived (.follows n' (digitsOf c) (digitsOf d))) →
        Derived (.gives (.digitwise i' j' k') (digitsOf a') (digitsOf b') (digitsOf d))) :
    Fine (said Label.gives [.node (.operation 83 []) (.cons 0 i (.cons 0 j (.cons 0 k .nil))), a', b', d]) :=
  fine_digitwise.mpr fun i' j' k' first second third => step i' j' k' first second third
    (fine_digitwise.mp premises.1 i' j' k' first second third) (fine_follows.mp premises.2)

open Derived in
/-- **What the inferences of the logic conclude about numbers is derived by the 54 inferences**, if this is so of their
premises. -/
theorem logic_passes : ∀ c ∈ arithmeticCodes, Passes c := by
  spelled_out
  exact ⟨fun _ => nextZero, fun _ => nextEven, fun _ => nextOdd,
    fun _ => zeroSum, fun _ => sumZero, fun _ => sumEvenEven, fun _ => sumEvenOdd, fun _ => sumOddEven,
    fun _ p => sumOddOdd p.1 p.2, fun _ p => less p.1 p.2,
    fun _ => zeroProduct, fun _ => productZero, fun _ => evenProduct, fun _ p => oddProduct p.1 p.2,
    fun _ => powerZero, fun _ p => powerEven p.1 p.2, fun _ p => powerOdd p.1 p.2.1 p.2.2,
    fun _ p => quotient p.1 p.2.1 p.2.2, fun _ => quotientZero,
    fun _ => behindNone, fun _ => behindAll, fun _ p => behindEven p.1 p.2, fun _ p => behindOdd p.1 p.2,
    fun _ => residueZero, fun _ p => residueEven p.1 p.2.1 p.2.2, fun _ p => residueOdd p.1 p.2.1 p.2.2.1 p.2.2.2,
    fun _ => givesSum, fun _ => givesDifference, fun _ => givesNothing, fun _ => givesProduct, fun _ => givesPower,
    fun _ => givesQuotient, fun _ => givesRemainder, fun _ => givesShiftedZero, fun _ p => givesShifted p.1 p.2.1 p.2.2,
    fun _ => givesBehind, fun _ => givesDivisor, fun _ p => givesSmaller p.1 p.2.1 p.2.2,
    fun _ => logarithmZero, fun _ => logarithmOne, fun _ p => logarithmEven p.1 p.2.1 p.2.2,
    fun _ p => logarithmOdd p.1 p.2.1 p.2.2,
    fun _ => followsOn, fun _ => followsZero, fun _ => followsEven, fun _ => followsOdd,
    fun _ => fine_digitwise.mpr fun _ _ _ first _ _ => Option.some.inj first ▸ givesSecond,
    fun _ => fine_digitwise.mpr fun _ _ _ first _ _ => Option.some.inj first ▸ givesNoSecond,
    fun _ => fine_digitwise.mpr fun _ _ _ _ second _ => Option.some.inj second ▸ givesFirst,
    fun _ => fine_digitwise.mpr fun _ _ _ _ second _ => Option.some.inj second ▸ givesNoFirst,
    fun _ p => fine_step p fun _ _ _ _ _ _ same follows => givesEvenEven same (follows _ rfl),
    fun _ p => fine_step p fun _ _ _ first _ _ same follows => givesEvenOdd same (follows _ first),
    fun _ p => fine_step p fun _ _ _ _ second _ same follows => givesOddEven same (follows _ second),
    fun _ p => fine_step p fun _ _ _ _ _ third same follows => givesOddOdd same (follows _ third)⟩

/-! ## Sequents -/

/-- **Judgments about numbers that ask for no others**: `p` holds of some of the twenty, and if it holds of what an
inference of `cs` concludes, then it holds of what this inference asks for. -/
structure Enclosed (p : Nat → Bool) (cs : List InferenceCode) : Prop where
  numeric : ∀ i, p i = true → isArithmetic i = true
  asks : ∀ c ∈ cs, (judgmentOf c.conclusion).any p = true → ∀ a ∈ c.premises, (judgmentOf a.judgment).any p = true

theorem Enclosed.mono {p : Nat → Bool} {cs cs' : List InferenceCode} (enclosed : Enclosed p cs)
    (fewer : ∀ c ∈ cs', c ∈ cs) : Enclosed p cs' :=
  ⟨enclosed.numeric, fun c mem => enclosed.asks c (fewer c mem)⟩

theorem enclosed_of_test {p : Nat → Bool} {cs : List InferenceCode} (numeric : ∀ i, p i = true → isArithmetic i = true)
    (test : (cs.all fun c => !(judgmentOf c.conclusion).any p ||
      c.premises.all fun a => (judgmentOf a.judgment).any p) = true) : Enclosed p cs :=
  ⟨numeric, fun c mem concludes => List.all_eq_true.mp ((Bool.or_eq_true_iff.mp
    (List.all_eq_true.mp test c mem)).resolve_left (by rw [concludes]; exact Bool.false_ne_true))⟩

/-- The twenty judgments ask only for each other, on the whole page. -/
theorem enclosed_all : Enclosed isArithmetic codes := enclosed_of_test (fun _ => id) (by kernel_reflexivity)

/-- What a sequent in numbers says of a judgment in `p` is true, unless one of its hypotheses is in `p`, too. -/
def Sound (p : Nat → Bool) (r : SequentCode) : Prop :=
  (∀ h ∈ r.hypotheses, (statedBy h).any p = false) → (statedBy r.conclusion).any p = true → Fine r.conclusion

theorem fine_of_other {t : Tree} (other : (statedBy t).any isArithmetic = false) : Fine t := by
  refine fine_of_none ?_
  cases shows : questionOf t with
  | none => rfl
  | some q => exact (Bool.false_ne_true (other.symm.trans (arithmetic_of_question shows))).elim

theorem sequent_plain {c : InferenceCode} (is : c.isPlain = true) {a : PremiseCode} (mem : a ∈ c.premises)
    (sorts : List SortCode) (values : List Tree) (Γ : List SortCode) (hs : List Tree) :
    a.sequent sorts values Γ hs = ⟨Γ, hs, instanceOf sorts values 0 a.judgment⟩ := by
  obtain ⟨bs, is', j⟩ := a
  obtain ⟨first, second⟩ :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp is).2 _ mem)
  obtain rfl := List.isEmpty_iff.mp first
  obtain rfl := List.isEmpty_iff.mp second
  exact congrArg (SequentCode.mk Γ · _) ((List.map_congr_left fun t _ => lift_nothing t).trans (List.map_id _))

theorem stated_instance {p : Nat → Bool} {t : SchemeTree} (states : (judgmentOf t).any p = true)
    (sorts : List SortCode) (values : List Tree) : (statedBy (instanceOf sorts values 0 t)).any p = true := by
  obtain ⟨i, concludes, holds⟩ := exists_judgment states
  rwa [statedBy_instanceOf sorts values 0 concludes, Option.any_some]

/-- **The inferences of the text keep this.** -/
theorem sound_kept {p : Nat → Bool} {cs : List InferenceCode} (enclosed : Enclosed p cs) (some : ∀ c ∈ cs, c ∈ codes) :
    ∀ c ∈ cs, c.Keeps (Sound p) := by
  intro c mem sorts values Γ hs premises clean about
  obtain ⟨i, concludes, which⟩ := exists_judgment (List.all_eq_true.mp arithmetic_conclusions c (some c mem))
  rcases Bool.or_eq_true_iff.mp which with other | there
  · refine fine_of_other ?_
    rw [statedBy_instanceOf sorts values 0 concludes, Option.any_some]
    exact (Bool.not_eq_true' _).mp other
  · have inside := of_decide_eq_true there
    have passes : Passes c := by
      rcases List.mem_append.mp inside with logic | others
      · exact logic_passes c logic
      · exact (List.mem_append.mp others).elim (kernel_passes c) (meaning_passes c)
    have states : (judgmentOf c.conclusion).any p = true := by
      rw [statedBy_instanceOf sorts values 0 concludes] at about
      rwa [concludes]
    refine passes sorts (fun n => values[n]?.getD (.idx 0)) fun a asked => ?_
    have premise := premises a asked
    rw [sequent_plain (plain_arithmetic c inside) asked] at premise
    exact premise clean (stated_instance (enclosed.asks c mem states a asked) sorts values)

/-! ## What the page derives is true -/

/-- Numbers for the sorts, operations and judgments of the kernel's page. -/
abbrev numbers : Numbers K (.ofList text.constructors)
    (JudgmentsWithProofs.table (declared text.judgments) (claims K)) (nothing K) :=
  provedNumbers formers text.constructors text.judgments

/-- The judgments and claims of the kernel's page. -/
abbrev J {V : Type} (B : Frame (objects text V)) (Γ : List (Ty K V)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (CollectionSplices.extend (.ofList text.constructors))
    (JudgmentsWithProofs.table (declared text.judgments) (claims K)) V) B Γ

/-- The number of a judgment of the page. -/
abbrev numberOf {V : Type} {B : Frame (objects text V)} {Γ : List (Ty K V)} (j : J B Γ) : Nat :=
  numbers.judgment j.head.index

section Derivations
variable {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)}
  (X : Places V) (M : Places B.Names) (C : GuardedPremises.Interpretation B)
  {I : Instances (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B} {places : List Nat}

set_option smartUnfolding false in
/-- **What is derived about numbers is true.** The page may have any of its inferences, and further ones that conclude
nothing in `p`. -/
theorem fine_of_derives (inside : ∀ i ∈ places, i < text.rules.length) {p : Nat → Bool}
    (enclosed : Enclosed p (part codes places)) (quiet : ∀ ps q, I ps q → p (numberOf q.conclusion) = false)
    {hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ}
    (clean : ∀ h ∈ hs, p (numberOf h) = false) {j : J B Γ} (about : p (numberOf j) = true)
    (derived : DerivesWith (reconstructed (partOf places)) B C I ⟨Γ, hs, j⟩) :
    Fine (codeJudgment numbers X M (plain j)) := by
  have accepted := accepted_part text_coded.1 inside
  have kept : ∀ c ∈ (found (partOf places)).map (codeProved formers), c.Keeps (Sound p) := by
    rw [codes_part text_coded.1 inside formers text_coded.2]
    exact sound_kept enclosed fun c mem => mem_of_part mem
  have number {Γ : List (Ty K V)} (j : J B Γ) : (statedBy (codeJudgment numbers X M (plain j))).any p =
      p (numberOf j) := by
    rw [statedBy_code, Option.any_some]
    rfl
  have closed : (pageOf (partOf places)).Closed B fun q => Sound p (codeSequent X M numbers (allProved q)) :=
    closed_text_of_keeps (F := formers) (readings_found accepted)
      (fun _ _ t mem clean about => (Bool.false_ne_true ((clean t mem).symm.trans about)).elim) kept
  have sound : Sound p (codeSequent X M numbers (allProved ⟨Γ, hs, j⟩)) := by
    refine derivesWith_split_of _ C derived _ (((pageOf (partOf places)).closed_logic B C _).mpr closed) ?_
    intro ps q rule _ _ about
    exact (Bool.false_ne_true ((quiet ps q rule).symm.trans ((number q.conclusion).symm.trans about))).elim
  refine sound (fun h mem => ?_) ((number j).trans about)
  obtain ⟨h', proved, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, there, rfl⟩ := List.mem_map.mp proved
  exact (number j).trans (clean j there)
end Derivations

/-! ## What is true is derived -/

section Terms
variable {U : Type} {F : Frame (objects text U)} {Γ : List (Ty K U)}

theorem digits_arity : K "Digits" = some 0 := by decide +kernel
theorem bit_arity : K "Bit" = some 0 := by decide +kernel

/-- The numbers. -/
abbrev digits : Ty K U := .con "Digits" [] digits_arity
/-- The binary digits. -/
abbrev bit : Ty K U := .con "Bit" [] bit_arity

abbrev constructorCount : Nat := evaluated% text.constructors.length

def zeroTerm : T F Γ digits := .op (.inl ⟨.declared ⟨.inl (64 : Fin constructorCount), noSorts⟩, rfl⟩) .nil
def evenTerm (n : T F Γ digits) : T F Γ digits :=
  .op (.inl ⟨.declared ⟨.inl (65 : Fin constructorCount), noSorts⟩, rfl⟩) (.cons n .nil)
def oddTerm (n : T F Γ digits) : T F Γ digits :=
  .op (.inl ⟨.declared ⟨.inl (66 : Fin constructorCount), noSorts⟩, rfl⟩) (.cons n .nil)

/-- A binary digit as a term. -/
def bitTerm : Bool → T F Γ bit
  | false => .op (.inl ⟨.declared ⟨.inl (84 : Fin constructorCount), noSorts⟩, rfl⟩) .nil
  | true => .op (.inl ⟨.declared ⟨.inl (85 : Fin constructorCount), noSorts⟩, rfl⟩) .nil

/-- Digits as a term, with the term `f l` in the place of `l`. -/
def spell {L : Type} (f : L → T F Γ digits) : Digits L → T F Γ digits
  | .other l => f l
  | .zero => zeroTerm
  | .even n => evenTerm (spell f n)
  | .odd n => oddTerm (spell f n)
end Terms

/-- The places of the 54 inferences of the logic and of the 26 of the kernel. -/
def arithmeticPlaces : List Nat := evaluated% (List.range' firstNumber 54 ++ List.range' firstOwn 26)

theorem arithmetic_placed : part codes arithmeticPlaces = arithmeticCodes ++ kernelCodes := by kernel_reflexivity

/-- Six of these places, in portions. -/
def firstOfPortion (k : Nat) : Nat := if k < 9 then firstNumber + k * 6 else firstOwn + (k - 9) * 6

/-- Whether six of these inferences ask only for judgments and equations. -/
def fittingPortion (k : Nat) : Bool := testedFrom text fitting (firstOfPortion k) 6

kernel_checks fittingPortions : fittingPortion below 14

theorem in_portion : ∀ i ∈ arithmeticPlaces, ∃ k < 14, firstOfPortion k ≤ i ∧ i < firstOfPortion k + 6 := by
  decide +kernel

theorem arithmetic_inside : ∀ i ∈ arithmeticPlaces, i < text.rules.length := by
  have small : ∀ i ∈ arithmeticPlaces, i < codes.length := by decide +kernel
  exact fun i mem => (show text.rules.length = codes.length by kernel_reflexivity) ▸ small i mem

theorem fitting_within (r : Reading text) (rs : List (Scheme K ParametricDecode.Rule)) :
    fitting (Reading.within (k := text) (is := text.rules) rs r) = fitting r := by
  kernel_rfl

/-- **The 80 inferences ask only for judgments and equations.** -/
theorem arithmetic_fits : fits (partOf arithmeticPlaces) = true := by
  refine fits_of_found (accepted_part text_coded.1 arithmetic_inside) fun r mem => ?_
  rw [found_part text_coded.1 arithmetic_inside] at mem
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, inside, found⟩ := List.mem_filterMap.mp there
  obtain ⟨bound, read⟩ := reading_found text_coded.1 found
  obtain ⟨k, small, low, high⟩ := in_portion i inside
  obtain ⟨r', read', passes⟩ := testedAt_iff.mp (testedFrom_iff.mp (fittingPortions k small) ⟨i, bound⟩ low high)
  obtain rfl := Except.ok.inj (read.symm.trans read')
  exact (fitting_within r _).trans passes

section Kept
variable {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)}
  {X : Places V} {M : Places B.Names} {C : GuardedPremises.Interpretation B} {places : List Nat}
  {D : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop}

/-- The page of the 80 inferences. -/
abbrev arithmetic : ParametricDecode.Declarations K := partOf arithmeticPlaces

set_option smartUnfolding false in
/-- A set that is closed under a page with the 80 inferences is closed under these alone. -/
theorem closed_arithmetic (inside : ∀ i ∈ places, i < text.rules.length) (all : ∀ i ∈ arithmeticPlaces, i ∈ places)
    (closed : ClosedOf (reconstructed (partOf places)) B C (fun _ _ => True) D) :
    (pageOf arithmetic).Closed B D := by
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_part text_coded.1 inside) B C D).mp closed
  refine ((pageOf arithmetic).closed_logic B C D).mp
    ((closedOf_split (inferences arithmetic) C (ofClaims_of_fits (d := arithmetic) arithmetic_fits) D).mpr
      ((closed_iff_readings (readings_part text_coded.1 arithmetic_inside) B C D).mpr ⟨assumed, fun r mem => ?_⟩))
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, here, found⟩ := List.mem_filterMap.mp there
  exact holds _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, all i here, found⟩))

theorem found_arithmetic : (found arithmetic).map (codeProved (d := arithmetic) (js := arithmetic.judgments)
    (is := arithmetic.rules) formers) = arithmeticCodes ++ kernelCodes :=
  (codes_part text_coded.1 arithmetic_inside formers text_coded.2).trans arithmetic_placed

omit [DecidableEq V] in
theorem keptBy_first (closed : (pageOf arithmetic).Closed B D) :
    ∀ c ∈ (found arithmetic).map (codeProved (d := arithmetic) (js := arithmetic.judgments) (is := arithmetic.rules)
      formers), c.KeptBy (provedNumbers formers arithmetic.constructors arithmetic.judgments) X M (Recorded D) :=
  ((closed_text_iff (d := arithmetic) (F := formers) (X := X) (M := M)
    (readings_found (accepted_part text_coded.1 arithmetic_inside))).mp closed).2

theorem mem_found {c : InferenceCode} (mem : c ∈ arithmeticCodes ++ kernelCodes) :
    c ∈ (found arithmetic).map (codeProved (d := arithmetic) (js := arithmetic.judgments) (is := arithmetic.rules)
      formers) := by
  rw [found_arithmetic]
  exact mem

theorem site_arithmetic {c : InferenceCode} (mem : c ∈ arithmeticCodes ++ kernelCodes) :
    ∃ s : Site arithmetic, codeProved (d := arithmetic) (js := arithmetic.judgments) (is := arithmetic.rules)
      formers s.reading = c := by
  obtain ⟨r, there, same⟩ := List.mem_map.mp (mem_found mem)
  obtain ⟨s, rfl⟩ := (reading_mem (readings_found (accepted_part text_coded.1 arithmetic_inside)) r).mp there
  exact ⟨s, same⟩

omit [DecidableEq V] in
/-- So it keeps their codes. -/
theorem kept_arithmetic (closed : (pageOf arithmetic).Closed B D) {Γ : List (Ty K V)}
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) :
    ∀ c ∈ arithmeticCodes ++ kernelCodes, ForValues numbers X M Γ
      (fun us => (∀ a ∈ c.premises, Has numbers X M D hs (instanceOf [] us 0 a.judgment)) →
        Has numbers X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) := by
  intro c mem
  obtain ⟨s, same⟩ := site_arithmetic mem
  refine InferenceCode.KeptBy.has (K := (pageOf arithmetic).proving) (s := s)
    (keptBy_first (X := X) (M := M) closed c (mem_found mem)) (same ▸ codeOfSite formers s) (plain_arithmetic c ?_) hs
  exact (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
    List.mem_append_right _ (List.mem_append_left _ mem)
end Kept

section Found
variable {V L : Type} {B : Frame (objects text V)} {Γ : List (Ty K V)} {X : Places V} {M : Places B.Names}
  {D : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop}

theorem forValues_digits {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former (evaluated% (logicFamilies.findIdx fun f => f.head.name == "Digits")) []) :: fields) ↔
      ∀ a : T B Γ digits, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], digits)

theorem forValues_bit {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former (evaluated% (logicFamilies.findIdx fun f => f.head.name == "Bit")) []) :: fields) ↔
      ∀ i : T B Γ bit, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree i :: us)) fields :=
  forValues_cons ([], bit)

/-- Write out what the inferences say about the trees of terms. -/
macro "written_for_terms" : tactic => `(tactic| (
  simp only [arithmeticCodes, kernelCodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, List.map_cons, List.map_nil, fieldAt, SortCode.substAll, SortCode.subst,
    forValues_digits, forValues_bit, forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at *))

variable (X M) in
/-- The tree of a question about digits, with the term `f l` in the place of `l`. -/
abbrev treeOf (f : L → T B Γ digits) (q : Question (Digits L)) : Tree :=
  tree (fun i => (coding numbers X M).tree (bitTerm i : T B Γ bit))
    (q.map fun n => (coding numbers X M).tree (spell f n))

theorem has_of_derived (closed : (pageOf arithmetic).Closed B D)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) (f : L → T B Γ digits)
    {x : Statement (Digits L)} (derived : Derived x) : Has numbers X M D hs (treeOf X M f (.logic x)) := by
  have all := (List.forall_mem_append.mp (kept_arithmetic (X := X) (M := M) closed hs)).1
  clear closed
  written_for_terms
  obtain ⟨nextZero, nextEven, nextOdd, zeroSum, sumZero, sumEvenEven, sumEvenOdd, sumOddEven, sumOddOdd, less,
    zeroProduct, productZero, evenProduct, oddProduct, powerZero, powerEven, powerOdd, quotient, quotientZero,
    behindNone, behindAll, behindEven, behindOdd, residueZero, residueEven, residueOdd, givesSum, givesDifference,
    givesNothing, givesProduct, givesPower, givesQuotient, givesRemainder, givesShiftedZero, givesShifted, givesBehind,
    givesDivisor, givesSmaller, logarithmZero, logarithmOne, logarithmEven, logarithmOdd, followsOn, followsZero,
    followsEven, followsOdd, givesSecond, givesNoSecond, givesFirst, givesNoFirst, givesEvenEven, givesEvenOdd,
    givesOddEven, givesOddOdd⟩ := all
  induction derived with
  | nextZero => exact nextZero
  | nextEven => exact nextEven _
  | nextOdd _ a => exact nextOdd _ _ a
  | zeroSum => exact zeroSum _
  | sumZero => exact sumZero _
  | sumEvenEven _ a => exact sumEvenEven _ _ _ a
  | sumEvenOdd _ a => exact sumEvenOdd _ _ _ a
  | sumOddEven _ a => exact sumOddEven _ _ _ a
  | sumOddOdd _ _ a b => exact sumOddOdd _ _ _ _ ⟨a, b⟩
  | less _ _ a b => exact less _ _ _ _ ⟨a, b⟩
  | zeroProduct => exact zeroProduct _
  | productZero => exact productZero _
  | evenProduct _ a => exact evenProduct _ _ _ a
  | oddProduct _ _ a b => exact oddProduct _ _ _ _ ⟨a, b⟩
  | powerZero => exact powerZero _
  | powerEven _ _ a b => exact powerEven _ _ _ _ ⟨a, b⟩
  | powerOdd _ _ _ a b c => exact powerOdd _ _ _ _ _ ⟨a, b, c⟩
  | quotient _ _ _ a b c => exact quotient _ _ _ _ _ ⟨a, b, c⟩
  | quotientZero => exact quotientZero _
  | behindNone => exact behindNone _
  | behindAll => exact behindAll _
  | behindEven _ _ a b => exact behindEven _ _ _ _ ⟨a, b⟩
  | behindOdd _ _ a b => exact behindOdd _ _ _ _ ⟨a, b⟩
  | residueZero _ a => exact residueZero _ _ _ _ a
  | residueEven _ _ _ a b c => exact residueEven _ _ _ _ _ _ _ ⟨a, b, c⟩
  | residueOdd _ _ _ _ a b c d => exact residueOdd _ _ _ _ _ _ _ _ ⟨a, b, c, d⟩
  | givesSum _ a => exact givesSum _ _ _ a
  | givesDifference _ a => exact givesDifference _ _ _ a
  | givesNothing _ a => exact givesNothing _ _ a
  | givesProduct _ a => exact givesProduct _ _ _ a
  | givesPower _ a => exact givesPower _ _ _ a
  | givesQuotient _ a => exact givesQuotient _ _ _ _ a
  | givesRemainder _ a => exact givesRemainder _ _ _ _ a
  | givesShiftedZero => exact givesShiftedZero _
  | givesShifted _ _ _ a b c => exact givesShifted _ _ _ _ ⟨a, b, c⟩
  | givesBehind _ a => exact givesBehind _ _ _ a
  | givesDivisor => exact givesDivisor _
  | givesSmaller _ _ _ a b c => exact givesSmaller _ _ _ _ _ ⟨a, b, c⟩
  | logarithmZero => exact logarithmZero
  | logarithmOne => exact logarithmOne
  | logarithmEven _ _ _ a b c => exact logarithmEven _ _ _ ⟨a, b, c⟩
  | logarithmOdd _ _ _ a b c => exact logarithmOdd _ _ _ ⟨a, b, c⟩
  | followsOn => exact followsOn _
  | followsZero => exact followsZero
  | followsEven => exact followsEven _
  | followsOdd => exact followsOdd _
  | givesSecond => exact givesSecond _ _ _
  | givesNoSecond => exact givesNoSecond _ _ _
  | givesFirst => exact givesFirst _ _ _
  | givesNoFirst => exact givesNoFirst _ _ _
  | givesEvenEven _ _ a b => exact givesEvenEven _ _ _ _ _ _ _ ⟨a, b⟩
  | givesEvenOdd _ _ a b => exact givesEvenOdd _ _ _ _ _ _ _ ⟨a, b⟩
  | givesOddEven _ _ a b => exact givesOddEven _ _ _ _ _ _ _ ⟨a, b⟩
  | givesOddOdd _ _ a b => exact givesOddOdd _ _ _ _ _ _ _ ⟨a, b⟩

theorem has_of_computed (closed : (pageOf arithmetic).Closed B D)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) (f : L → T B Γ digits)
    {q : Question (Digits L)} (computed : Computed q) : Has numbers X M D hs (treeOf X M f q) := by
  have logic {x : Statement (Digits L)} (derived : Derived x) := has_of_derived (X := X) (M := M) closed hs f derived
  have all := (List.forall_mem_append.mp (kept_arithmetic (X := X) (M := M) closed hs)).2
  clear closed
  written_for_terms
  obtain ⟨followingZero, followingEven, followingOdd, previousOne, previousOddEven, previousOddOdd, previousEven,
    doubledZero, doubledEven, doubledOdd, positiveEven, positiveOdd, differenceNone, differenceSame, differenceEven,
    differenceOdd, differenceOddEven, differenceEvenOdd, smaller, reducedOff, reducedOn, dividingNone, dividingEven,
    dividingOdd, dividedByNone, divided⟩ := all
  induction computed with
  | logic derived => exact logic derived
  | followingZero => exact followingZero
  | followingEven => exact followingEven _
  | followingOdd _ a => exact followingOdd _ _ a
  | previousOne => exact previousOne
  | previousOddEven => exact previousOddEven _
  | previousOddOdd => exact previousOddOdd _
  | previousEven _ a => exact previousEven _ _ a
  | doubledZero => exact doubledZero
  | doubledEven => exact doubledEven _
  | doubledOdd => exact doubledOdd _
  | positiveEven => exact positiveEven _
  | positiveOdd => exact positiveOdd _
  | differenceNone => exact differenceNone _
  | differenceSame => exact differenceSame _
  | differenceEven _ _ a b => exact differenceEven _ _ _ ⟨a, b⟩
  | differenceOdd _ _ a b => exact differenceOdd _ _ _ ⟨a, b⟩
  | differenceOddEven _ a => exact differenceOddEven _ _ _ a
  | differenceEvenOdd _ _ a b => exact differenceEvenOdd _ _ _ _ ⟨a, b⟩
  | smaller _ _ a b => exact smaller _ _ _ _ ⟨a, b⟩
  | reducedOff _ a => exact reducedOff _ _ a
  | reducedOn _ a => exact reducedOn _ _ _ a
  | dividingNone => exact dividingNone _
  | dividingEven _ _ _ _ a b c d => exact dividingEven _ _ _ _ _ _ _ _ ⟨a, b, c, d⟩
  | dividingOdd _ _ _ a b c => exact dividingOdd _ _ _ _ _ _ _ ⟨a, b, c⟩
  | dividedByNone => exact dividedByNone _
  | divided _ _ _ _ _ a b c d e => exact divided _ _ _ _ _ ⟨a, b, c, d, e⟩

/-! ## Numbers -/

/-- Digits as a tree. -/
def written : Digits Tree → Tree
  | .other t => t
  | .zero => .node (.operation 64 []) .nil
  | .even n => .node (.operation 65 []) (.cons 0 (written n) .nil)
  | .odd n => .node (.operation 66 []) (.cons 0 (written n) .nil)

theorem written_digitsOf (t : Tree) : written (digitsOf t) = t := by
  induction t using digitsOf.induct with
  | case1 => rfl
  | case2 n same => exact congrArg (fun t => SignatureIndexedABT.Term.node _ (.cons 0 t .nil)) same
  | case3 n same => exact congrArg (fun t => SignatureIndexedABT.Term.node _ (.cons 0 t .nil)) same
  | case4 t zero even odd =>
      rw [digitsOf]
      · rfl
      · exact zero
      · exact even
      · exact odd

theorem digitsOf_written_number (n : Nat) : digitsOf (written (Digits.number n)) = Digits.number n := by
  induction n using Digits.cases_digits with
  | zero => rw [Digits.number_zero]; rfl
  | even n positive same => rw [Digits.number_even positive]; exact congrArg Digits.even same
  | odd n same => rw [Digits.number_odd]; exact congrArg Digits.odd same

theorem tree_spell_number (f : L → T B Γ digits) (n : Nat) :
    (coding numbers X M).tree (spell f (Digits.number n)) = written (Digits.number n) := by
  induction n using Digits.cases_digits with
  | zero => rw [Digits.number_zero, Digits.number_zero]; rfl
  | even n positive same =>
      rw [Digits.number_even positive, Digits.number_even positive]
      exact congrArg (fun t => SignatureIndexedABT.Term.node _ (.cons 0 t .nil)) same
  | odd n same =>
      rw [Digits.number_odd, Digits.number_odd]
      exact congrArg (fun t => SignatureIndexedABT.Term.node _ (.cons 0 t .nil)) same

/-- **What is computed about numbers is in every set that is closed under the 80 inferences.** -/
theorem has_of_numbers (closed : (pageOf arithmetic).Closed B D)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) {q : Question Nat}
    (computed : Computed (q.map Digits.number : Question (Digits Empty))) :
    Has numbers X M D hs (tree bitTree (q.map fun n => written (Digits.number n))) := by
  have has := has_of_computed (X := X) (M := M) closed hs Empty.elim computed
  have bits : (fun i => (coding numbers X M).tree (bitTerm i : T B Γ bit)) = bitTree := funext fun i => by
    cases i <;> rfl
  rw [treeOf, bits, Question.map_map] at has
  exact (congrArg (fun g => Has numbers X M D hs (tree bitTree (q.map g)))
    (funext (tree_spell_number (X := X) (M := M) Empty.elim))).mp has
end Found

end Kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
