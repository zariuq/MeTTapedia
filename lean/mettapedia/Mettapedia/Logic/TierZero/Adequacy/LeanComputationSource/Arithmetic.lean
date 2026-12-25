module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Digits
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Logic
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Page
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Arithmetic in Lean's logic

The logic of Lean has eleven judgments about numbers in binary digits: `next`, `sum`, `less`, `product`, `power`,
`quotient`, `behind`, `residue`, `logarithm`, `follows` and `gives`. `Digits.lean` proves what the inferences of
`Derived` derive. Here it is proved that they are the inferences of the page, and so what the logic derives about
numbers.

* `arithmetic_coded`: in the text of the page the 54 inferences from `NextZero` to `GivesOddOdd` have the codes
  `arithmeticCodes`. No other inference of the logic concludes one of the eleven judgments (`numeric_conclusions`).
* `derives_iff`: so the logic derives a judgment about numbers exactly if it is `Derived`.
* `derives_iff_holds`: it derives a statement about given numbers exactly if this is true. In particular it derives
  every closed judgment that a machine computes right (`derived_of_right`).
* `answered_of_derives`: a last term that it derives writes the right number. So where there is no such number, as for
  the one before 0, it derives nothing.
* `derives_sum_iff` and seven others: for most of the judgments it derives exactly one last term, the number without a
  zero in front. A product by 0 also has others (`derives_product_by_zero`), and so has what is computed with quotients
  (`second_answers`). They all write the same number.

This holds in every context, for hypotheses and lines that are not themselves about numbers. What a file tells the
kernel is of this kind (`told_not_numeric`), and nothing that the kernel's page asks has a hypothesis about numbers
(`asked_without_numbers`).

The kernel has further judgments about numbers. `following`, `previous`, `doubled`, `difference`, `smaller` and
`divided` are defined by the ones above. `positive`, `dividing` and `reduced` claim nothing. A judgment without a claim
gives no proof anything, so there is no theorem about these three, and a machine may answer them.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace Arithmetic

/-! ## Terms and judgments -/

theorem digits_arity : H "Digits" = some 0 := by decide +kernel
theorem bit_arity : H "Bit" = some 0 := by decide +kernel
theorem operation_arity : H "Operation" = some 0 := by decide +kernel

/-- The operations of the logic and of the framework. -/
abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms logicText.constructors

/-- The judgments and claims of the logic. -/
abbrev Judged : Schemes H Relation := JudgmentsWithProofs.table (declared logicText.judgments) (claims H)

section Terms
variable {U : Type}

/-- The numbers. -/
abbrev digits : Ty H U := .con "Digits" [] digits_arity
/-- The binary digits. -/
abbrev bit : Ty H U := .con "Bit" [] bit_arity
/-- The operations of Lean's library that the page computes. -/
abbrev operation : Ty H U := .con "Operation" [] operation_arity

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The judgments and claims in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

def zeroTerm : T F Γ digits := .op (.inl ⟨.declared ⟨.inl (61 : Fin 90), noSorts⟩, rfl⟩) .nil
def evenTerm (n : T F Γ digits) : T F Γ digits :=
  .op (.inl ⟨.declared ⟨.inl (62 : Fin 90), noSorts⟩, rfl⟩) (.cons n .nil)
def oddTerm (n : T F Γ digits) : T F Γ digits :=
  .op (.inl ⟨.declared ⟨.inl (63 : Fin 90), noSorts⟩, rfl⟩) (.cons n .nil)

/-- A binary digit as a term. -/
def bitTerm : Bool → T F Γ bit
  | false => .op (.inl ⟨.declared ⟨.inl (81 : Fin 90), noSorts⟩, rfl⟩) .nil
  | true => .op (.inl ⟨.declared ⟨.inl (82 : Fin 90), noSorts⟩, rfl⟩) .nil

def digitwiseTerm (i j k : T F Γ bit) : T F Γ operation :=
  .op (.inl ⟨.declared ⟨.inl (80 : Fin 90), noSorts⟩, rfl⟩) (.cons i (.cons j (.cons k .nil)))

/-- An operation as a term. -/
def Operation.term : Operation → T F Γ operation
  | .add => .op (.inl ⟨.declared ⟨.inl (70 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .sub => .op (.inl ⟨.declared ⟨.inl (71 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .mul => .op (.inl ⟨.declared ⟨.inl (72 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .pow => .op (.inl ⟨.declared ⟨.inl (73 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .div => .op (.inl ⟨.declared ⟨.inl (74 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .mod => .op (.inl ⟨.declared ⟨.inl (75 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .shiftLeft => .op (.inl ⟨.declared ⟨.inl (76 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .shiftRight => .op (.inl ⟨.declared ⟨.inl (77 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .gcd => .op (.inl ⟨.declared ⟨.inl (78 : Fin 90), noSorts⟩, rfl⟩) .nil
  | .digitwise i j k => digitwiseTerm (bitTerm i) (bitTerm j) (bitTerm k)

/-- `follows(i, a, b)`, where any term can stand for the digit `i`. -/
def followsJudgment (i : T F Γ bit) (a b : T F Γ digits) : J F Γ :=
  ⟨⟨.inl (57 : Fin 65), noSorts⟩, .cons i (.cons a (.cons b .nil))⟩

/-- `gives(o, a, b, c)`, where any term can stand for the operation `o`. -/
def givesJudgment (o : T F Γ operation) (a b c : T F Γ digits) : J F Γ :=
  ⟨⟨.inl (58 : Fin 65), noSorts⟩, .cons o (.cons a (.cons b (.cons c .nil)))⟩

/-- **A statement about numbers as a judgment of the logic.** -/
def Statement.judgment : Statement (T F Γ digits) → J F Γ
  | .next a b => ⟨⟨.inl (48 : Fin 65), noSorts⟩, .cons a (.cons b .nil)⟩
  | .sum a b c => ⟨⟨.inl (49 : Fin 65), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
  | .less a b => ⟨⟨.inl (50 : Fin 65), noSorts⟩, .cons a (.cons b .nil)⟩
  | .product a b c => ⟨⟨.inl (51 : Fin 65), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
  | .power a b c => ⟨⟨.inl (52 : Fin 65), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
  | .quotient a b q r => ⟨⟨.inl (53 : Fin 65), noSorts⟩, .cons a (.cons b (.cons q (.cons r .nil)))⟩
  | .behind a b c => ⟨⟨.inl (54 : Fin 65), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
  | .residue a b m r => ⟨⟨.inl (55 : Fin 65), noSorts⟩, .cons a (.cons b (.cons m (.cons r .nil)))⟩
  | .logarithm a b => ⟨⟨.inl (56 : Fin 65), noSorts⟩, .cons a (.cons b .nil)⟩
  | .follows i a b => followsJudgment (bitTerm i) a b
  | .gives o a b c => givesJudgment o.term a b c

/-- **Digits as a term**, with the term `f l` in the place of `l`. -/
def Digits.term {L : Type} (f : L → T F Γ digits) : Digits L → T F Γ digits
  | .other l => f l
  | .zero => zeroTerm
  | .even n => evenTerm (n.term f)
  | .odd n => oddTerm (n.term f)

/-- **The number `n` as a term**, without a zero in front. -/
def numeral (n : Nat) : T F Γ digits := (Digits.number n : Digits Empty).term Empty.elim

theorem term_number {L : Type} (f : L → T F Γ digits) (n : Nat) : (Digits.number n).term f = numeral n := by
  unfold numeral
  induction n using Digits.cases_digits with
  | zero => rw [Digits.number_zero, Digits.number_zero]; rfl
  | even n positive same =>
      rw [Digits.number_even positive, Digits.number_even positive]
      exact congrArg evenTerm same
  | odd n same =>
      rw [Digits.number_odd, Digits.number_odd]
      exact congrArg oddTerm same

theorem map_term_number {L : Type} (f : L → T F Γ digits) (x : Statement Nat) :
    (x.map Digits.number).map (Digits.term f) = x.map numeral :=
  (map_map _ _ x).trans (congrArg x.map (funext (term_number f)))
end Terms

/-! ## The inferences in numbers -/

theorem logic_distinct : (logicFamilies.map (·.head.name)).Nodup := by decide +kernel

/-- The places of the sort formers of the logic. -/
def logicFormers : FormerPlaces H := .heads logic_distinct

/-- Numbers for the sorts, operations and judgments of the logic. -/
abbrev numbers : Numbers H (.ofList logicText.constructors) Judged (nothing H) :=
  provedNumbers logicFormers logicText.constructors logicText.judgments

/-- The code of an inference of the logic. -/
abbrev codeOfReading (r : Reading logicText) : InferenceCode :=
  codeProved (d := logicText) (js := logicText.judgments) (is := logicText.rules) logicFormers r

/-- The inferences of the page from `NextZero` to `GivesOddOdd` in numbers, written out. -/
def arithmeticCodes : List InferenceCode := evaluated% ((codes.drop 166).take 54)

/-- Whether six of the inferences have the codes that are written for them. -/
def arithmeticPortion (k : Nat) : Bool :=
  codedFrom codeOfReading (166 + k * 6) ((arithmeticCodes.drop (k * 6)).take 6)

kernel_checks arithmeticPortions : arithmeticPortion below 9

theorem arithmetic_coded : codedFrom codeOfReading 166 arithmeticCodes = true :=
  codedFrom_portions 6 9 (by decide +kernel) arithmeticPortions

/-- Every one of them is an inference of the logic. -/
theorem site_of_code {c : InferenceCode} (mem : c ∈ arithmeticCodes) :
    ∃ s : Site logicText, codeOfReading s.reading = c := by
  obtain ⟨k, there⟩ := List.getElem?_of_mem mem
  obtain ⟨inside, r, read, same⟩ := codedAt_iff.mp (codedFrom_iff.mp arithmetic_coded k c there)
  obtain ⟨s, rfl⟩ := site_of_reading read
  exact ⟨s, same⟩

theorem plain_codes : ∀ c ∈ arithmeticCodes, c.isPlain = true := by decide +kernel

theorem here (t : Tree) : t.substituteMany (SignatureIndexedABT.Scheme.supplied 0 []) = t :=
  SignatureIndexedABT.Term.substituteMany_ids t

section Kept
variable {V L : Type} {B : Frame (Constructor.signature Terms V)} {X : Places V} {M : Places B.Names}
  {Γ : List (Ty H V)} {D : Query Judged B → Prop}

theorem forValues_digits {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 18 []) :: fields) ↔
      ∀ a : T B Γ digits, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], digits)

theorem forValues_bit {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 21 []) :: fields) ↔
      ∀ i : T B Γ bit, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree i :: us)) fields :=
  forValues_cons ([], bit)

/-- What it says that a set keeps the 54 inferences: in every context, for all terms in the place of the unknowns. -/
theorem kept_codes_iff : (∀ c ∈ arithmeticCodes, c.KeptBy numbers X M (Recorded D)) ↔
    ∀ {Γ : List (Ty H V)} (hs : Facts Judged B Γ), ∀ c ∈ arithmeticCodes, ForValues numbers X M Γ
      (fun us => (∀ a ∈ c.premises, HasTree numbers X M D hs (instanceOf [] us 0 a.judgment)) →
        HasTree numbers X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) :=
  ⟨fun kept _ hs c mem => (keptBy_iff_plain (plain_codes c mem)).mp (kept c mem) hs,
    fun kept c mem => (keptBy_iff_plain (plain_codes c mem)).mpr fun hs => kept hs c mem⟩

/-- Write out what the 54 inferences say. The equivalence `values` says what stands in the place of an unknown number:
the tree of a term, or of a term that is spelled in digits. -/
macro "written_out" values:ident : tactic => `(tactic| (
  simp only [arithmeticCodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    true_implies, List.map_cons, List.map_nil, fieldAt, SortCode.substAll, SortCode.subst, $values:ident,
    forValues_bit, forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at *))

variable (X M) in
/-- The tree of a statement about numbers. -/
abbrev treeOf (f : L → T B Γ digits) (x : Statement (Digits L)) : Tree :=
  codeJudgment numbers X M (plain (x.map (Digits.term f)).judgment)

/-- A set that keeps the 54 inferences has everything that they derive. -/
theorem hasTree_of_derived (kept : ∀ c ∈ arithmeticCodes, c.KeptBy numbers X M (Recorded D)) (hs : Facts Judged B Γ)
    (f : L → T B Γ digits) {x : Statement (Digits L)} (derived : Derived x) :
    HasTree numbers X M D hs (treeOf X M f x) := by
  have all := kept_codes_iff.mp kept hs
  clear kept
  written_out forValues_digits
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
  | givesShifted _ _ a b => exact givesShifted _ _ _ _ ⟨a, b⟩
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
end Kept

/-! ## What is true about numbers is derived -/

section Derives
set_option smartUnfolding false
variable {V L : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)}

include X M in
/-- What the 54 inferences derive is in every set that is closed under the logic. -/
theorem holds_of_closed {D : Query Judged B → Prop} (closed : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ)
    (f : L → T B Γ digits) {x : Statement (Digits L)} (derived : Derived x) :
    D ⟨Γ, hs, (x.map (Digits.term f)).judgment⟩ := by
  have kept : ∀ c ∈ arithmeticCodes, c.KeptBy numbers X M (Recorded D) := by
    intro c mem
    obtain ⟨s, rfl⟩ := site_of_code mem
    exact (kept_iff (codeOfSite logicFormers s)).mpr fun σ θ hs premises =>
      ((pageOf logicText).closed_recorded.mpr closed).rule s σ θ hs premises fun _ none => (List.not_mem_nil none).elim
  exact (hasTree_iff _).mp (hasTree_of_derived kept hs f derived)

variable [DecidableEq V] (C : GuardedPremises.Interpretation B) {I : Instances Judged B}

include X M in
theorem derives_of_derived (hs : Facts Judged B Γ) (f : L → T B Γ digits) {x : Statement (Digits L)}
    (derived : Derived x) :
    DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (x.map (Digits.term f)).judgment⟩ := by
  refine fun D closed _ => holds_of_closed X M (((pageOf logicText).closed_logic B C D).mp ?_) hs f derived
  exact (closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr closed

include X M in
/-- **What is true about numbers, the logic derives**, in every context, under all hypotheses. -/
theorem derives_of_holds (hs : Facts Judged B Γ) {x : Statement Nat} (holds : x.Holds) :
    DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (x.map numeral).judgment⟩ := by
  rw [← map_term_number Empty.elim]
  exact derives_of_derived X M C hs _ (derived_of_holds holds)

/-- **A closed judgment is right** if it is a true statement about numbers, in digits without a zero in front. -/
def Right (j : ClosedJudgment Judged B) : Prop := ∃ x : Statement Nat, x.Holds ∧ (x.map numeral).judgment = j

include X M in
/-- So the logic derives what a machine computes right. -/
theorem derived_of_right {j : ClosedJudgment Judged B} (right : Right j) :
    DerivesWith (reconstructed logicText) B C EqualityLaw ⟨[], [], j⟩ := by
  obtain ⟨x, holds, rfl⟩ := right
  exact derives_of_holds X M C [] holds
end Derives

/-! ## Terms and digits -/

section Spelled
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

theorem evenTerm_injective : Function.Injective (evenTerm : T F Γ digits → T F Γ digits) := fun a b same => by
  cases same
  rfl

theorem oddTerm_injective : Function.Injective (oddTerm : T F Γ digits → T F Γ digits) := fun a b same => by
  cases same
  rfl

theorem zero_ne_even (a : T F Γ digits) : zeroTerm ≠ evenTerm a := fun same => by cases same

theorem zero_ne_odd (a : T F Γ digits) : zeroTerm ≠ oddTerm a := fun same => by cases same

theorem even_ne_odd (a b : T F Γ digits) : evenTerm a ≠ oddTerm b := fun same => by cases same

variable (F Γ) in
/-- A term for a number that does not begin with a digit, for example a variable. -/
structure Rest where
  term : T F Γ digits
  not_zero : term ≠ zeroTerm
  not_even : ∀ n, term ≠ evenTerm n
  not_odd : ∀ n, term ≠ oddTerm n

theorem Rest.term_injective : Function.Injective (Rest.term : Rest F Γ → T F Γ digits)
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Digits as a term, where the digits end with such a term or with `Zero`. -/
abbrev Digits.spelled : Digits (Rest F Γ) → T F Γ digits := Digits.term Rest.term

theorem spelled_injective : Function.Injective (Digits.spelled : Digits (Rest F Γ) → T F Γ digits) := by
  intro x
  induction x with
  | other l =>
      rintro (l' | _ | n | n) same
      · exact congrArg Digits.other (Rest.term_injective same)
      · exact (l.not_zero same).elim
      · exact (l.not_even _ same).elim
      · exact (l.not_odd _ same).elim
  | zero =>
      rintro (l | _ | n | n) same
      · exact (l.not_zero same.symm).elim
      · rfl
      · exact (zero_ne_even _ same).elim
      · exact (zero_ne_odd _ same).elim
  | even n inner =>
      rintro (l | _ | m | m) same
      · exact (l.not_even _ same.symm).elim
      · exact (zero_ne_even _ same.symm).elim
      · exact congrArg Digits.even (inner (evenTerm_injective same))
      · exact (even_ne_odd _ _ same).elim
  | odd n inner =>
      rintro (l | _ | m | m) same
      · exact (l.not_odd _ same.symm).elim
      · exact (zero_ne_odd _ same.symm).elim
      · exact (even_ne_odd _ _ same.symm).elim
      · exact congrArg Digits.odd (inner (oddTerm_injective same))
end Spelled

section Trees
variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)}

theorem size_even (a : T B Γ digits) :
    sizeOf ((coding numbers X M).tree a) < sizeOf ((coding numbers X M).tree (evenTerm a)) := by
  change _ < sizeOf (SignatureIndexedABT.Term.node (HeadCode.operation 62 [])
    (.cons 0 ((coding numbers X M).tree a) .nil))
  rw [SignatureIndexedABT.Term.node.sizeOf_spec, SignatureIndexedABT.Fields.cons.sizeOf_spec]
  omega

theorem size_odd (a : T B Γ digits) :
    sizeOf ((coding numbers X M).tree a) < sizeOf ((coding numbers X M).tree (oddTerm a)) := by
  change _ < sizeOf (SignatureIndexedABT.Term.node (HeadCode.operation 63 [])
    (.cons 0 ((coding numbers X M).tree a) .nil))
  rw [SignatureIndexedABT.Term.node.sizeOf_spec, SignatureIndexedABT.Fields.cons.sizeOf_spec]
  omega

include X M in
/-- **Every term for a number is spelled in digits**, up to a term that does not begin with a digit. -/
theorem exists_spelled (t : T B Γ digits) : ∃ x : Digits (Rest B Γ), x.spelled = t := by
  induction size : sizeOf ((coding numbers X M).tree t) using Nat.strong_induction_on generalizing t with
  | _ n smaller =>
    by_cases zero : t = zeroTerm
    · exact ⟨.zero, zero.symm⟩
    by_cases even : ∃ n, t = evenTerm n
    · obtain ⟨n, rfl⟩ := even
      obtain ⟨x, same⟩ := smaller _ (size ▸ size_even X M n) n rfl
      exact ⟨.even x, congrArg evenTerm same⟩
    by_cases odd : ∃ n, t = oddTerm n
    · obtain ⟨n, rfl⟩ := odd
      obtain ⟨x, same⟩ := smaller _ (size ▸ size_odd X M n) n rfl
      exact ⟨.odd x, congrArg oddTerm same⟩
    exact ⟨.other ⟨t, zero, fun n same => even ⟨n, same⟩, fun n same => odd ⟨n, same⟩⟩, rfl⟩

include X M in
theorem forall_spelled {P : T B Γ digits → Prop} : (∀ t, P t) ↔ ∀ x : Digits (Rest B Γ), P x.spelled :=
  ⟨fun all _ => all _, fun all t => (exists_spelled X M t).elim fun _ same => same ▸ all _⟩

variable {X M} in
theorem forValues_spelled {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 18 []) :: fields) ↔ ∀ a : Digits (Rest B Γ),
      ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a.spelled :: us)) fields :=
  forValues_digits.trans (forall_spelled X M)
end Trees

/-! ## Statements from their trees -/

/-- The digit that a tree shows. -/
def bitOf : Tree → Option Bool
  | .node (.operation 81 []) .nil => some false
  | .node (.operation 82 []) .nil => some true
  | _ => none

/-- The operation that a tree shows. -/
def operationOf : Tree → Option Operation
  | .node (.operation 70 []) .nil => some .add
  | .node (.operation 71 []) .nil => some .sub
  | .node (.operation 72 []) .nil => some .mul
  | .node (.operation 73 []) .nil => some .pow
  | .node (.operation 74 []) .nil => some .div
  | .node (.operation 75 []) .nil => some .mod
  | .node (.operation 76 []) .nil => some .shiftLeft
  | .node (.operation 77 []) .nil => some .shiftRight
  | .node (.operation 78 []) .nil => some .gcd
  | .node (.operation 80 []) (.cons 0 i (.cons 0 j (.cons 0 k .nil))) =>
      (bitOf i).bind fun i => (bitOf j).bind fun j => (bitOf k).map fun k => .digitwise i j k
  | _ => none

/-- The statement about numbers that a tree shows, with trees in the place of the numbers. -/
def statementOf : Tree → Option (Statement Tree)
  | .node (.judgment 48 []) (.cons 0 a (.cons 0 b .nil)) => some (.next a b)
  | .node (.judgment 49 []) (.cons 0 a (.cons 0 b (.cons 0 c .nil))) => some (.sum a b c)
  | .node (.judgment 50 []) (.cons 0 a (.cons 0 b .nil)) => some (.less a b)
  | .node (.judgment 51 []) (.cons 0 a (.cons 0 b (.cons 0 c .nil))) => some (.product a b c)
  | .node (.judgment 52 []) (.cons 0 a (.cons 0 b (.cons 0 c .nil))) => some (.power a b c)
  | .node (.judgment 53 []) (.cons 0 a (.cons 0 b (.cons 0 q (.cons 0 r .nil)))) => some (.quotient a b q r)
  | .node (.judgment 54 []) (.cons 0 a (.cons 0 b (.cons 0 c .nil))) => some (.behind a b c)
  | .node (.judgment 55 []) (.cons 0 a (.cons 0 b (.cons 0 m (.cons 0 r .nil)))) => some (.residue a b m r)
  | .node (.judgment 56 []) (.cons 0 a (.cons 0 b .nil)) => some (.logarithm a b)
  | .node (.judgment 57 []) (.cons 0 i (.cons 0 a (.cons 0 b .nil))) => (bitOf i).map fun i => .follows i a b
  | .node (.judgment 58 []) (.cons 0 o (.cons 0 a (.cons 0 b (.cons 0 c .nil)))) =>
      (operationOf o).map fun o => .gives o a b c
  | _ => none

theorem map_injective {D E : Type} [Nonempty D] {g : D → E} (injective : Function.Injective g) :
    Function.Injective (Statement.map g) := fun x y same => by
  have back := congrArg (Statement.map (Function.invFun g)) same
  rwa [map_map, map_map, (Function.leftInverse_invFun injective).comp_eq_id, map_id, map_id] at back

section Shown
variable {V L : Type} {B : Frame (Constructor.signature Terms V)} {X : Places V} {M : Places B.Names}
  {Γ : List (Ty H V)}

theorem statementOf_treeOf (f : L → T B Γ digits) (x : Statement (Digits L)) :
    statementOf (treeOf X M f x) = some (x.map fun a => (coding numbers X M).tree (a.term f)) := by
  cases x with
  | follows i => cases i <;> rfl
  | gives o =>
      cases o with
      | digitwise i j k => cases i <;> cases j <;> cases k <;> rfl
      | _ => rfl
  | _ => rfl

theorem bit_shown {i : T B Γ bit} {b : Bool} (shown : bitOf ((coding numbers X M).tree i) = some b) :
    i = bitTerm b := by
  refine (coding numbers X M).tree_injective ?_
  unfold bitOf at shown
  split at shown
  next same => rw [same, ← Option.some.inj shown]; rfl
  next same => rw [same, ← Option.some.inj shown]; rfl
  next => cases shown

instance : Nonempty (Digits L) := ⟨.zero⟩

theorem tree_spelled_injective :
    Function.Injective fun a : Digits (Rest B Γ) => (coding numbers X M).tree a.spelled :=
  (coding numbers X M).tree_injective.comp spelled_injective

theorem treeOf_injective {x y : Statement (Digits (Rest B Γ))}
    (same : treeOf X M Rest.term x = treeOf X M Rest.term y) : x = y := by
  have shown := congrArg statementOf same
  rw [statementOf_treeOf, statementOf_treeOf] at shown
  exact map_injective (tree_spelled_injective (X := X) (M := M)) (Option.some.inj shown)
end Shown

/-! ## Judgments about numbers -/

/-- Whether the place `i` belongs to one of the eleven judgments about numbers. -/
def isNumeric (i : Nat) : Bool := Nat.ble 48 i && Nat.ble i 58

theorem numeric_names : (judgmentNames.zipIdx.filter fun j => isNumeric j.2).map Prod.fst =
    ["next", "sum", "less", "product", "power", "quotient", "behind", "residue", "logarithm", "follows", "gives"] := by
  decide +kernel

section About
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- **The judgment is about numbers**: it is one of the eleven. -/
def AboutNumbers (j : J F Γ) : Prop := isNumeric (numbers.judgment j.head.index) = true

theorem about_statement (x : Statement (T F Γ digits)) : AboutNumbers x.judgment := by
  cases x <;> rfl

theorem claims_not_numeric (c : Judgments.Claim) : isNumeric (numbers.judgment (.inr c)) = false := by
  rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel

theorem AboutNumbers.place {j : J F Γ} (about : AboutNumbers j) :
    ∃ i : Fin 65, j.head.index = .inl i ∧ isNumeric i.val = true := by
  obtain ⟨⟨i | c, σ⟩, xs⟩ := j
  · exact ⟨i, rfl, about⟩
  · exact (Bool.false_ne_true ((claims_not_numeric c).symm.trans about)).elim
end About

set_option smartUnfolding false in
/-- The number of the judgment that an inference concludes, as it stands in the kernel's text. -/
theorem number_of_conclusion (r : Reading logicText) {i : Fin 65}
    (concludes : (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r).head.index =
      .inl i) :
    judgmentOf (codeLogic formers logic r).conclusion = some i.val := by
  refine (judgmentOf_code _ _ _ _).trans (congrArg some ?_)
  change (provedNumbers formers text.constructors text.judgments).judgment
    ((logic.declared.withTests (claims K)).judgment (carried logic.withSplices
      (both extends_logic (declared logicText.judgments) (claims H)) []
        (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r))).head.index = _
  revert concludes
  generalize (conclusionOf (d := logicText) (js := logicText.judgments) (is := logicText.rules) r) = j
  obtain ⟨⟨k, σ⟩, xs⟩ := j
  rintro rfl
  exact congrArg (provedNumbers formers text.constructors text.judgments).judgment
    (congrArg Sum.inl (TableMap.judgmentAt_index _ _ _))

/-- Only the 54 inferences conclude a judgment about numbers. -/
theorem numeric_conclusions : ((codes.take firstOwn).zipIdx.all fun c =>
    !(judgmentOf c.1.conclusion).any isNumeric || (Nat.ble 166 c.2 && Nat.blt c.2 220)) = true := by
  kernel_reflexivity

theorem code_of_numeric (s : Site logicText) (about : AboutNumbers ((pageOf logicText).conclusion s)) :
    codeOfReading s.reading ∈ arithmeticCodes := by
  obtain ⟨i, concludes, numeric⟩ := about.place
  have there : (codes.take firstOwn)[s.position.val]? = some (codeLogic formers logic s.reading) := by
    rw [← logic_coded.2, List.getElem?_map, reading_at (readings_found logic_coded.1) s]
    rfl
  have checked := List.all_eq_true.mp numeric_conclusions (codeLogic formers logic s.reading, s.position.val)
    (List.mem_zipIdx_iff_getElem?.mpr there)
  rw [number_of_conclusion s.reading concludes, Option.any_some, numeric, Bool.not_true, Bool.false_or,
    Bool.and_eq_true_iff] at checked
  have first : 166 ≤ s.position.val := Nat.le_of_ble_eq_true checked.1
  have last : s.position.val < 220 := Nat.blt_eq.mp checked.2
  have inside : s.position.val - 166 < arithmeticCodes.length := by
    rw [show arithmeticCodes.length = 54 by decide +kernel]
    omega
  obtain ⟨_, r, read, same⟩ := codedAt_iff.mp (codedFrom_iff.mp arithmetic_coded _ _ (List.getElem?_eq_getElem inside))
  have here : reading logicText s.position = .ok r := by
    refine Eq.trans (congrArg _ (Fin.ext ?_)) read
    exact (Nat.add_sub_of_le first).symm
  rw [reading_site s here, same]
  exact List.getElem_mem inside

/-! ## The sequents that the 54 inferences allow -/

section Allowed
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {X : Places V} {M : Places B.Names}
  {Γ : List (Ty H V)}

/-- **What may hold of a sequent**: if no hypothesis is about numbers, and the conclusion is, the 54 inferences derive
the conclusion. -/
def Allowed (q : Query Judged B) : Prop := (∀ h ∈ q.hypotheses, ¬ AboutNumbers h) →
  ∀ x : Statement (Digits (Rest B q.context)), (x.map Digits.spelled).judgment = q.conclusion → Derived x

variable {hs : Facts Judged B Γ}

theorem hasTree_allowed {t : Tree} : HasTree numbers X M Allowed hs t ↔
    ((∀ h ∈ hs, ¬ AboutNumbers h) → ∀ x : Statement (Digits (Rest B Γ)), treeOf X M Rest.term x = t → Derived x) :=
  ⟨fun has clean x same => has _ same clean x rfl, fun all _ same clean x here => all clean x
    ((congrArg (fun j => codeJudgment numbers X M (plain j)) here).trans same)⟩

theorem derived_of_allowed {x : Statement (Digits (Rest B Γ))}
    (allowed : HasTree numbers X M Allowed hs (treeOf X M Rest.term x)) (clean : ∀ h ∈ hs, ¬ AboutNumbers h) :
    Derived x :=
  hasTree_allowed.mp allowed clean x rfl

theorem allowed_of_derived {x : Statement (Digits (Rest B Γ))}
    (derived : (∀ h ∈ hs, ¬ AboutNumbers h) → Derived x) :
    HasTree numbers X M Allowed hs (treeOf X M Rest.term x) :=
  hasTree_allowed.mpr fun clean _ same => treeOf_injective same ▸ derived clean

/-- For `gives(Digitwise i j k, a, b, c)` there is something to show only if `i`, `j` and `k` are digits. -/
theorem allowed_digitwise {i j k : T B Γ bit} {a b c : Digits (Rest B Γ)}
    (derived : (∀ h ∈ hs, ¬ AboutNumbers h) → ∀ i' j' k', i = bitTerm i' → j = bitTerm j' → k = bitTerm k' →
      Derived (.gives (.digitwise i' j' k') a b c)) :
    HasTree numbers X M Allowed hs (codeJudgment numbers X M
      (plain (givesJudgment (digitwiseTerm i j k) a.spelled b.spelled c.spelled))) := by
  refine hasTree_allowed.mpr fun clean x same => ?_
  have read := (statementOf_treeOf (X := X) (M := M) Rest.term x).symm.trans (congrArg statementOf same)
  obtain ⟨o, shown, made⟩ := Option.map_eq_some_iff.mp read.symm
  obtain ⟨i', first, shown⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨j', second, shown⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨k', third, rfl⟩ := Option.map_eq_some_iff.mp shown
  obtain rfl : Statement.gives (.digitwise i' j' k') a b c = x :=
    map_injective (tree_spelled_injective (X := X) (M := M)) made
  exact derived clean i' j' k' (bit_shown first) (bit_shown second) (bit_shown third)

theorem bitTerm_injective : Function.Injective (bitTerm : Bool → T B Γ bit)
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, same => nomatch same
  | true, false, same => nomatch same

-- The 54 inferences are proved in one term.
set_option maxHeartbeats 400000 in
open Derived in
/-- **The 54 inferences keep these sequents.** -/
theorem allowed_kept : ∀ c ∈ arithmeticCodes, c.KeptBy numbers X M (Recorded Allowed) := by
  refine kept_codes_iff.mpr fun {Γ} hs => ?_
  written_out forValues_spelled
  have told {x : Statement (Digits (Rest B Γ))} := derived_of_allowed (X := X) (M := M) (hs := hs) (x := x)
  have tells {x : Statement (Digits (Rest B Γ))} := allowed_of_derived (X := X) (M := M) (hs := hs) (x := x)
  exact ⟨tells fun _ => nextZero,
    fun n => tells fun _ => @nextEven _ n,
    fun n m p => tells fun clean => @nextOdd _ n m (told p clean),
    fun b => tells fun _ => @zeroSum _ b,
    fun a => tells fun _ => @sumZero _ a,
    fun a b c p => tells fun clean => @sumEvenEven _ a b c (told p clean),
    fun a b c p => tells fun clean => @sumEvenOdd _ a b c (told p clean),
    fun a b c p => tells fun clean => @sumOddEven _ a b c (told p clean),
    fun a b c d p => tells fun clean => @sumOddOdd _ a b c d (told p.1 clean) (told p.2 clean),
    fun a b c d p => tells fun clean => @less _ a b c d (told p.1 clean) (told p.2 clean),
    fun b => tells fun _ => @zeroProduct _ b,
    fun a => tells fun _ => @productZero _ a,
    fun a b c p => tells fun clean => @evenProduct _ a b c (told p clean),
    fun a b c d p => tells fun clean => @oddProduct _ a b c d (told p.1 clean) (told p.2 clean),
    fun a => tells fun _ => @powerZero _ a,
    fun a b c d p => tells fun clean => @powerEven _ a b c d (told p.1 clean) (told p.2 clean),
    fun a b c d e p => tells fun clean =>
      @powerOdd _ a b c d e (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    fun a b q r c p => tells fun clean =>
      @quotient _ a b q r c (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    fun a => tells fun _ => @quotientZero _ a,
    fun a => tells fun _ => @behindNone _ a,
    fun b => tells fun _ => @behindAll _ b,
    fun a b c d p => tells fun clean => @behindEven _ a b c d (told p.1 clean) (told p.2 clean),
    fun a b c d p => tells fun clean => @behindOdd _ a b c d (told p.1 clean) (told p.2 clean),
    fun a m q r p => tells fun clean => @residueZero _ a m q r (told p clean),
    fun a b m s c q r p => tells fun clean =>
      @residueEven _ a b m s c q r (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    fun a b m s c d q r p => tells fun clean =>
      @residueOdd _ a b m s c d q r (told p.1 clean) (told p.2.1 clean) (told p.2.2.1 clean) (told p.2.2.2 clean),
    fun a b c p => tells fun clean => @givesSum _ a b c (told p clean),
    fun a b c p => tells fun clean => @givesDifference _ a b c (told p clean),
    fun a b p => tells fun clean => @givesNothing _ a b (told p clean),
    fun a b c p => tells fun clean => @givesProduct _ a b c (told p clean),
    fun a b c p => tells fun clean => @givesPower _ a b c (told p clean),
    fun a b q r p => tells fun clean => @givesQuotient _ a b q r (told p clean),
    fun a b q r p => tells fun clean => @givesRemainder _ a b q r (told p clean),
    fun b => tells fun _ => @givesShiftedZero _ b,
    fun a b c d p => tells fun clean => @givesShifted _ a b c d (told p.1 clean) (told p.2 clean),
    fun a b c p => tells fun clean => @givesBehind _ a b c (told p clean),
    fun b => tells fun _ => @givesDivisor _ b,
    fun a b c q r p => tells fun clean =>
      @givesSmaller _ a b c q r (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    tells fun _ => logarithmZero,
    tells fun _ => logarithmOne,
    fun a b c p => tells fun clean =>
      @logarithmEven _ a b c (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    fun a b c p => tells fun clean =>
      @logarithmOdd _ a b c (told p.1 clean) (told p.2.1 clean) (told p.2.2 clean),
    fun n => tells fun _ => @followsOn _ n,
    tells fun _ => followsZero,
    fun n => tells fun _ => @followsEven _ n,
    fun n => tells fun _ => @followsOdd _ n,
    fun j k b => allowed_digitwise (i := bitTerm true) (j := j) (k := k) (a := .zero) (b := b) (c := b)
      fun _ _ _ _ same _ _ => by obtain rfl := bitTerm_injective same; exact givesSecond,
    fun j k b => allowed_digitwise (i := bitTerm false) (j := j) (k := k) (a := .zero) (b := b) (c := .zero)
      fun _ _ _ _ same _ _ => by obtain rfl := bitTerm_injective same; exact givesNoSecond,
    fun i k a => allowed_digitwise (i := i) (j := bitTerm true) (k := k) (a := a) (b := .zero) (c := a)
      fun _ _ _ _ _ same _ => by obtain rfl := bitTerm_injective same; exact givesFirst,
    fun i k a => allowed_digitwise (i := i) (j := bitTerm false) (k := k) (a := a) (b := .zero) (c := .zero)
      fun _ _ _ _ _ same _ => by obtain rfl := bitTerm_injective same; exact givesNoFirst,
    fun i j k a b c d p => allowed_digitwise (i := i) (j := j) (k := k) (a := .even a) (b := .even b) (c := d)
      fun clean i' j' k' first second third => by
        subst first second third
        exact @givesEvenEven _ i' j' k' a b c d (told p.1 clean) (told p.2 clean),
    fun i j k a b c d p => allowed_digitwise (i := i) (j := j) (k := k) (a := .even a) (b := .odd b) (c := d)
      fun clean i' j' k' first second third => by
        subst first second third
        exact @givesEvenOdd _ i' j' k' a b c d (told p.1 clean) (told p.2 clean),
    fun i j k a b c d p => allowed_digitwise (i := i) (j := j) (k := k) (a := .odd a) (b := .even b) (c := d)
      fun clean i' j' k' first second third => by
        subst first second third
        exact @givesOddEven _ i' j' k' a b c d (told p.1 clean) (told p.2 clean),
    fun i j k a b c d p => allowed_digitwise (i := i) (j := j) (k := k) (a := .odd a) (b := .odd b) (c := d)
      fun clean i' j' k' first second third => by
        subst first second third
        exact @givesOddOdd _ i' j' k' a b c d (told p.1 clean) (told p.2 clean)⟩
end Allowed

section Closed
variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)

include X M in
/-- **So the logic derives no other sequents.** -/
theorem allowed_closed : (pageOf logicText).Closed B Allowed := by
  refine (pageOf logicText).closed_recorded.mp ⟨fun mem clean x same => ?_, fun s Ω σ θ hs premises _ => ?_⟩
  · exact (clean _ (List.mem_map_of_mem mem) ((congrArg AboutNumbers same).mp (about_statement _))).elim
  · by_cases about : AboutNumbers ((pageOf logicText).conclusion s)
    · exact (kept_iff (codeOfSite logicFormers s)).mp
        (allowed_kept (X := X) (M := M) _ (code_of_numeric s about)) σ θ hs premises
    · intro clean x same
      exact (about ((congrArg AboutNumbers same).mp (about_statement _))).elim
end Closed

/-! ## What the logic derives about numbers -/

section Equivalence
set_option smartUnfolding false
variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)} [DecidableEq V] (C : GuardedPremises.Interpretation B)

include X M in
/-- **What the logic derives about numbers.** Under hypotheses that are not about numbers it derives a judgment about
them exactly if the 54 inferences do. There may be further inferences `I`, if they conclude nothing about numbers. The
numbers may be any terms. -/
theorem derives_iff {I : Instances Judged B} (quiet : ∀ ps q, I ps q → ¬ AboutNumbers q.conclusion)
    {hs : Facts Judged B Γ} (clean : ∀ h ∈ hs, ¬ AboutNumbers h) (x : Statement (Digits (Rest B Γ))) :
    DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (x.map Digits.spelled).judgment⟩ ↔ Derived x := by
  refine ⟨fun derived => ?_, derives_of_derived X M C hs _⟩
  refine derived Allowed ?_ ?_ clean x rfl
  · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
      (((pageOf logicText).closed_logic B C _).mpr (allowed_closed X M))
  · intro ps q rule _ _ x same
    exact (quiet ps q rule ((congrArg AboutNumbers same).mp (about_statement _))).elim

omit [DecidableEq V] in
/-- The laws of equality conclude nothing about numbers, and neither do lines that are not about numbers. -/
theorem quiet_lines {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → ¬ AboutNumbers j) :
    ∀ ps q, (EqualityLaw ⊔ Lines A) ps q → ¬ AboutNumbers q.conclusion := by
  rintro ps q (law | ⟨_, line⟩) about
  · obtain ⟨i, here, _⟩ := about.place
    cases law <;> cases here
  · exact lines _ line about

/-- **The logic derives the judgment `j`** from the lines `A` under the hypotheses `hs`. -/
abbrev Derives (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ) (j : J B Γ) : Prop :=
  DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩
end Equivalence

/-! ## Terms that write numbers -/

section Written
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- **The term writes the number `n`**, perhaps with zeros in front. -/
inductive Written : T F Γ digits → Nat → Prop
  | zero : Written zeroTerm 0
  | even {t n} : Written t n → Written (evenTerm t) (2 * n)
  | odd {t n} : Written t n → Written (oddTerm t) (2 * n + 1)

theorem written_spelled {x : Digits (Rest F Γ)} {n : Nat} : Written x.spelled n ↔ x.Writes n := by
  constructor
  · generalize here : x.spelled = t
    intro written
    induction written generalizing x with
    | zero =>
        obtain rfl : x = .zero := spelled_injective here
        exact .zero
    | even _ writes =>
        rcases x with l | _ | y | y
        · exact (l.not_even _ here).elim
        · exact (zero_ne_even _ here).elim
        · exact (writes (evenTerm_injective here)).even
        · exact (even_ne_odd _ _ here.symm).elim
    | odd _ writes =>
        rcases x with l | _ | y | y
        · exact (l.not_odd _ here).elim
        · exact (zero_ne_odd _ here).elim
        · exact (even_ne_odd _ _ here).elim
        · exact (writes (oddTerm_injective here)).odd
  · intro writes
    induction writes with
    | zero => exact .zero
    | even _ written => exact written.even
    | odd _ written => exact written.odd

theorem written_numeral (n : Nat) : Written (numeral n : T F Γ digits) n :=
  term_number Rest.term n ▸ written_spelled.mpr (Digits.writes_number n)

theorem numeral_injective : Function.Injective (numeral : Nat → T F Γ digits) := fun m n same => by
  rw [← term_number Rest.term, ← term_number Rest.term] at same
  exact Digits.number_injective (spelled_injective same)

/-- `Even Zero` writes 0, but no number has this term. -/
theorem even_zero_term : Written (evenTerm zeroTerm : T F Γ digits) 0 ∧
    ∀ n, numeral n ≠ (evenTerm zeroTerm : T F Γ digits) := by
  refine ⟨.even .zero, fun n same => ?_⟩
  rw [← term_number Rest.term] at same
  exact even_zero.2 n (spelled_injective same)
end Written

theorem answered_map {D E : Type} {W : E → Nat → Prop} {g : D → E} {x : Statement D} :
    (x.map g).Answered W ↔ x.Answered fun d => W (g d) := by
  cases x <;> exact Iff.rfl

theorem exists_map {D E : Type} {g : D → E} (onto : Function.Surjective g) (x : Statement E) :
    ∃ y : Statement D, y.map g = x :=
  ⟨x.map (Function.surjInv onto), by
    rw [map_map, (Function.rightInverse_surjInv onto).comp_eq_id, map_id]⟩

/-! ## What the logic derives about given numbers

Below, no line and no hypothesis is about numbers. -/

section Numbers
set_option smartUnfolding false
variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)} [DecidableEq V] (C : GuardedPremises.Interpretation B) {A : ClosedJudgment Judged B → Prop}
  {hs : Facts Judged B Γ} (lines : ∀ j, A j → ¬ AboutNumbers j) (clean : ∀ h ∈ hs, ¬ AboutNumbers h)
include X M lines clean

/-- **The logic derives a statement about numbers exactly if it is true.** -/
theorem derives_iff_holds (x : Statement Nat) : Derives C A hs (x.map numeral).judgment ↔ x.Holds := by
  rw [← map_term_number Rest.term]
  exact (derives_iff X M C (quiet_lines lines) clean _).trans (derived_iff_holds x)

/-- **The last term of what the logic derives writes the right number**, if the other terms write numbers. So where
there is no such number, nothing is derived for any last term. -/
theorem answered_of_derives {x : Statement (T B Γ digits)} (derives : Derives C A hs x.judgment) :
    x.Answered Written := by
  obtain ⟨y, rfl⟩ := exists_map (exists_spelled X M) x
  have answered := answered_of_derived ((derives_iff X M C (quiet_lines lines) clean y).mp derives)
  refine answered_map.mpr ?_
  rwa [show (fun d : Digits (Rest B Γ) => Written d.spelled) = Digits.Writes from
    funext fun _ => funext fun _ => propext written_spelled]

/-- Where the inferences derive a judgment for exactly one last term, the logic does. -/
theorem one_answer {x : T B Γ digits → Statement (T B Γ digits)} {y : Digits (Rest B Γ) → Statement (Digits (Rest B Γ))}
    (same : ∀ c, (y c).map Digits.spelled = x c.spelled) {k : Nat} (one : ∀ c, Derived (y c) ↔ c = Digits.number k)
    (c : T B Γ digits) : Derives C A hs (x c).judgment ↔ c = numeral k := by
  obtain ⟨c, rfl⟩ := exists_spelled X M c
  rw [← same, ← term_number Rest.term]
  exact ((derives_iff X M C (quiet_lines lines) clean _).trans (one c)).trans spelled_injective.eq_iff.symm

theorem derives_next_iff (m : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.next (numeral m) c).judgment ↔ c = numeral (m + 1) :=
  one_answer X M C lines clean (x := .next (numeral m)) (fun _ => by simp only [Statement.map, term_number])
    (next_iff m) c

theorem derives_sum_iff (m n : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.sum (numeral m) (numeral n) c).judgment ↔ c = numeral (m + n) :=
  one_answer X M C lines clean (x := .sum (numeral m) (numeral n)) (fun _ => by simp only [Statement.map, term_number])
    (sum_iff m n) c

/-- For a product by 0 there is a second term, so this case is left out (`derives_product_by_zero`). -/
theorem derives_product_iff {m n : Nat} (either : n ≠ 0 ∨ m = 0) (c : T B Γ digits) :
    Derives C A hs (Statement.product (numeral m) (numeral n) c).judgment ↔ c = numeral (m * n) :=
  one_answer X M C lines clean (x := .product (numeral m) (numeral n))
    (fun _ => by simp only [Statement.map, term_number]) (product_iff either) c

theorem derives_power_iff (m n : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.power (numeral m) (numeral n) c).judgment ↔ c = numeral (m ^ n) :=
  one_answer X M C lines clean (x := .power (numeral m) (numeral n))
    (fun _ => by simp only [Statement.map, term_number]) (power_iff m n) c

theorem derives_behind_iff (m n : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.behind (numeral m) (numeral n) c).judgment ↔ c = numeral (m / 2 ^ n) :=
  one_answer X M C lines clean (x := .behind (numeral m) (numeral n))
    (fun _ => by simp only [Statement.map, term_number]) (behind_iff m n) c

theorem derives_logarithm_iff (m : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.logarithm (numeral m) c).judgment ↔ c = numeral m.log2 :=
  one_answer X M C lines clean (x := .logarithm (numeral m)) (fun _ => by simp only [Statement.map, term_number])
    (logarithm_iff m) c

theorem derives_follows_iff (i : Bool) (m : Nat) (c : T B Γ digits) :
    Derives C A hs (Statement.follows i (numeral m) c).judgment ↔ c = numeral (2 * m + i.toNat) :=
  one_answer X M C lines clean (x := .follows i (numeral m)) (fun _ => by simp only [Statement.map, term_number])
    (follows_iff i m) c

/-- For the operations of Lean's library that never give a second term: addition, powers, the shift to the right and
those that go digit by digit, and products that are not by 0. -/
theorem derives_gives_iff {o : Operation} {m n : Nat} (which : o.single = true ∨ o = .mul ∧ (n ≠ 0 ∨ m = 0))
    (c : T B Γ digits) :
    Derives C A hs (Statement.gives o (numeral m) (numeral n) c).judgment ↔ c = numeral (o.apply m n) :=
  one_answer X M C lines clean (x := .gives o (numeral m) (numeral n))
    (fun _ => by simp only [Statement.map, term_number]) (gives_iff which) c

/-- **A second answer**: 1 · 0 = 0 is also derived with `Even Zero` for the product. -/
theorem derives_product_by_zero :
    Derives C A hs (Statement.product (numeral 1) (numeral 0) (evenTerm zeroTerm)).judgment := by
  have derives := (derives_iff X M C (quiet_lines lines) clean _).mpr (product_by_zero (L := Rest B Γ))
  simp only [Statement.map, term_number] at derives
  exact derives

/-- 5 + 3 = 8. -/
example : Derives C A hs (Statement.sum (numeral 5) (numeral 3) (numeral 8)).judgment :=
  (derives_sum_iff X M C lines clean 5 3 _).mpr rfl

/-- 5 + 3 is not 12, which differs from 8 in one digit. -/
example : ¬ Derives C A hs (Statement.sum (numeral 5) (numeral 3) (numeral 12)).judgment := fun derives =>
  absurd (numeral_injective ((derives_sum_iff X M C lines clean 5 3 _).mp derives)) (by decide)
end Numbers

/-! ## What the kernel is told and what it assumes

A file tells the kernel the names of its declarations and some hints. The kernel asks its questions under level
parameters and variables. None of this is about numbers, and no inference of the kernel's page has a premise with a
hypothesis about numbers. So the conditions above are met by every question of the page.

The page of the kernel has the inferences of the logic and its own. Behind them the text says what the judgments of the
kernel mean, and one of these inferences has such a hypothesis (`numbers_assumed`). -/

/-- **The page with some of its inferences.** -/
abbrev partOf (places : List Nat) : ParametricDecode.Declarations K := withRules text (part text.rules places)

/-- The places of the inferences on the kernel's page: those of the logic, and its own. -/
abbrev kernelPlaces : List Nat := List.range firstFact

theorem kernel_inside : ∀ i ∈ kernelPlaces, i < text.rules.length := by
  have small : Nat.ble firstFact text.rules.length = true := by kernel_reflexivity
  exact fun i mem => (List.mem_range.mp mem).trans_le (Nat.ble_eq.mp small)

/-- The entries at the first places are the beginning of a list. -/
theorem part_range {A : Type} (xs : List A) (n : Nat) : part xs (List.range n) = xs.take n := by
  induction n with
  | zero => rfl
  | succ n same =>
      rw [List.range_succ, List.take_add_one, ← same, part, List.filterMap_append]
      cases here : xs[n]? <;> simp [part, here]

/-- The judgments that a file tells, and those that stand in the context of its questions, are not about numbers. -/
theorem told_not_numeric : (["issued", "height", "suggested", "serves", "compares", "equates", "loops", "chooses",
    "sample", "witness", "parameter", "declared"].all fun name =>
      (judgmentNames.idxOf? name).any fun i => !isNumeric i) = true := by decide +kernel

/-- **No inference of the kernel's page assumes a judgment about numbers.** -/
theorem numbers_not_assumed : ∀ c ∈ part codes kernelPlaces, c.assumesNo isNumeric = true := by
  rw [part_range]
  exact List.all_eq_true.mp (by kernel_reflexivity)

/-- **In the whole text one inference does.** It says what `numbers(h, Z, C, S, D)` means: `S` takes the literal of `n`
to the literal of `m` for all `n` and `m` with `next(n, m)`. -/
theorem numbers_assumed : ((names.zip codes).filter fun c => !c.2.assumesNo isNumeric).map Prod.fst =
    ["DefNumbers"] := by kernel_reflexivity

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

end Arithmetic

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
