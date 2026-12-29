module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticLines
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundInstances
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PowerBounds
import all Init.Data.Repr

/-!
# Admissibility of the original power and shift rules

For an application of an original rule, recover the predecessor or subtraction from
its sixth premise. The arithmetic of the page supplies the two additional
obligations in the same context and under the same hypotheses. This is a construction
of proofs of existence. A search procedure need not materialize the result of a
power to compare it with zero or one.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open ParametricSource (objects)
open CodedDerivations
open Arithmetic (Digits Operation partOf kernelPlaces kernel_inside)
open Arithmetic.Kernel

abbrev questions := JudgmentsWithProofs.table (declared text.judgments) (claims K)

namespace Kind

def op : Kind → Operation
  | .power => .pow
  | .shift => .shiftLeft

def test : Kind → PremiseCode
  | .power => ⟨[], [], .node (.inl (.judgment Arithmetic.Label.previous [])) (.cons 0 (arg 11) (.cons 0 (arg 12) .nil))⟩
  | .shift => ⟨[], [], .node (.inl (.judgment Arithmetic.Label.difference []))
      (.cons 0 (arg 11) (.cons 0 (arg 3) (.cons 0 (arg 13) .nil)))⟩

theorem test_present (k : Kind) : k.raw.premises[5]? = some k.test := by
  cases k <;> kernel_reflexivity

def question (vs : List Tree) : Kind → Arithmetic.Question Tree
  | .power => .previous (value vs 11) (value vs 12)
  | .shift => .difference (value vs 11) (value vs 3) (value vs 13)

set_option smartUnfolding true in
theorem test_instance (k : Kind) (vs : List Tree) :
    instanceOf [] vs 0 k.test.judgment = tree bitTree (k.question vs) := by
  cases k <;> simp only [instanceOf, test, arg, fill, fillFields, children, Nat.reduceAdd,
    Arithmetic.here] <;> rfl

theorem question_read (k : Kind) (vs : List Tree) :
    questionOf (tree bitTree (k.question vs)) = some (k.question vs) := by cases k <;> rfl

def input (vs : List Tree) (i : Nat) := digitsOf (value vs i)

/-- The input spellings for which the source rule can be used constructively.
The base of a shift can have leading zeros if it is positive. -/
structure Inputs (k : Kind) (vs : List Tree) : Prop where
  base : ∃ a, (input vs 11).Writes a
  exponent : ∃ n, (input vs k.exponent).Writes n
  power : k = .power → input vs 3 = .zero ∨ input vs 3 = .odd .zero
  shift : k = .shift → input vs 11 = .zero ∨ 0 < (input vs 11).value (fun _ => 0)

theorem canonical {k : Kind} {vs : List Tree} {a n m : Nat}
    (base : value vs 11 = written (Digits.number a))
    (exp : value vs k.exponent = written (Digits.number n))
    (bound : value vs 3 = written (Digits.number m)) (small : k = .power → m ≤ 1) :
    k.Inputs vs where
  base := ⟨a, by rw [input, base, digitsOf_written_number]; exact Digits.writes_number _⟩
  exponent := ⟨n, by rw [input, exp, digitsOf_written_number]; exact Digits.writes_number _⟩
  power hp := by
    rw [input, bound, digitsOf_written_number]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (small hp) with h | h
    · exact .inl (h ▸ Digits.number_zero)
    · exact .inr (h ▸ Arithmetic.number_one)
  shift _ := by
    rw [input, base, digitsOf_written_number, Digits.value_number]
    rcases Nat.eq_zero_or_pos a with h | h
    · exact .inl (h ▸ Digits.number_zero)
    · exact .inr h

/-- Synthesize the arithmetic premises from what the original rule actually asks. -/
theorem witnesses {k : Kind} {vs : List Tree} (args : k.Inputs vs)
    (test_ok : Fine (instanceOf [] vs 0 k.test.judgment)) :
    (∃ m, (input vs 3).Writes m) ∧
      Arithmetic.PowerBounds.Bounded k.op (input vs 11) (input vs k.exponent) (input vs 3) := by
  rw [test_instance, Fine, question_read] at test_ok
  obtain ⟨a, base⟩ := args.base
  obtain ⟨n, exp⟩ := args.exponent
  cases k with
  | power =>
    have small := args.power rfl
    refine ⟨?_, Arithmetic.PowerBounds.power base exp (k := input vs 12) test_ok small⟩
    rcases small with small | small
    · rw [small]; exact ⟨0, .zero⟩
    · rw [small]; exact ⟨1, .odd .zero⟩
  | shift =>
    have diff : Arithmetic.Derived (.sum (input vs 13) (input vs 3) (input vs 11)) := test_ok.1
    have regular := args.shift rfl
    rw [base.value_eq] at regular
    exact ⟨Arithmetic.PowerBounds.written_bound base diff, Arithmetic.PowerBounds.shift base exp regular diff⟩

end Kind

/-! ## Locating the two inferences in a model of the kernel page -/

def positions : List Nat := [Kind.power.place, Kind.shift.place]

theorem within : ∀ i ∈ positions, i ∈ kernelPlaces := by
  intro i hi
  change i ∈ List.range firstFact
  rcases List.mem_cons.mp hi with rfl | hi
  · exact List.mem_range.mpr Kind.power.beforeFacts
  · obtain rfl := List.mem_singleton.mp hi
    exact List.mem_range.mpr Kind.shift.beforeFacts

theorem inside : ∀ i ∈ positions, i < text.rules.length :=
  fun i mem => kernel_inside i (within i mem)

theorem fits_pair : fits (partOf positions) = true := by kernel_reflexivity

abbrev selectRules {S : Sorts} (t : ParametricDecode.Declarations S) (ps : List Nat) :=
  withRules t (part t.rules ps)

/-- Closure under a family entails closure under any selection whose tests
are expressible by the judgment presentation. -/
theorem closed_part {S : Sorts} {t : ParametricDecode.Declarations S}
    {V : Type} [DecidableEq V] {B : Frame (objects t V)} {C : GuardedPremises.Interpretation B}
    (read : (readings t).isOk = true) {places selected : List Nat}
    (valid : ∀ i ∈ places, i < t.rules.length) (included : ∀ i ∈ selected, i ∈ places)
    (fit : fits (selectRules t selected) = true) {D : Query (ParametricSource.relations t) B → Prop}
    (closed : ClosedOf (reconstructed (selectRules t places)) B C (fun _ _ => True) D) :
    (pageOf (selectRules t selected)).Closed B D := by
  have index : ∀ i ∈ selected, i < t.rules.length := fun i m => valid i (included i m)
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_part read valid) B C D).mp closed
  refine ((pageOf (selectRules t selected)).closed_logic B C D).mp
    ((closedOf_split (inferences (selectRules t selected)) C (ofClaims_of_fits (d := selectRules t selected) fit) D).mpr
      ((closed_iff_readings (readings_part read index) B C D).mpr ⟨assumed, fun r mem => ?_⟩))
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, here, found⟩ := List.mem_filterMap.mp there
  exact holds _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, included i here, found⟩))

section
variable {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)}
  {X : Places V} {M : Places B.Names} {C : GuardedPremises.Interpretation B}
  {told : Query questions B → Prop} {hs : Facts questions B Γ}

theorem pair_closed : (pageOf (partOf positions)).Closed B (Answers (partOf kernelPlaces) C told) :=
  closed_part text_coded.1 kernel_inside within fits_pair
    (derivesWith_closed (reconstructed (partOf kernelPlaces)) B C _).1

theorem placed (k : Kind) : k.witnessed ∈ (found (partOf positions)).map
    (codeProved (d := partOf positions) (js := text.judgments) (is := (partOf positions).rules) formers) := by
  have eq : (found (partOf positions)).map
      (codeProved (d := partOf positions) (js := text.judgments) (is := (partOf positions).rules) formers) =
        part codes positions := codes_part text_coded.1 inside formers text_coded.2
  rw [eq]
  exact List.mem_filterMap.mpr ⟨k.place, by cases k <;> simp [positions], k.at_place⟩

theorem kept (k : Kind) :
    k.witnessed.KeptBy numbers X M (Recorded (Answers (partOf kernelPlaces) C told)) := by
  exact ((closed_text_iff (d := partOf positions) (F := formers) (X := X) (M := M)
    (readings_found (accepted_part text_coded.1 inside))).mp (pair_closed (C := C) (told := told))).2 _ (placed k)

omit [DecidableEq V] in
theorem spell_input (f : Tree → T B Γ digits) {t : Tree} {n : Nat} (w : (digitsOf t).Writes n) :
    (coding numbers X M).tree (spell f (digitsOf t)) = t := by
  suffices ∀ {d : Digits Tree} {i}, d.Writes i →
      (coding numbers X M).tree (spell f d) = written d from
    (this w).trans (written_digitsOf t)
  intro d i h
  induction h with
  | zero => rfl
  | even _ ih => exact congrArg (fun x => SignatureIndexedABT.Term.node _ (.cons 0 x .nil)) ih
  | odd _ ih => exact congrArg (fun x => SignatureIndexedABT.Term.node _ (.cons 0 x .nil)) ih

/-- A raw application of either rule gives the same answer on the witnessed page.
The inputs alone are constrained. The predecessor and difference are recovered
from the actual premises of the application. -/
theorem admit_bound (k : Kind) (us : List (Value B Γ))
    (fields : valueFields numbers X us = k.raw.unknowns.map (fieldAt []))
    (args : k.Inputs (valueTrees numbers X M us))
    (quiet : ∀ q, told q → isArithmetic (numberOf q.conclusion) = false)
    (clean : ∀ h ∈ hs, isArithmetic (numberOf h) = false)
    (old : ∀ a ∈ k.raw.premises, Has numbers X M (Answers (partOf kernelPlaces) C told) hs
      (instanceOf [] (valueTrees numbers X M us) 0 a.judgment)) :
    HasTree numbers X M (Answers (partOf kernelPlaces) C told) hs
      (instanceOf [] (valueTrees numbers X M us) 0 k.raw.conclusion) := by
  let vs := valueTrees numbers X M us
  have test := old _ (List.mem_of_getElem? k.test_present)
  have fine : Fine (instanceOf [] vs 0 k.test.judgment) := by
    have states := arithmetic_of_question (k.question_read vs)
    rw [← k.test_instance] at states
    cases given : statedBy (instanceOf [] vs 0 k.test.judgment) with
    | none => rw [given] at states; cases states
    | some i =>
      rw [given, Option.any_some] at states
      exact fine_of_answers kernel_inside states (unsaid_of_other states quiet clean) given test
  obtain ⟨⟨_, bound⟩, p, d, gives, _, sum⟩ := Kind.witnesses args fine
  obtain ⟨_, base⟩ := args.base
  obtain ⟨_, exp⟩ := args.exponent
  let f : Tree → T B Γ digits := fun _ => zeroTerm
  let digit (v : Digits Tree) : Value B Γ := ⟨([], digits), spell f v⟩
  have closed := closed_answers (B := B) (C := C) (told := told) kernel_inside Examples.kernel_arithmetic
  refine k.extend (kept k) hs us fields (digit p) (digit d) rfl rfl
    (fun a mem => (old a mem).hasTree) ?_ ?_
  · have step := (has_of_derived (X := X) (M := M) closed hs f gives).hasTree
    have shape : treeOf X M f (.logic (.gives k.op (Kind.input vs 11) (Kind.input vs k.exponent) p)) =
        k.resultTree vs ((coding numbers X M).tree (spell f p)) := by
      change said Arithmetic.Label.gives [operationTree _ k.op, _, _, _] = _
      simp only [Kind.input, vs, spell_input (X := X) (M := M) f base, spell_input (X := X) (M := M) f exp]
      cases k <;> rfl
    rw [← shape]
    exact step
  · have step := (has_of_derived (X := X) (M := M) closed hs f sum).hasTree
    have shape : treeOf X M f (.logic (.sum (Kind.input vs 3) d p)) =
        Kind.sumTree vs ((coding numbers X M).tree (spell f d)) ((coding numbers X M).tree (spell f p)) := by
      change said Arithmetic.Label.sum [_, _, _] = _
      simp only [Kind.input, vs, spell_input (X := X) (M := M) f bound]
      rfl
    rw [← shape]
    exact step

end

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundEvidence
