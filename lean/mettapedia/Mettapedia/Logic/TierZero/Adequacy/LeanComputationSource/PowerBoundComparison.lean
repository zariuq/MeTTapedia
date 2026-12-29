module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PowerBoundReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DecisionReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderDischarge
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueWords

/-!
# Comparing a lower bound with the result of an arithmetic application

The two literal conversions share the result supplied by the
arithmetic proof. Two typed applications and transitivity then
recover the comparison at the original expressions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (expr head convert)
open NumericReading (numeralsAt numeralAt computesAt appliedAt)
open RelationReading (test)
open Ordinary (From)
open AppliedFamily (appAt field)
open Elimination (under)
open ContainerInstance (substitute)

namespace Arithmetic.PowerBounds

noncomputable section

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

section
variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {op : Operation} {j n m : T B Γ digits}

variable {h : T B Γ head} {f g N Z S R yes no : T B Γ expr}

/-- The issued arithmetic and comparison methods yield the authored
`Computes` and `IsAtMost` conversions sharing one literal. -/
theorem at_most (witness : Response A hs op j n m)
    (family : From A ⟨Γ, hs, numeralsAt noSorts h N Z S⟩)
    (method : From A ⟨Γ, hs, computesAt noSorts h op.term f⟩)
    (test_le : From A ⟨Γ, hs, computesAt noSorts h (test .atMost R yes no) g⟩) :
    ∃ p, From A ⟨Γ, hs, convert (appliedAt noSorts h f j n) (numeralAt noSorts h p) N⟩ ∧
      From A ⟨Γ, hs, convert (appliedAt noSorts h g m p) yes R⟩ := by
  obtain ⟨p, d, gives, diff⟩ := witness
  exact ⟨p, NumericReading.conversion family method gives, DecisionReading.at_most (d := d) test_le diff⟩

private theorem applied {f g x y U R : T B Γ expr}
    (fn : From A ⟨Γ, hs, convert f g (field U (under R))⟩)
    (arg : From A ⟨Γ, hs, convert x y U⟩) :
    From A ⟨Γ, hs, convert (appAt noSorts f x) (appAt noSorts g y) R⟩ := by
  have step := ApplicationJudgment.derive (pageOf logicText).derivesBy_closed fn arg
  rwa [show substitute (under R) x = R from
    inst_weaken (S := ParametricSource.ParameterTerms Terms B) R x] at step

/-- A function taking two arguments of type N with constant result type R. -/
abbrev binary (N R : T B Γ expr) := field N (under (field N (under R)))

/-- Compose both readings in the source logic, including conversions of
the bound and the two operands. The method equations and the types of
the two functions are separate premises. -/
theorem compare_terms {a x y : T B Γ expr}
    (witness : Response A hs op j n m)
    (family : From A ⟨Γ, hs, numeralsAt noSorts h N Z S⟩)
    (method : From A ⟨Γ, hs, computesAt noSorts h op.term f⟩)
    (test_le : From A ⟨Γ, hs, computesAt noSorts h (test .atMost R yes no) g⟩)
    (fn : From A ⟨Γ, hs, convert f f (binary N N)⟩)
    (cmp : From A ⟨Γ, hs, convert g g (binary N R)⟩)
    (bound : From A ⟨Γ, hs, convert a (numeralAt noSorts h m) N⟩)
    (base : From A ⟨Γ, hs, convert x (numeralAt noSorts h j) N⟩)
    (exp : From A ⟨Γ, hs, convert y (numeralAt noSorts h n) N⟩) :
    From A ⟨Γ, hs, convert (appAt noSorts (appAt noSorts g a)
      (appAt noSorts (appAt noSorts f x) y)) yes R⟩ := by
  obtain ⟨p, result, answer⟩ := at_most witness family method test_le
  have output := BinderDischarge.compose (pageOf logicText).derivesBy_closed
    (applied (applied fn base) exp) result
  exact BinderDischarge.compose (pageOf logicText).derivesBy_closed
    (applied (applied cmp bound) output) answer

/-! ## Zeros at the conversion boundary -/

private theorem product_keeps_zero {L : Type} {q : Digits L} {a : Nat}
    (written : q.Writes a) (none : a = 0) : Derived (.product q .zero q) := by
  induction written with
  | zero => exact .zeroProduct
  | even _ ih => exact .evenProduct (ih (by omega))
  | odd => omega

variable (X : Places V) (M : Places B.Names) {mul : T B Γ expr}
include X M

/-- Every written zero is convertible to the ordinary zero when the
multiplication method is available. The very same application, with the
original spelling as its first argument, has both results. -/
theorem zero_conversion
    (family : From A ⟨Γ, hs, numeralsAt noSorts h N Z S⟩)
    (times : From A ⟨Γ, hs, computesAt noSorts h Operation.mul.term mul⟩)
    (written : Written j 0) :
    From A ⟨Γ, hs, convert (numeralAt noSorts h j) (numeralAt noSorts h zeroTerm) N⟩ := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  have read {p : Digits (Rest B Γ)} (prod : Derived (.product j .zero p)) :
      From A ⟨Γ, hs, convert (appliedAt noSorts h mul j.spelled zeroTerm)
        (numeralAt noSorts h p.spelled) N⟩ :=
    NumericReading.conversion family times
      (holds_of_closed X M (pageOf logicText).derivesBy_closed hs Rest.term (.givesProduct prod))
  exact BinderDischarge.compose (pageOf logicText).derivesBy_closed
    (BinderDischarge.reverse (pageOf logicText).derivesBy_closed
      (read (product_keeps_zero (written_spelled.mp written) rfl)))
    (read .productZero)

/-- A zero base forces the bound to be another written zero. This uses
all valuations, including those of possible open tails in both summands. -/
theorem zero_bound {k : T B Γ digits} (lines : ∀ c, A c → ¬ AboutNumbers c)
    (clean : ∀ u ∈ hs, ¬ AboutNumbers u) (none : Written j 0)
    (diff : From A ⟨Γ, hs, (Statement.sum k m j).judgment⟩) : Written m 0 := by
  obtain ⟨C⟩ := exists_interpretation B
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨k, rfl⟩ := exists_spelled X M k
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  have sum := (Arithmetic.derives_iff X M C (quiet_lines lines) clean (.sum k m j)).mp
    ((Ordinary.from_iff C _).mp diff)
  apply written_spelled.mpr
  apply Digits.writes_of_value
  intro ρ
  have eq : j.value ρ = k.value ρ + m.value ρ := holds_of_derived ρ sum
  rw [(written_spelled.mp none).value_eq] at eq
  omega

/-- At the original expressions, a shift comparison needs no spelling
restriction on the written base. Only at value zero do we change either
spelling, using the multiplication method supplied to doubling. That
case needs no numeral spelling for the shift distance. -/
theorem compare_shift {a x y : T B Γ expr} {k : T B Γ digits} {i : Nat}
    (lines : ∀ c, A c → ¬ AboutNumbers c) (clean : ∀ u ∈ hs, ¬ AboutNumbers u)
    (left : Written j i) (right : i = 0 ∨ ∃ b, Written n b)
    (diff : From A ⟨Γ, hs, (Statement.sum k m j).judgment⟩)
    (family : From A ⟨Γ, hs, numeralsAt noSorts h N Z S⟩)
    (times : From A ⟨Γ, hs, computesAt noSorts h Operation.mul.term mul⟩)
    (method : From A ⟨Γ, hs, computesAt noSorts h Operation.shiftLeft.term f⟩)
    (test_le : From A ⟨Γ, hs, computesAt noSorts h (test .atMost R yes no) g⟩)
    (fn : From A ⟨Γ, hs, convert f f (binary N N)⟩)
    (cmp : From A ⟨Γ, hs, convert g g (binary N R)⟩)
    (bound : From A ⟨Γ, hs, convert a (numeralAt noSorts h m) N⟩)
    (base : From A ⟨Γ, hs, convert x (numeralAt noSorts h j) N⟩)
    (exp : From A ⟨Γ, hs, convert y (numeralAt noSorts h n) N⟩) :
    From A ⟨Γ, hs, convert (appAt noSorts (appAt noSorts g a)
      (appAt noSorts (appAt noSorts f x) y)) yes R⟩ := by
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · have moved := BinderDischarge.compose (pageOf logicText).derivesBy_closed base
      (zero_conversion X M family times left)
    have lower := BinderDischarge.compose (pageOf logicText).derivesBy_closed bound
      (zero_conversion X M family times (zero_bound X M lines clean left diff))
    have shift : Response A hs .shiftLeft zeroTerm n zeroTerm := by
      obtain ⟨n, rfl⟩ := exists_spelled X M n
      exact render X M Rest.term (padded_zero n).2.1
    exact compare_terms shift family method test_le fn cmp lower moved exp
  · obtain ⟨C⟩ := exists_interpretation B
    obtain ⟨_, w⟩ := right.resolve_left pos.ne'
    have shift : Response A hs .shiftLeft j n m :=
      (response_iff C).mpr (supply_shift X M C (quiet_lines lines) clean left w (.inr pos)
        ((Ordinary.from_iff C _).mp diff))
    exact compare_terms shift family method test_le fn cmp bound base exp

end

/-! ## Literal inputs and earlier results in printed libraries -/

open Mettapedia.Languages.Lean.Spec (Expr)
open FieldIndices (Scope)
open ScopeReflection (Slots)
open ReadbackScope (Reads)
open ContextualAssumptions (Locals)
open Files (Names Issued)
open DeclarationOrder (Library)

/-- Even the empty local context admits an explicit substitution
with digit result sort. Only the numeral constructors are written. -/
theorem closed_residual (B : Frame (Constructor.signature Terms V)) :
    ∃ t : T B [] digits, ¬ ∃ i, Written t i := by
  refine ⟨.op (.inl ⟨.substitute digits digits, rfl⟩) (.cons (.var .zero) (.cons zeroTerm .nil)), ?_⟩
  rintro ⟨_, w⟩
  cases w

/-- In the actual natural-number library, `Number` can type a closed
literal whose digits cannot serve as exponent or distance. Both guards
on the base hold. These are failures of the two arithmetic premises,
without any claim that a reference printer can emit the literal. -/
theorem typed_residual :
    let A := Issued NaturalEquations.library
    let one : T (Names ThreeFamilies.Symbol) [] digits := oddTerm zeroTerm
    ∃ d : T (Names ThreeFamilies.Symbol) [] digits,
      let a := numeralAt noSorts (NumeralHeader.named 0) d
      From A ⟨[], [], convert a a (NumericImport.natural NaturalEquations.scope)⟩ ∧
      From A ⟨[], [], (Statement.next zeroTerm one).judgment⟩ ∧
      From A ⟨[], [], (Statement.sum one zeroTerm one).judgment⟩ ∧
      ¬ Response A [] .pow one d zeroTerm ∧ ¬ Response A [] .shiftLeft one d zeroTerm := by
  intro A one
  let M := ThreeFamilies.M
  have empty : Locals (B := Names ThreeFamilies.Symbol) (Ω := []) [] := by intro _ hit; cases hit
  have lines := NumericConversion.published (old := NaturalEquations.library)
  have quiet := NumericConversion.localFacts empty
  obtain ⟨d, bad⟩ := closed_residual (Names ThreeFamilies.Symbol)
  have next : From A ⟨[], [], (Statement.next zeroTerm one).judgment⟩ :=
    holds_of_closed noParameters M (pageOf logicText).derivesBy_closed [] Empty.elim .nextZero
  have diff : From A ⟨[], [], (Statement.sum one zeroTerm one).judgment⟩ :=
    holds_of_closed noParameters M (pageOf logicText).derivesBy_closed [] Empty.elim
      (.sumZero (a := .odd .zero))
  refine ⟨d, LiteralBoundary.typed M empty NaturalAddition.numerals d, next, diff, ?_, ?_⟩
  · intro response
    obtain ⟨b, w, _⟩ := (power_page_iff noParameters M lines quiet next (.inl rfl)).mp response
    exact bad ⟨b, w⟩
  · intro response
    rcases (shift_page_iff noParameters M lines quiet diff).mp response with impossible | ⟨b, w, _⟩
    · unfold one at impossible
      cases impossible
    · exact bad ⟨b, w⟩

private theorem ready_of_numeral {t : T B Γ digits} {i : Nat} (same : t = numeral i) :
    Written t i ∧ (t = zeroTerm ∨ 0 < i) := by
  subst t
  refine ⟨written_numeral _, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · left
    rw [numeral, Digits.number_zero]
    rfl
  · exact .inr pos

section
variable {N : Type} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {U : Nat}
    {P : _root_.Lean.Name → Prop} {owner : T (Names N) Ω head} {d : T (Names N) Ω digits}
    {x : Expr} {old : Library N} {localFacts : Facts Judged (Names N) Ω} {op : Operation}

/-- An actual printed numeral has exactly the reference spelling. This
uses the printer and its scope. A typing of the literal alone would
also admit padded zero and a term whose high digits are unknown. -/
theorem printed (slots : Slots env) (codec : ValueWords.Encoding env)
    (read : Reads U P env (numeralAt noSorts owner d) x) :
    ∃ i, x = .lit (.natVal i) ∧ d = numeral i ∧ Written d i ∧ (d = zeroTerm ∨ 0 < i) := by
  have shape := ScopeReflection.render slots read.levels read.names read.word
  change ScopeReflection.Rendered U P env x (Scope.literal (LiteralSyntax.number owner d)) at shape
  cases shape with
  | @value _ _ lit _ eq =>
    cases lit with
    | natVal i =>
      obtain ⟨_, spelling⟩ := codec.numeric i
      have same := LiteralBoundary.digits_injective (eq.symm.trans spelling)
      exact ⟨i, rfl, same, ready_of_numeral same⟩
    | strVal s =>
      obtain ⟨_, _, spelling⟩ := codec.text s
      cases eq.symm.trans spelling

variable (M : Places N) (locals : Locals localFacts)
include M locals

/-- A successor has a positive written result even for a padded input. -/
theorem prior_successor {a : Nat} {e : T (Names N) Ω digits} (w : Written d a)
    (seen : From (Issued old) ⟨Ω, localFacts, (Statement.next d e).judgment⟩) :
    Written e (a + 1) ∧ (e = zeroTerm ∨ 0 < a + 1) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ⟨Arithmetic.answered_of_derives noParameters M C (NumericConversion.published (old := old))
    (NumericConversion.localFacts locals) (x := .next d e) ((Ordinary.from_iff C _).mp seen) a w,
    .inr (Nat.succ_pos a)⟩

/-- Single-answer operations on canonical inputs keep both conditions
needed of the next shift base. -/
theorem prior_result {a b : Nat} (which : op.single = true ∨ op = .mul ∧ (b ≠ 0 ∨ a = 0))
    (seen : From (Issued old)
      ⟨Ω, localFacts, (Statement.gives op (numeral a) (numeral b) d).judgment⟩) :
    Written d (op.apply a b) ∧ (d = zeroTerm ∨ 0 < op.apply a b) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have same := (Arithmetic.derives_gives_iff noParameters M C
    (NumericConversion.published (old := old)) (NumericConversion.localFacts locals) which d).mp
      ((Ordinary.from_iff C _).mp seen)
  exact ready_of_numeral same

/-- The arithmetic premises for a product can return either spelling of
zero. Both write zero. Only the canonical result licenses a later shift. -/
theorem product_zero_split (n : T (Names N) Ω digits) :
    let mul := fun t => From (Issued old)
      ⟨Ω, localFacts, (Statement.gives .mul (numeral 1) (numeral 0) t).judgment⟩
    let shift := fun t => Response (Issued old) localFacts .shiftLeft t n zeroTerm
    mul (evenTerm zeroTerm) ∧ Written (evenTerm zeroTerm : T (Names N) Ω digits) 0 ∧
      From (Issued old)
        ⟨Ω, localFacts, (Statement.sum (evenTerm zeroTerm) zeroTerm (evenTerm zeroTerm)).judgment⟩ ∧
      ¬ shift (evenTerm zeroTerm) ∧ mul zeroTerm ∧ shift zeroTerm := by
  intro mul shift
  refine ⟨?_, even_zero_term.1, ?_,
    no_padded_zero noParameters M (NumericConversion.published (old := old))
      (NumericConversion.localFacts locals) n, ?_, ?_⟩
  · exact holds_of_closed noParameters M (pageOf logicText).derivesBy_closed localFacts Empty.elim
      (.givesProduct product_by_zero)
  · exact holds_of_closed noParameters M (pageOf logicText).derivesBy_closed localFacts Empty.elim
      (.sumZero (a := .even .zero))
  · have prod : Derived (.gives .mul (Digits.number 1 : Digits Empty) (Digits.number 0) .zero) := by
      rw [Digits.number_zero]
      exact .givesProduct .productZero
    exact holds_of_closed noParameters M (pageOf logicText).derivesBy_closed localFacts Empty.elim prod
  · change Response (Issued old) localFacts .shiftLeft zeroTerm n zeroTerm
    obtain ⟨n, rfl⟩ := exists_spelled noParameters M n
    exact render noParameters M Rest.term (padded_zero n).2.1

variable {j k n m : T (Names N) Ω digits} {y : Expr}
    (slots : Slots env) (codec : ValueWords.Encoding env)
    (base : Reads U P env (numeralAt noSorts owner j) x)
    (exp : Reads U P env (numeralAt noSorts owner n) y)
include slots codec base exp

theorem printed_power
    (prev : From (Issued old) ⟨Ω, localFacts, (Statement.next k j).judgment⟩)
    (small : m = zeroTerm ∨ m = oddTerm zeroTerm) :
    Response (Issued old) localFacts .pow j n m := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨_, _, _, left, _⟩ := printed slots codec base
  obtain ⟨_, _, _, right, _⟩ := printed slots codec exp
  exact (response_iff C).mpr (supply_power noParameters M C
    (quiet_lines (NumericConversion.published (old := old))) (NumericConversion.localFacts locals)
    left right ((Ordinary.from_iff C _).mp prev) small)

theorem printed_shift
    (diff : From (Issued old) ⟨Ω, localFacts, (Statement.sum k m j).judgment⟩) :
    Response (Issued old) localFacts .shiftLeft j n m := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨_, _, _, left, regular⟩ := printed slots codec base
  obtain ⟨_, _, _, right, _⟩ := printed slots codec exp
  exact (response_iff C).mpr (supply_shift noParameters M C
    (quiet_lines (NumericConversion.published (old := old))) (NumericConversion.localFacts locals)
    left right regular ((Ordinary.from_iff C _).mp diff))

end

end
end Arithmetic.PowerBounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
