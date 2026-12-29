module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.KernelArithmetic
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.KernelArithmetic
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelAnswers
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ArithmeticLines
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ArithmeticLines

/-!
# The judgments of Lean's kernel that a machine may answer

The page of the kernel has the block `Arithmetic`, with lines such as `sum(a, b, _) by sum;`. A machine may answer such
a judgment by its own arithmetic where the variables are numbers. This file says that the page answers the same.

* `operations`: the operations that the lines name, as functions on natural numbers.
* `Right`: a line is right for an operation. What the operation finds, the page answers. And what the page answers has
  the values that the operation finds, so it answers nothing where the operation finds nothing.
* `lines_right`: **every line of the page is right for the operation that it names.** The lines are read from the text
  of the page. So the theorem fails when a line is added, or when a line gets another operation.
* `Right.answers_iff`: where all places have numbers, the page answers the judgment of the line exactly if the operation
  finds these numbers. So a machine may say no, too.

The second half of `Right` has a condition, `Unsaid`: nothing is told or assumed about the judgment of the line, or
about a judgment that it can come to ask. Under the wrong assumption `sum(1, 1, 5)` the page answers this judgment. A
machine that says no there is wrong. The condition holds for all questions that a file leads to: a file tells the kernel
nothing about numbers (`told_other`), and no inference of the page assumes anything about them (`asked_unsaid`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic.Kernel

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.ArithmeticLines
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#arithmetic_lines "../../../../../../../metta/gslt/module/LeanComputation.module" answered
end

/-! ## Operations on numbers -/

/-- What an operation takes: a binary digit or a number. -/
inductive Input
  | digit (i : Bool)
  | number (n : Nat)

/-- **An operation on numbers**: what it takes, the same as a list, and the numbers that it finds, if it finds an
answer. -/
structure NumberOperation where
  Inputs : Type
  list : Inputs → List Input
  finds : Inputs → Option (List Nat)

/-- An operation that takes one number. -/
def unary (f : Nat → Option (List Nat)) : NumberOperation := ⟨Nat, fun a => [.number a], f⟩

/-- An operation that takes two numbers. -/
def binary (f : Nat → Nat → Option (List Nat)) : NumberOperation :=
  ⟨Nat × Nat, fun v => [.number v.1, .number v.2], fun v => f v.1 v.2⟩

/-- `a ^ b % m`, where `x % 0` is `x`. -/
def residue : NumberOperation :=
  ⟨Nat × Nat × Nat, fun v => [.number v.1, .number v.2.1, .number v.2.2], fun v => some [v.1 ^ v.2.1 % v.2.2]⟩

/-- An operation on `a` and `b` that goes digit by digit. Its digit is `i` where only `b` has a 1, `j` where only `a`
has a 1, `k` where both have a 1, and 0 where none has a 1. -/
def digitwise : NumberOperation :=
  ⟨Bool × Bool × Bool × Nat × Nat, fun v => [.digit v.1, .digit v.2.1, .digit v.2.2.1, .number v.2.2.2.1,
    .number v.2.2.2.2], fun v => some [(Operation.digitwise v.1 v.2.1 v.2.2.1).apply v.2.2.2.1 v.2.2.2.2]⟩

/-- **The operations, by their names.** Nothing comes before 0, and `a - b` needs `b ≤ a`: otherwise `previous` and
`difference` find nothing. `less` finds no number, it only says whether `a < b`. By Lean's convention `a / 0` is 0 and
`a % 0` is `a`. -/
def operations : List (String × NumberOperation) := [
  ("next", unary fun a => some [a + 1]),
  ("previous", unary fun a => if a = 0 then none else some [a - 1]),
  ("sum", binary fun a b => some [a + b]),
  ("difference", binary fun a b => if b ≤ a then some [a - b] else none),
  ("less", binary fun a b => if a < b then some [] else none),
  ("product", binary fun a b => some [a * b]),
  ("power", binary fun a b => some [a ^ b]),
  ("quotient", binary fun a b => some [a / b, a % b]),
  ("behind", binary fun a b => some [a / 2 ^ b]),
  ("residue", residue),
  ("digitwise", digitwise)]

/-! ## A line in numbers -/

/-- The operation `name` of the page with these arguments. -/
def constructed (name : String) (ts : List Tree) : Tree :=
  .node (.operation (operationNames.idxOf name) []) (said.fields ts)

section
variable (d : DigitForms)

/-- Digits as a tree, written with the constructors `d`. -/
def writtenWith : Digits Tree → Tree
  | .other t => t
  | .zero => constructed d.zero []
  | .even n => constructed d.even [writtenWith n]
  | .odd n => constructed d.odd [writtenWith n]

/-- The number `n`, written without a zero in front. -/
def numeral (n : Nat) : Tree := writtenWith d (Digits.number n)

/-- What an operation takes, as a tree. -/
def inputTree : Input → Tree
  | .digit i => constructed (if i then d.on else d.off) []
  | .number n => numeral d n

/-- **The tree `t` writes the number `n`**, perhaps with zeros in front. -/
def WritesWith (t : Tree) (n : Nat) : Prop := ∃ s : Digits Tree, writtenWith d s = t ∧ s.Writes n
end

/-- The arguments of a line, with the trees `is` for what the operation takes and the trees `os` for what it finds.
There are none if there are too many or too few of these trees. -/
def arguments : List LineArgument → List Tree → List Tree → Option (List Tree)
  | [], [], [] => some []
  | .taken :: as, t :: is, os => (arguments as is os).map (t :: ·)
  | .found :: as, is, t :: os => (arguments as is os).map (t :: ·)
  | .form c n :: as, is, os =>
      if n ≤ is.length then (arguments as (is.drop n) os).map (constructed c (is.take n) :: ·) else none
  | _, _, _ => none

/-- **The judgment of a line**, for what the operation takes and finds. -/
def judgmentOfLine (line : ArithmeticLine) (is os : List Tree) : Option Tree :=
  (arguments line.arguments is os).map (said (judgmentNames.idxOf line.judgment))

/-! ## Right lines -/

section Right
variable {V : Type} {B : Frame (objects text V)} {Γ : List (Ty K V)}

/-- **Nothing is told or assumed about the judgment `i`, nor about one that it can come to ask.** The judgments in `p`
are `i` and others. Where an inference concludes one of them, it asks for no judgment outside `p`, and none in `p` is
told or assumed. -/
def Unsaid (places : List Nat) (told : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) (i : Nat) : Prop :=
  ∃ p : Nat → Bool, p i = true ∧
    (∀ c ∈ part codes places, (judgmentOf c.conclusion).any p = true →
      ∀ a ∈ c.premises, (judgmentOf a.judgment).any p = true) ∧
    (∀ q, told q → p (numberOf q.conclusion) = false) ∧ ∀ h ∈ hs, p (numberOf h) = false
end Right

set_option smartUnfolding false in
/-- **The line is right for the operation `o`**, where numbers are written with the constructors `d`. It is said for
every page that has the 80 inferences about numbers, whatever else it has. -/
structure Right (d : DigitForms) (line : ArithmeticLine) (o : NumberOperation) : Prop where
  /-- What the operation finds, the page answers, whatever is told or assumed. -/
  answered : ∀ {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)} (X : Places V)
    (M : Places B.Names) (C : GuardedPremises.Interpretation B)
    (told : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) {places : List Nat},
    (∀ i ∈ places, i < text.rules.length) → (∀ i ∈ arithmeticPlaces, i ∈ places) →
      ∀ (v : o.Inputs) (ns : List Nat), o.finds v = some ns →
        ∃ t, judgmentOfLine line ((o.list v).map (inputTree d)) (ns.map (numeral d)) = some t ∧
          Has numbers X M (Answers (partOf places) C told) hs t
  /-- What the page answers for these inputs has the values that the operation finds. -/
  found : ∀ {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)} (X : Places V)
    (M : Places B.Names) (C : GuardedPremises.Interpretation B)
    (told : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop)
    (hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ) {places : List Nat},
    (∀ i ∈ places, i < text.rules.length) → Unsaid places told hs (judgmentNames.idxOf line.judgment) →
      ∀ (v : o.Inputs) (ts : List Tree) (t : Tree),
        judgmentOfLine line ((o.list v).map (inputTree d)) ts = some t →
          Has numbers X M (Answers (partOf places) C told) hs t →
            ∃ ns, o.finds v = some ns ∧ List.Forall₂ (WritesWith d) ts ns

/-! ## The constructors of the page -/

theorem constructor_places : operationNames.idxOf "Zero" = 64 ∧ operationNames.idxOf "Even" = 65 ∧
    operationNames.idxOf "Odd" = 66 ∧ operationNames.idxOf "Off" = 84 ∧ operationNames.idxOf "On" = 85 ∧
      operationNames.idxOf "Digitwise" = 83 := by decide +kernel

theorem writtenWith_eq (n : Digits Tree) : writtenWith answered.digits n = written n := by
  obtain ⟨zero, even, odd, _⟩ := constructor_places
  induction n with
  | other t => rfl
  | zero => exact congrArg (fun i => (.node (.operation i []) .nil : Tree)) zero
  | even n same => exact congrArg₂ (fun i t => (.node (.operation i []) (.cons 0 t .nil) : Tree)) even same
  | odd n same => exact congrArg₂ (fun i t => (.node (.operation i []) (.cons 0 t .nil) : Tree)) odd same

theorem inputTree_digit (i : Bool) : inputTree answered.digits (.digit i) = bitTree i := by
  obtain ⟨_, _, _, off, on, _⟩ := constructor_places
  cases i
  · exact congrArg (fun i => (.node (.operation i []) .nil : Tree)) off
  · exact congrArg (fun i => (.node (.operation i []) .nil : Tree)) on

theorem constructed_digitwise (ts : List Tree) :
    constructed "Digitwise" ts = .node (.operation 83 []) (said.fields ts) :=
  congrArg (fun i => (.node (.operation i []) (said.fields ts) : Tree)) constructor_places.2.2.2.2.2

theorem numeral_eq : numeral answered.digits = fun n => written (Digits.number n) :=
  funext fun n => writtenWith_eq (Digits.number n)

theorem digitsOf_numeral (n : Nat) : digitsOf (numeral answered.digits n) = Digits.number n :=
  (congrArg digitsOf (writtenWith_eq _)).trans (digitsOf_written_number n)

theorem writes_numeral (n : Nat) : (digitsOf (numeral answered.digits n)).Writes n :=
  (digitsOf_numeral n).symm ▸ Digits.writes_number n

theorem writesWith_of_digits {t : Tree} {n : Nat} (writes : (digitsOf t).Writes n) : WritesWith answered.digits t n :=
  ⟨digitsOf t, (writtenWith_eq _).trans (written_digitsOf t), writes⟩

/-! ## What the page answers about numbers is true -/

section Answers
variable {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)} {X : Places V}
  {M : Places B.Names} {C : GuardedPremises.Interpretation B}
  {told : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop}
  {hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ} {places : List Nat}

omit [DecidableEq V] in
set_option smartUnfolding false in
/-- The laws of equality conclude equations, no judgments about numbers. -/
theorem law_quiet {ps : List (Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B)}
    {q : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B} (law : EqualityLaw ps q) :
    isArithmetic (numberOf q.conclusion) = false := by
  cases law <;> rfl

set_option smartUnfolding false in
theorem fine_of_answers (inside : ∀ i ∈ places, i < text.rules.length) {i : Nat} (numeric : isArithmetic i = true)
    (unsaid : Unsaid places told hs i) {t : Tree} (states : statedBy t = some i)
    (has : Has numbers X M (Answers (partOf places) C told) hs t) : Fine t := by
  obtain ⟨p, about, closed, quiet, clean⟩ := unsaid
  obtain ⟨j, rfl, derived⟩ := has
  have number : numberOf j = i := Option.some.inj ((statedBy_code numbers X M _).symm.trans states)
  have both {x : Option Nat} (one : x.any p = true) (other : x.any isArithmetic = true) :
      (x.any fun i => p i && isArithmetic i) = true := by
    cases x with
    | none => exact one
    | some i => exact Bool.and_eq_true_iff.mpr ⟨one, other⟩
  have parts {x : Option Nat} (all : (x.any fun i => p i && isArithmetic i) = true) :
      x.any p = true ∧ x.any isArithmetic = true := by
    cases x with
    | none => exact ⟨all, all⟩
    | some i => exact Bool.and_eq_true_iff.mp all
  refine fine_of_derives (p := fun i => p i && isArithmetic i) X M C inside
    ⟨fun i both => (Bool.and_eq_true_iff.mp both).2, fun c mem concludes a asked =>
      both (closed c mem (parts concludes).1 a asked)
        (enclosed_all.asks c (mem_of_part mem) (parts concludes).2 a asked)⟩
    ?_ (fun h mem => Bool.and_eq_false_iff.mpr (.inl (clean h mem)))
    (number ▸ Bool.and_eq_true_iff.mpr ⟨about, numeric⟩) derived
  rintro ps q (law | use)
  · exact Bool.and_eq_false_iff.mpr (.inr (law_quiet law))
  · obtain @⟨q, it, Δ, δ, hs⟩ := use
    exact Bool.and_eq_false_iff.mpr (.inl (quiet q it))

set_option smartUnfolding false in
/-- What a page with the 80 inferences answers is closed under them. -/
theorem closed_answers (inside : ∀ i ∈ places, i < text.rules.length) (all : ∀ i ∈ arithmeticPlaces, i ∈ places) :
    (pageOf arithmetic).Closed B (Answers (partOf places) C told) :=
  closed_arithmetic (C := C) inside all (derivesWith_closed (reconstructed (partOf places)) B C _).1
end Answers

/-! ## The lines -/

/-- A line is right if this is so of its judgment in numbers. -/
theorem right_of {line : ArithmeticLine} {o : NumberOperation} {i : Nat}
    (place : judgmentNames.idxOf line.judgment = i) (numeric : isArithmetic i = true)
    (answers : ∀ (v : o.Inputs) (ns : List Nat), o.finds v = some ns → ∃ q : Question Nat,
      (arguments line.arguments ((o.list v).map (inputTree answered.digits)) (ns.map (numeral answered.digits))).map
        (said i) = some (tree bitTree (q.map (numeral answered.digits))) ∧
          Computed (q.map Digits.number : Question (Digits Empty)))
    (finds : ∀ (v : o.Inputs) (ts as : List Tree),
      arguments line.arguments ((o.list v).map (inputTree answered.digits)) ts = some as → Fine (said i as) →
        ∃ ns, o.finds v = some ns ∧ List.Forall₂ (fun t n => (digitsOf t).Writes n) ts ns) :
    Right answered.digits line o where
  answered X M C told hs places inside all v ns same := by
    obtain ⟨q, judged, computed⟩ := answers v ns same
    refine ⟨tree bitTree (q.map (numeral answered.digits)), ?_, ?_⟩
    · rw [judgmentOfLine, place]
      exact judged
    · rw [numeral_eq]
      exact has_of_numbers (X := X) (M := M) (closed_answers inside all) hs computed
  found X M C told hs places inside unsaid v ts t judged has := by
    rw [place] at unsaid
    rw [judgmentOfLine, place] at judged
    obtain ⟨as, there, rfl⟩ := Option.map_eq_some_iff.mp judged
    obtain ⟨ns, same, written⟩ := finds v ts as there (fine_of_answers inside numeric unsaid rfl has)
    exact ⟨ns, same, written.imp fun _ _ => writesWith_of_digits⟩

theorem right_following : Right answered.digits ⟨"following", [.taken, .found], "next"⟩
    (unary fun a => some [a + 1]) := by
  refine right_of (i := Label.following) (by decide +kernel) rfl ?_ ?_
  · rintro (a : Nat) _ ⟨⟩
    exact ⟨.following a (a + 1), rfl, computed_following a⟩
  · rintro (a : Nat) (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a (writes_numeral a)) .nil⟩

theorem right_previous : Right answered.digits ⟨"previous", [.taken, .found], "previous"⟩
    (unary fun a => if a = 0 then none else some [a - 1]) := by
  refine right_of (i := Label.previous) (by decide +kernel) rfl ?_ ?_
  · rintro (a : Nat) ns same
    obtain ⟨positive, ⟨⟩⟩ := Option.ite_none_left_eq_some.mp same
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
    exact ⟨.previous (n + 1) n, rfl, computed_previous n⟩
  · rintro (a : Nat) (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    obtain ⟨positive, writes⟩ := previous_of_derived (digitsOf_numeral a ▸ fine :
      Derived (.next (digitsOf c) (Digits.number a)))
    exact ⟨_, ite_eq_right positive, .cons writes .nil⟩

theorem right_sum : Right answered.digits ⟨"sum", [.taken, .taken, .found], "sum"⟩
    (binary fun a b => some [a + b]) := by
  refine right_of (i := Label.sum) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ _ ⟨⟩
    exact ⟨.logic (.sum a b (a + b)), rfl, .logic (derived_sum a b)⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a b (writes_numeral a) (writes_numeral b)) .nil⟩

theorem right_difference : Right answered.digits ⟨"difference", [.taken, .taken, .found], "difference"⟩
    (binary fun a b => if b ≤ a then some [a - b] else none) := by
  refine right_of (i := Label.difference) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ ns same
    obtain ⟨least, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp same
    exact ⟨.difference a b (a - b), rfl, computed_difference least⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    obtain ⟨least, writes⟩ := difference_of_derived (digitsOf_numeral a ▸ digitsOf_numeral b ▸ fine.1 :
      Derived (.sum (digitsOf c) (Digits.number b) (Digits.number a)))
    exact ⟨_, ite_eq_left least, .cons writes .nil⟩

theorem right_smaller : Right answered.digits ⟨"smaller", [.taken, .taken], "less"⟩
    (binary fun a b => if a < b then some [] else none) := by
  refine right_of (i := Label.smaller) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ ns same
    obtain ⟨less, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp same
    exact ⟨.smaller a b, rfl, computed_smaller less⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨_, _⟩) _ ⟨⟩ fine
    exact ⟨_, ite_eq_left (answered_of_derived fine a b (writes_numeral a) (writes_numeral b)), .nil⟩

theorem right_product : Right answered.digits ⟨"product", [.taken, .taken, .found], "product"⟩
    (binary fun a b => some [a * b]) := by
  refine right_of (i := Label.product) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ _ ⟨⟩
    exact ⟨.logic (.product a b (a * b)), rfl, .logic (derived_product a b)⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a b (writes_numeral a) (writes_numeral b)) .nil⟩

theorem right_power : Right answered.digits ⟨"power", [.taken, .taken, .found], "power"⟩
    (binary fun a b => some [a ^ b]) := by
  refine right_of (i := Label.power) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ _ ⟨⟩
    exact ⟨.logic (.power a b (a ^ b)), rfl, .logic (derived_power a b)⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a b (writes_numeral a) (writes_numeral b)) .nil⟩

theorem right_divided : Right answered.digits ⟨"divided", [.taken, .taken, .found, .found], "quotient"⟩
    (binary fun a b => some [a / b, a % b]) := by
  refine right_of (i := Label.divided) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ _ ⟨⟩
    exact ⟨.divided a b (a / b) (a % b), rfl, computed_divided a b⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨q, _ | ⟨r, _ | ⟨_, _⟩⟩⟩) _ ⟨⟩ fine
    obtain ⟨first, second⟩ := answered_of_derived fine a b (writes_numeral a) (writes_numeral b)
    exact ⟨_, rfl, .cons first (.cons second .nil)⟩

theorem right_behind : Right answered.digits ⟨"behind", [.taken, .taken, .found], "behind"⟩
    (binary fun a b => some [a / 2 ^ b]) := by
  refine right_of (i := Label.behind) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat)⟩ _ ⟨⟩
    exact ⟨.logic (.behind a b (a / 2 ^ b)), rfl, .logic (derived_behind a b)⟩
  · rintro ⟨(a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a b (writes_numeral a) (writes_numeral b)) .nil⟩

theorem right_residue : Right answered.digits ⟨"residue", [.taken, .taken, .taken, .found], "residue"⟩ residue := by
  refine right_of (i := Label.residue) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨(a : Nat), (b : Nat), (m : Nat)⟩ _ ⟨⟩
    exact ⟨.logic (.residue a b m (a ^ b % m)), rfl, .logic (derived_residue a b m)⟩
  · rintro ⟨(a : Nat), (b : Nat), (m : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    exact ⟨_, rfl, .cons (answered_of_derived fine a b m (writes_numeral a) (writes_numeral b) (writes_numeral m))
      .nil⟩

theorem bitOf_bitTree (i : Bool) : bitOf (bitTree i) = some i := by cases i <;> rfl

theorem right_digitwise : Right answered.digits
    ⟨"gives", [.form "Digitwise" 3, .taken, .taken, .found], "digitwise"⟩ digitwise := by
  refine right_of (i := Label.gives) (by decide +kernel) rfl ?_ ?_
  · rintro ⟨i, j, k, (a : Nat), (b : Nat)⟩ _ ⟨⟩
    refine ⟨.logic (.gives (.digitwise i j k) a b _), ?_, .logic (derived_digitwise i j k a b)⟩
    change some (said Label.gives [constructed "Digitwise" [inputTree answered.digits (.digit i),
      inputTree answered.digits (.digit j), inputTree answered.digits (.digit k)], _, _, _]) = _
    rw [constructed_digitwise, inputTree_digit, inputTree_digit, inputTree_digit]
    rfl
  · rintro ⟨i, j, k, (a : Nat), (b : Nat)⟩ (_ | ⟨c, _ | ⟨_, _⟩⟩) _ ⟨⟩ fine
    change Fine (said Label.gives [constructed "Digitwise" [inputTree answered.digits (.digit i),
      inputTree answered.digits (.digit j), inputTree answered.digits (.digit k)], numeral answered.digits a,
        numeral answered.digits b, c]) at fine
    rw [constructed_digitwise, inputTree_digit, inputTree_digit, inputTree_digit] at fine
    have derived := fine_digitwise.mp fine i j k (bitOf_bitTree i) (bitOf_bitTree j) (bitOf_bitTree k)
    exact ⟨_, rfl, .cons (answered_of_derived derived a b (writes_numeral a) (writes_numeral b)) .nil⟩

/-- The lines for which this is proved. -/
def rightLines : List ArithmeticLine := [
  ⟨"following", [.taken, .found], "next"⟩, ⟨"previous", [.taken, .found], "previous"⟩,
  ⟨"sum", [.taken, .taken, .found], "sum"⟩, ⟨"difference", [.taken, .taken, .found], "difference"⟩,
  ⟨"smaller", [.taken, .taken], "less"⟩, ⟨"product", [.taken, .taken, .found], "product"⟩,
  ⟨"power", [.taken, .taken, .found], "power"⟩, ⟨"divided", [.taken, .taken, .found, .found], "quotient"⟩,
  ⟨"behind", [.taken, .taken, .found], "behind"⟩, ⟨"residue", [.taken, .taken, .taken, .found], "residue"⟩,
  ⟨"gives", [.form "Digitwise" 3, .taken, .taken, .found], "digitwise"⟩]

/-- **Every line of the page is right for the operation that it names.** -/
theorem lines_right : ∀ line ∈ answered.lines, ∃ o, operations.lookup line.operation = some o ∧
    Right answered.digits line o := by
  have known : ∀ line ∈ answered.lines, line ∈ rightLines := by decide +kernel
  have right : ∀ line ∈ rightLines, ∃ o, operations.lookup line.operation = some o ∧ Right answered.digits line o := by
    simp only [rightLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, by kernel_rfl, right_following⟩, ⟨_, by kernel_rfl, right_previous⟩, ⟨_, by kernel_rfl, right_sum⟩,
      ⟨_, by kernel_rfl, right_difference⟩, ⟨_, by kernel_rfl, right_smaller⟩, ⟨_, by kernel_rfl, right_product⟩,
      ⟨_, by kernel_rfl, right_power⟩, ⟨_, by kernel_rfl, right_divided⟩, ⟨_, by kernel_rfl, right_behind⟩,
      ⟨_, by kernel_rfl, right_residue⟩, ⟨_, by kernel_rfl, right_digitwise⟩⟩
  exact fun line mem => right line (known line mem)

/-! ## With numbers in all places -/

theorem digitsOf_written {s : Digits Tree} {n : Nat} (writes : s.Writes n) : digitsOf (written s) = s := by
  induction writes with
  | zero => rfl
  | even _ same => exact congrArg Digits.even same
  | odd _ same => exact congrArg Digits.odd same

/-- A number written without a zero in front writes no other number. -/
theorem eq_of_writes {m n : Nat} (writes : WritesWith answered.digits (numeral answered.digits m) n) : m = n := by
  obtain ⟨s, same, writes⟩ := writes
  obtain rfl : s = Digits.number m := by
    rw [writtenWith_eq] at same
    rw [← digitsOf_written writes, same, digitsOf_numeral]
  exact (Digits.value_number (fun _ => 0) m).symm.trans (writes.value_eq _)

section Exactly
variable {V : Type} [DecidableEq V] {B : Frame (objects text V)} {Γ : List (Ty K V)} {places : List Nat}
  {told : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B → Prop}
  {hs : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B Γ}

omit [DecidableEq V] in
/-- It is enough that nothing is told or assumed about numbers. -/
theorem unsaid_of_other {i : Nat} (numeric : isArithmetic i = true)
    (quiet : ∀ q, told q → isArithmetic (numberOf q.conclusion) = false)
    (clean : ∀ h ∈ hs, isArithmetic (numberOf h) = false) : Unsaid places told hs i :=
  ⟨isArithmetic, numeric, fun c mem => enclosed_all.asks c (mem_of_part mem), quiet, clean⟩

/-- The judgments that a file tells, and those that stand in the context of its questions, are not about numbers. -/
theorem told_other : (["issued", "height", "suggested", "serves", "compares", "equates", "loops", "chooses", "sample",
    "witness", "parameter", "declared"].all fun name => (judgmentNames.idxOf? name).any fun i => !isArithmetic i) =
      true := by decide +kernel

/-- No inference of the kernel's page assumes a judgment about numbers. Behind the page the meaning of `numbers` does
(`numbers_assumed`). -/
theorem arithmetic_not_assumed : ∀ c ∈ part codes kernelPlaces, c.assumesNo isArithmetic = true := by
  rw [part_range]
  exact List.all_eq_true.mp (by kernel_reflexivity)

omit [DecidableEq V] in
/-- **What the page asks for a question has no hypothesis about numbers**, if the question has none. So the lines are
right for it. -/
theorem asked_unsaid {q q' : Query (JudgmentsWithProofs.table (declared text.judgments) (claims K)) B}
    (asks : (pageOf (partOf kernelPlaces)).AsksFor q q')
    (given : ∀ h ∈ q.hypotheses, isArithmetic (numberOf h) = false)
    (quiet : ∀ q, told q → isArithmetic (numberOf q.conclusion) = false) {i : Nat} (numeric : isArithmetic i = true) :
    Unsaid places told q'.hypotheses i :=
  unsaid_of_other numeric quiet (asked_without kernel_inside arithmetic_not_assumed asks given)

/-- **With numbers in all places, the page answers the judgment of a right line exactly if the operation finds these
numbers.** So a machine may also say no. -/
theorem Right.answers_iff {line : ArithmeticLine} {o : NumberOperation} (right : Right answered.digits line o)
    (X : Places V) (M : Places B.Names) (C : GuardedPremises.Interpretation B)
    (inside : ∀ i ∈ places, i < text.rules.length) (all : ∀ i ∈ arithmeticPlaces, i ∈ places)
    (unsaid : Unsaid places told hs (judgmentNames.idxOf line.judgment)) (v : o.Inputs) (ns : List Nat) {t : Tree}
    (judged : judgmentOfLine line ((o.list v).map (inputTree answered.digits)) (ns.map (numeral answered.digits)) =
      some t) : Has numbers X M (Answers (partOf places) C told) hs t ↔ o.finds v = some ns := by
  constructor
  · intro has
    obtain ⟨found, same, writes⟩ := right.found X M C told hs inside unsaid v _ t judged has
    have equal : ns = found := by
      clear same judged
      induction ns generalizing found with
      | nil => cases writes; rfl
      | cons n ns rest =>
          obtain ⟨n', found, first, others, rfl⟩ := List.forall₂_cons_left_iff.mp writes
          exact congrArg₂ List.cons (eq_of_writes first) (rest found others)
    exact equal ▸ same
  · intro same
    obtain ⟨t', judged', has⟩ := right.answered X M C told hs inside all v ns same
    exact Option.some.inj (judged.symm.trans judged') ▸ has
end Exactly

/-! ## Examples -/

namespace Examples

theorem kernel_arithmetic : ∀ i ∈ arithmeticPlaces, i ∈ kernelPlaces := by
  have small : ∀ i ∈ arithmeticPlaces, i < firstFact := by decide +kernel
  exact fun i mem => List.mem_range.mpr (small i mem)

/-- Nothing, in numbers. -/
def noPlaces : Places Empty := ⟨⟨[], nofun, nofun⟩, nofun⟩

/-- No names. -/
def nameless : Frame (objects text Empty) := ⟨Empty, nofun⟩

/-- Members of a set are the same if they are equal. -/
noncomputable def equalMembers : GuardedPremises.Interpretation nameless :=
  ⟨fun _ _ => @PremiseValues.Classes.equality _ (Classical.decEq _), fun _ => none⟩

/-- What the kernel's page answers without variables, when nothing is told or assumed. -/
def Alone (t : Tree) : Prop :=
  Has numbers noPlaces noPlaces (Answers (partOf kernelPlaces) equalMembers fun _ => False)
    ([] : Facts (JudgmentsWithProofs.table (declared text.judgments) (claims K)) nameless []) t

/-- The number `n` with the constructors of the page. -/
abbrev num (n : Nat) : Tree := numeral answered.digits n

theorem alone_iff {line : ArithmeticLine} {o : NumberOperation} (right : Right answered.digits line o) {i : Nat}
    (place : judgmentNames.idxOf line.judgment = i) (numeric : isArithmetic i = true) (v : o.Inputs) (ns : List Nat)
    {as : List Tree} (there : arguments line.arguments ((o.list v).map (inputTree answered.digits)) (ns.map num) =
      some as) : Alone (said i as) ↔ o.finds v = some ns :=
  right.answers_iff _ _ _ kernel_inside kernel_arithmetic
    (unsaid_of_other (place ▸ numeric) (fun _ no => no.elim) fun _ none => (List.not_mem_nil none).elim) v ns
    ((congrArg (Option.map _) there).trans (congrArg (fun i => some (said i as)) place))

/-- `sum(3, 4, c)` holds for the number 7, and for no other. -/
example (c : Nat) : Alone (said Label.sum [num 3, num 4, num c]) ↔ c = 7 :=
  (alone_iff right_sum (by decide +kernel) rfl (3, 4) [c] rfl).trans (by simp [binary, eq_comm])

/-- 17 divided by 5 is 3, and 2 is left. -/
example : Alone (said Label.divided [num 17, num 5, num 3, num 2]) :=
  (alone_iff right_divided (by decide +kernel) rfl (17, 5) [3, 2] rfl).mpr rfl

/-- There is no difference of 2 and 5. -/
example (c : Nat) : ¬ Alone (said Label.difference [num 2, num 5, num c]) := fun answered =>
  nomatch (alone_iff right_difference (by decide +kernel) rfl (2, 5) [c] rfl).mp answered

/-- `sum(a, b, _) by product` would not be right: `sum(1, 1, 2)` holds, and 1 times 1 is 1. -/
example : ¬ Right answered.digits ⟨"sum", [.taken, .taken, .found], "product"⟩ (binary fun a b => some [a * b]) := by
  intro right
  have holds : Alone (said Label.sum [num 1, num 1, num 2]) :=
    (alone_iff right_sum (by decide +kernel) rfl (1, 1) [2] rfl).mpr rfl
  exact absurd ((alone_iff right (by decide +kernel) rfl (1, 1) [2] rfl).mp holds) (by simp [binary])

/-- The number `n` as a term. -/
def term (n : Nat) : WrittenOut.T nameless [] digits := spell Empty.elim (Digits.number n)

/-- The number of forms of judgments of the text. -/
abbrev judgmentCount : Nat := evaluated% text.judgments.length

set_option smartUnfolding false in
/-- The judgment `sum(1, 1, 5)`. -/
noncomputable def wrongSum : J nameless [] :=
  ⟨⟨.inl ⟨Label.sum, by decide +kernel⟩, WrittenOut.noSorts⟩, .cons (term 1) (.cons (term 1) (.cons (term 5) .nil))⟩

/-- **Under this wrong assumption the page answers it.** So the line is right only where nothing is assumed about
sums. -/
example : Has numbers noPlaces noPlaces (Answers (partOf kernelPlaces) equalMembers fun _ => False) [wrongSum]
    (said Label.sum [num 1, num 1, num 5]) := by
  refine ⟨wrongSum, ?_, answers_assumed (accepted_part text_coded.1 kernel_inside) (List.mem_singleton.mpr rfl)⟩
  have spelled (n : Nat) : (coding numbers noPlaces noPlaces).tree (term n) = num n :=
    (tree_spell_number Empty.elim n).trans (writtenWith_eq (Digits.number n)).symm
  change said Label.sum [(coding numbers noPlaces noPlaces).tree (term 1), (coding numbers noPlaces noPlaces).tree (term 1),
    (coding numbers noPlaces noPlaces).tree (term 5)] = _
  rw [spelled, spelled]
end Examples

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic.Kernel
