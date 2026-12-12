module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.Languages.Erlang.HexArithmetic

/-!
# The answers of the radix-16 arithmetic judgments

`Radix16Arithmetic.module` presents natural-number arithmetic on radix-16 words as judgments: a question term steps,
in one step, to its answer, and the premises of a rule compute the answers of the questions it depends on. A word is
the vector of the digits of a number, least significant first, with no zero digit at its high end
(`Nat.digits 16`).

`Rules step` states that a step relation is closed under the module's rules, read at the terms that encode counts,
digits, words and orders; each field is one rule, or one family of rules over the sixteen digits. From it alone, every
question has the answer of the arithmetic it presents (`*_answer`): `R16Add` adds, `R16Sub` subtracts a smaller
number, `R16Mul` multiplies, `R16DivMod` divides with remainder, `R16Compare` compares numbers and `R16Lex` compares
words lexicographically. For a deterministic step relation each answer is the only one (`*_iff`).

The rules each operation takes, of the module's 86: digit counts 16, count addition 2, count subtraction 3, the
split of a count into a digit and a carry 17, digit addition 1, digit subtraction 1, word addition 5, subtraction 3,
trimming 4, the shift by a digit 2, multiplication 2, multiplication by a count 2, words of counts 2, count
comparison 4, digit comparison 1, numeric comparison 7, lexicographic comparison 7, division 2 and digit division 5.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang.Hex

/-! ## The terms -/

def node (label : String) (arguments : List Pattern := []) : Pattern := .apply label arguments

/-- The digit `d`, one of the sixteen constants of `R16Nibble`. -/
def nibble (d : Nat) : Pattern := node ("R16Nibble" ++ toString d)

/-- A word: the vector of its digits. -/
def word (digits : Digits) : Pattern := .collection .vec (digits.map nibble) none

/-- A unary count. -/
def count : Nat → Pattern
  | 0 => node "R16Zero"
  | n + 1 => node "R16Succ" [count n]

def order : Ordering → Pattern
  | .lt => node "R16Lt"
  | .eq => node "R16Eq"
  | .gt => node "R16Gt"

/-! ### Answers -/

def countIs (n : Nat) : Pattern := node "R16CountIs" [count n]
def digitIs (digit carry : Nat) : Pattern := node "R16DigitIs" [nibble digit, count carry]
def wordIs (digits : Digits) : Pattern := node "R16WordIs" [word digits]
def orderIs (o : Ordering) : Pattern := node "R16OrderIs" [order o]
def divIs (quotient remainder : Digits) : Pattern := node "R16DivIs" [word quotient, word remainder]
def digitDivIs (quotient : Nat) (remainder : Digits) : Pattern := node "R16DigitDivIs" [count quotient, word remainder]

/-! ### Questions -/

def nibbleCountQ (d : Nat) : Pattern := node "R16NibbleCount" [nibble d]
def countAddQ (a b : Nat) : Pattern := node "R16CountAdd" [count a, count b]
def countSubQ (a b : Nat) : Pattern := node "R16CountSub" [count a, count b]
def splitQ (n : Nat) : Pattern := node "R16Split" [count n]
def digitAddQ (x y c : Nat) : Pattern := node "R16DigitAdd" [nibble x, nibble y, count c]
def digitSubQ (x y k : Nat) : Pattern := node "R16DigitSub" [nibble x, nibble y, count k]
def addQ (xs ys : Digits) (c : Nat) : Pattern := node "R16Add" [word xs, word ys, count c]
def subQ (xs ys : Digits) (k : Nat) : Pattern := node "R16Sub" [word xs, word ys, count k]
def trimConsQ (d : Nat) (ds : Digits) : Pattern := node "R16TrimCons" [nibble d, word ds]
def trimZeroQ (n d : Nat) : Pattern := node "R16TrimZero" [count n, nibble d]
def shiftQ (ds : Digits) : Pattern := node "R16Shift" [word ds]
def mulQ (xs ys : Digits) : Pattern := node "R16Mul" [word xs, word ys]
def mulCountQ (xs : Digits) (n : Nat) : Pattern := node "R16MulCount" [word xs, count n]
def ofCountQ (n : Nat) : Pattern := node "R16OfCount" [count n]
def countCompareQ (a b : Nat) : Pattern := node "R16CountCompare" [count a, count b]
def nibbleCompareQ (x y : Nat) : Pattern := node "R16NibbleCompare" [nibble x, nibble y]
def compareQ (xs ys : Digits) : Pattern := node "R16Compare" [word xs, word ys]
def compareThenQ (o : Ordering) (x y : Nat) : Pattern := node "R16CompareThen" [order o, nibble x, nibble y]
def lexQ (xs ys : Digits) : Pattern := node "R16Lex" [word xs, word ys]
def lexThenQ (o : Ordering) (xs ys : Digits) : Pattern := node "R16LexThen" [order o, word xs, word ys]
def divModQ (xs ys : Digits) : Pattern := node "R16DivMod" [word xs, word ys]
def digitDivQ (xs ys : Digits) : Pattern := node "R16DigitDiv" [word xs, word ys]
def digitDivThenQ (o : Ordering) (xs ys : Digits) : Pattern := node "R16DigitDivThen" [order o, word xs, word ys]

/-! ## Closure under the rules -/

/-- **A step relation closed under the rules of `Radix16Arithmetic.module`**, read at the encoded terms. -/
structure Rules (step : Pattern → Pattern → Prop) : Prop where
  nibbleCount : ∀ d, d < 16 → step (nibbleCountQ d) (countIs d)
  countAddZero : ∀ b, step (countAddQ 0 b) (countIs b)
  countAddSucc : ∀ a b s, step (countAddQ a b) (countIs s) → step (countAddQ (a + 1) b) (countIs (s + 1))
  countSubZero : ∀ a, step (countSubQ a 0) (countIs a)
  countSubSucc : ∀ a b (answer : Pattern), step (countSubQ a b) answer → step (countSubQ (a + 1) (b + 1)) answer
  countSubBelow : ∀ b, step (countSubQ 0 (b + 1)) (countIs 0)
  split : ∀ k, k < 16 → step (splitQ k) (digitIs k 0)
  splitCarry : ∀ n d c, step (splitQ n) (digitIs d c) → step (splitQ (n + 16)) (digitIs d (c + 1))
  digitAdd : ∀ x y c a b s t (answer : Pattern), step (nibbleCountQ x) (countIs a) →
    step (nibbleCountQ y) (countIs b) → step (countAddQ a b) (countIs s) → step (countAddQ s c) (countIs t) →
    step (splitQ t) answer → step (digitAddQ x y c) answer
  digitSub : ∀ x y k a raised total b rest (answer : Pattern), step (nibbleCountQ x) (countIs a) →
    step (countAddQ a 15) (countIs raised) → step (countAddQ raised k) (countIs total) →
    step (nibbleCountQ y) (countIs b) → step (countSubQ total b) (countIs rest) → step (splitQ rest) answer →
    step (digitSubQ x y k) answer
  addEnd : step (addQ [] [] 0) (wordIs [])
  addCarry : ∀ c, step (addQ [] [] (c + 1)) (wordIs [1])
  addLeft : ∀ x xs c d e zs, step (digitAddQ x 0 c) (digitIs d e) → step (addQ xs [] e) (wordIs zs) →
    step (addQ (x :: xs) [] c) (wordIs (d :: zs))
  addRight : ∀ y ys c d e zs, step (digitAddQ 0 y c) (digitIs d e) → step (addQ [] ys e) (wordIs zs) →
    step (addQ [] (y :: ys) c) (wordIs (d :: zs))
  addBoth : ∀ x xs y ys c d e zs, step (digitAddQ x y c) (digitIs d e) → step (addQ xs ys e) (wordIs zs) →
    step (addQ (x :: xs) (y :: ys) c) (wordIs (d :: zs))
  subEnd : ∀ k, step (subQ [] [] k) (wordIs [])
  subLeft : ∀ x xs k d j zs (answer : Pattern), step (digitSubQ x 0 k) (digitIs d j) →
    step (subQ xs [] j) (wordIs zs) → step (trimConsQ d zs) answer → step (subQ (x :: xs) [] k) answer
  subBoth : ∀ x xs y ys k d j zs (answer : Pattern), step (digitSubQ x y k) (digitIs d j) →
    step (subQ xs ys j) (wordIs zs) → step (trimConsQ d zs) answer → step (subQ (x :: xs) (y :: ys) k) answer
  trimConsEnd : ∀ d n (answer : Pattern), step (nibbleCountQ d) (countIs n) → step (trimZeroQ n d) answer →
    step (trimConsQ d []) answer
  trimConsMore : ∀ d e es, step (trimConsQ d (e :: es)) (wordIs (d :: e :: es))
  trimZeroZero : ∀ d, step (trimZeroQ 0 d) (wordIs [])
  trimZeroSucc : ∀ n d, step (trimZeroQ (n + 1) d) (wordIs [d])
  shiftEmpty : step (shiftQ []) (wordIs [])
  shiftMore : ∀ d ds, step (shiftQ (d :: ds)) (wordIs (0 :: d :: ds))
  mulEnd : ∀ xs, step (mulQ xs []) (wordIs [])
  mulDigit : ∀ xs y ys higher n low shifted (answer : Pattern), step (mulQ xs ys) (wordIs higher) →
    step (nibbleCountQ y) (countIs n) → step (mulCountQ xs n) (wordIs low) → step (shiftQ higher) (wordIs shifted) →
    step (addQ low shifted 0) answer → step (mulQ xs (y :: ys)) answer
  mulCountZero : ∀ xs, step (mulCountQ xs 0) (wordIs [])
  mulCountSucc : ∀ xs n partial_ (answer : Pattern), step (mulCountQ xs n) (wordIs partial_) →
    step (addQ xs partial_ 0) answer → step (mulCountQ xs (n + 1)) answer
  ofCountZero : step (ofCountQ 0) (wordIs [])
  ofCountSucc : ∀ n w (answer : Pattern), step (ofCountQ n) (wordIs w) → step (addQ w [] 1) answer →
    step (ofCountQ (n + 1)) answer
  countCompareZero : step (countCompareQ 0 0) (orderIs .eq)
  countCompareBelow : ∀ b, step (countCompareQ 0 (b + 1)) (orderIs .lt)
  countCompareAbove : ∀ a, step (countCompareQ (a + 1) 0) (orderIs .gt)
  countCompareSucc : ∀ a b (answer : Pattern), step (countCompareQ a b) answer →
    step (countCompareQ (a + 1) (b + 1)) answer
  nibbleCompare : ∀ x y a b (answer : Pattern), step (nibbleCountQ x) (countIs a) →
    step (nibbleCountQ y) (countIs b) → step (countCompareQ a b) answer → step (nibbleCompareQ x y) answer
  compareEmpty : step (compareQ [] []) (orderIs .eq)
  compareShorter : ∀ y ys, step (compareQ [] (y :: ys)) (orderIs .lt)
  compareLonger : ∀ x xs, step (compareQ (x :: xs) []) (orderIs .gt)
  compareDigits : ∀ x xs y ys high (answer : Pattern), step (compareQ xs ys) (orderIs high) →
    step (compareThenQ high x y) answer → step (compareQ (x :: xs) (y :: ys)) answer
  compareThenEq : ∀ x y (answer : Pattern), step (nibbleCompareQ x y) answer → step (compareThenQ .eq x y) answer
  compareThenLt : ∀ x y, step (compareThenQ .lt x y) (orderIs .lt)
  compareThenGt : ∀ x y, step (compareThenQ .gt x y) (orderIs .gt)
  lexEmpty : step (lexQ [] []) (orderIs .eq)
  lexShorter : ∀ y ys, step (lexQ [] (y :: ys)) (orderIs .lt)
  lexLonger : ∀ x xs, step (lexQ (x :: xs) []) (orderIs .gt)
  lexDigits : ∀ x xs y ys first (answer : Pattern), step (nibbleCompareQ x y) (orderIs first) →
    step (lexThenQ first xs ys) answer → step (lexQ (x :: xs) (y :: ys)) answer
  lexThenEq : ∀ xs ys (answer : Pattern), step (lexQ xs ys) answer → step (lexThenQ .eq xs ys) answer
  lexThenLt : ∀ xs ys, step (lexThenQ .lt xs ys) (orderIs .lt)
  lexThenGt : ∀ xs ys, step (lexThenQ .gt xs ys) (orderIs .gt)
  divModEnd : ∀ ys, step (divModQ [] ys) (divIs [] [])
  divModDigit : ∀ x xs ys quotient remainder partial_ count rest digit carry higher,
    step (divModQ xs ys) (divIs quotient remainder) → step (trimConsQ x remainder) (wordIs partial_) →
    step (digitDivQ partial_ ys) (digitDivIs count rest) → step (splitQ count) (digitIs digit carry) →
    step (trimConsQ digit quotient) (wordIs higher) → step (divModQ (x :: xs) ys) (divIs higher rest)
  digitDivByZero : ∀ xs, step (digitDivQ xs []) (digitDivIs 0 xs)
  digitDivBy : ∀ xs y ys o (answer : Pattern), step (compareQ xs (y :: ys)) (orderIs o) →
    step (digitDivThenQ o xs (y :: ys)) answer → step (digitDivQ xs (y :: ys)) answer
  digitDivThenLt : ∀ xs ys, step (digitDivThenQ .lt xs ys) (digitDivIs 0 xs)
  digitDivThenGe : ∀ o xs ys rest count left, o ≠ .lt → step (subQ xs ys 1) (wordIs rest) →
    step (digitDivQ rest ys) (digitDivIs count left) → step (digitDivThenQ o xs ys) (digitDivIs (count + 1) left)

/-- Every digit of a word is one of the sixteen. -/
def Digital (digits : Digits) : Prop := ∀ d ∈ digits, d < 16

theorem digital_digits (n : Nat) : Digital (Nat.digits 16 n) := fun _ member => Nat.digits_lt_base (by norm_num) member

theorem Digital.cons {d : Nat} {digits : Digits} (both : Digital (d :: digits)) : d < 16 ∧ Digital digits :=
  ⟨both d List.mem_cons_self, fun e member => both e (List.mem_cons_of_mem _ member)⟩

variable {step : Pattern → Pattern → Prop} (rules : Rules step)
include rules

/-! ## Counts and digits -/

theorem countAdd_answer (a b : Nat) : step (countAddQ a b) (countIs (a + b)) := by
  induction a with
  | zero => simpa using rules.countAddZero b
  | succ a ih => simpa [Nat.succ_add] using rules.countAddSucc a b _ ih

theorem countSub_answer (a b : Nat) : step (countSubQ a b) (countIs (a - b)) := by
  induction b generalizing a with
  | zero => simpa using rules.countSubZero a
  | succ b ih =>
      cases a with
      | zero => simpa using rules.countSubBelow b
      | succ a => simpa using rules.countSubSucc a b _ (ih a)

theorem split_answer (n : Nat) : step (splitQ n) (digitIs (n % 16) (n / 16)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases small : n < 16
      · rw [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small]
        exact rules.split n small
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
        have below := ih m (by omega)
        have carry := rules.splitCarry m _ _ below
        have digit : (m + 16) % 16 = m % 16 := by omega
        have quotient : (m + 16) / 16 = m / 16 + 1 := by omega
        rwa [digit, quotient]

theorem digitAdd_answer {x y : Nat} (hx : x < 16) (hy : y < 16) (c : Nat) :
    step (digitAddQ x y c) (digitIs ((x + y + c) % 16) ((x + y + c) / 16)) :=
  rules.digitAdd x y c x y (x + y) (x + y + c) _ (rules.nibbleCount x hx) (rules.nibbleCount y hy)
    (countAdd_answer rules x y) (countAdd_answer rules (x + y) c) (split_answer rules _)

theorem digitSub_answer {x y : Nat} (hx : x < 16) (hy : y < 16) (k : Nat) :
    step (digitSubQ x y k) (digitIs ((x + 15 + k - y) % 16) ((x + 15 + k - y) / 16)) :=
  rules.digitSub x y k x (x + 15) (x + 15 + k) y (x + 15 + k - y) _ (rules.nibbleCount x hx)
    (countAdd_answer rules x 15) (countAdd_answer rules (x + 15) k) (rules.nibbleCount y hy)
    (countSub_answer rules _ _) (split_answer rules _)

theorem countCompare_answer (a b : Nat) : step (countCompareQ a b) (orderIs (compare a b)) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using rules.countCompareZero
      | succ b => simpa [compare_lt_iff_lt.mpr (Nat.succ_pos b)] using rules.countCompareBelow b
  | succ a ih =>
      cases b with
      | zero => simpa [compare_gt_iff_gt.mpr (Nat.succ_pos a)] using rules.countCompareAbove a
      | succ b =>
          have same : compare (a + 1) (b + 1) = compare a b := by
            rcases lt_trichotomy a b with h | rfl | h
            · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]
            · simp
            · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]
          rw [same]
          exact rules.countCompareSucc a b _ (ih b)

theorem nibbleCompare_answer {x y : Nat} (hx : x < 16) (hy : y < 16) :
    step (nibbleCompareQ x y) (orderIs (compare x y)) :=
  rules.nibbleCompare x y x y _ (rules.nibbleCount x hx) (rules.nibbleCount y hy) (countCompare_answer rules x y)

/-! ## Words -/

theorem addLeft_answer : ∀ (xs : Digits) (c : Nat), Digital xs → step (addQ xs [] c) (wordIs (addD xs [] c))
  | [], 0, _ => by simpa [addD] using rules.addEnd
  | [], c + 1, _ => by simpa [addD] using rules.addCarry c
  | x :: xs, c, digital => by
      have ⟨hx, rest⟩ := digital.cons
      have digit := digitAdd_answer rules hx (show 0 < 16 by norm_num) c
      simpa [addD, digitAdd, split16] using rules.addLeft x xs c _ _ _ digit (addLeft_answer xs _ rest)

theorem addRight_answer : ∀ (ys : Digits) (c : Nat), Digital ys → step (addQ [] ys c) (wordIs (addD [] ys c))
  | [], 0, _ => by simpa [addD] using rules.addEnd
  | [], c + 1, _ => by simpa [addD] using rules.addCarry c
  | y :: ys, c, digital => by
      have ⟨hy, rest⟩ := digital.cons
      have digit := digitAdd_answer rules (show 0 < 16 by norm_num) hy c
      simpa [addD, digitAdd, split16] using rules.addRight y ys c _ _ _ digit (addRight_answer ys _ rest)

/-- **`R16Add` adds**, digit by digit with its carry. -/
theorem add_answer : ∀ (xs ys : Digits) (c : Nat), Digital xs → Digital ys →
    step (addQ xs ys c) (wordIs (addD xs ys c))
  | [], ys, c, _, digital => addRight_answer rules ys c digital
  | xs, [], c, digital, _ => addLeft_answer rules xs c digital
  | x :: xs, y :: ys, c, left, right => by
      have ⟨hx, xs'⟩ := left.cons
      have ⟨hy, ys'⟩ := right.cons
      simpa [addD, digitAdd, split16] using
        rules.addBoth x xs y ys c _ _ _ (digitAdd_answer rules hx hy c) (add_answer xs ys _ xs' ys')

theorem add_digits_answer (a b : Nat) {c : Nat} (hc : c ≤ 1) :
    step (addQ (Nat.digits 16 a) (Nat.digits 16 b) c) (wordIs (Nat.digits 16 (a + b + c))) := by
  simpa [addD_digits a b c hc] using add_answer rules _ _ c (digital_digits a) (digital_digits b)

theorem trimCons_answer {d : Nat} (hd : d < 16) (ds : Digits) : step (trimConsQ d ds) (wordIs (trimCons d ds)) := by
  cases ds with
  | nil =>
      cases d with
      | zero => simpa [trimCons] using rules.trimConsEnd 0 0 _ (rules.nibbleCount 0 hd) (rules.trimZeroZero 0)
      | succ n =>
          simpa [trimCons] using rules.trimConsEnd (n + 1) (n + 1) _ (rules.nibbleCount _ hd) (rules.trimZeroSucc n _)
  | cons e es => simpa [trimCons] using rules.trimConsMore d e es

/-- **`R16Sub` subtracts** a word no longer than the minuend, with its keep flag. -/
theorem sub_answer : ∀ (xs ys : Digits) (k : Nat), Digital xs → Digital ys → ys.length ≤ xs.length →
    step (subQ xs ys k) (wordIs (subD xs ys k))
  | [], [], k, _, _, _ => by simpa [subD] using rules.subEnd k
  | [], _ :: _, _, _, _, longer => by simp at longer
  | x :: xs, [], k, left, _, _ => by
      have ⟨hx, xs'⟩ := left.cons
      have digit := digitSub_answer rules hx (show 0 < 16 by norm_num) k
      have rest := sub_answer xs [] ((x + 15 + k - 0) / 16) xs' (fun _ absurd => by simp at absurd) (by simp)
      have trimmed := trimCons_answer rules (Nat.mod_lt (x + 15 + k - 0) (by norm_num)) (subD xs [] ((x + 15 + k - 0) / 16))
      simpa [subD, digitSub, split16] using rules.subLeft x xs k _ _ _ _ digit rest trimmed
  | x :: xs, y :: ys, k, left, right, lengths => by
      have ⟨hx, xs'⟩ := left.cons
      have ⟨hy, ys'⟩ := right.cons
      have digit := digitSub_answer rules hx hy k
      have rest := sub_answer xs ys ((x + 15 + k - y) / 16) xs' ys' (by simpa using lengths)
      have trimmed := trimCons_answer rules (Nat.mod_lt (x + 15 + k - y) (by norm_num)) (subD xs ys ((x + 15 + k - y) / 16))
      simpa [subD, digitSub, split16] using rules.subBoth x xs y ys k _ _ _ _ digit rest trimmed

theorem sub_digits_answer {a b : Nat} (h : b ≤ a) :
    step (subQ (Nat.digits 16 a) (Nat.digits 16 b) 1) (wordIs (Nat.digits 16 (a - b))) := by
  have lengths : (Nat.digits 16 b).length ≤ (Nat.digits 16 a).length :=
    (Nat.digits_length_le_iff (by norm_num) b).mpr
      (lt_of_le_of_lt h ((Nat.digits_length_le_iff (by norm_num) a).mp le_rfl))
  simpa [subD_digits a b h] using sub_answer rules _ _ 1 (digital_digits a) (digital_digits b) lengths

theorem shift_answer (ds : Digits) : step (shiftQ ds) (wordIs (shiftD ds)) := by
  cases ds with
  | nil => simpa [shiftD] using rules.shiftEmpty
  | cons d ds => simpa [shiftD] using rules.shiftMore d ds

theorem mulCount_answer (a n : Nat) :
    step (mulCountQ (Nat.digits 16 a) n) (wordIs (Nat.digits 16 (a * n))) := by
  induction n with
  | zero => simpa using rules.mulCountZero (Nat.digits 16 a)
  | succ n ih =>
      have sum := add_digits_answer rules a (a * n) (c := 0) (by norm_num)
      have same : a + a * n + 0 = a * (n + 1) := by ring
      rw [same] at sum
      exact rules.mulCountSucc _ n _ _ ih sum

/-- **`R16Mul` multiplies.** -/
theorem mul_answer (a b : Nat) : step (mulQ (Nat.digits 16 a) (Nat.digits 16 b)) (wordIs (Nat.digits 16 (a * b))) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
      rcases Nat.eq_zero_or_pos b with rfl | positive
      · simpa using rules.mulEnd (Nat.digits 16 a)
      · rw [digits_of_pos positive]
        have higher := ih (b / 16) (Nat.div_lt_self positive (by norm_num))
        have low := mulCount_answer rules a (b % 16)
        have shifted := shift_answer rules (Nat.digits 16 (a * (b / 16)))
        rw [shiftD_digits] at shifted
        have sum := add_digits_answer rules (a * (b % 16)) (16 * (a * (b / 16))) (c := 0) (by norm_num)
        have same : a * (b % 16) + 16 * (a * (b / 16)) + 0 = a * b := by
          conv_rhs => rw [← Nat.mod_add_div b 16]
          ring
        rw [same] at sum
        exact rules.mulDigit _ _ _ _ _ _ _ _ higher (rules.nibbleCount _ (Nat.mod_lt _ (by norm_num))) low shifted sum

theorem ofCount_answer (n : Nat) : step (ofCountQ n) (wordIs (Nat.digits 16 n)) := by
  induction n with
  | zero => simpa using rules.ofCountZero
  | succ n ih =>
      have sum := add_digits_answer rules n 0 (le_refl 1)
      simp only [Nat.digits_zero, Nat.add_zero] at sum
      exact rules.ofCountSucc n _ _ ih sum

/-! ## Orders -/

/-- **`R16Compare` compares words as numbers**: the most significant difference decides. -/
theorem compare_answer : ∀ (xs ys : Digits), Digital xs → Digital ys → step (compareQ xs ys) (orderIs (cmpD xs ys))
  | [], [], _, _ => by simpa [cmpD] using rules.compareEmpty
  | [], y :: ys, _, _ => by simpa [cmpD] using rules.compareShorter y ys
  | x :: xs, [], _, _ => by simpa [cmpD] using rules.compareLonger x xs
  | x :: xs, y :: ys, left, right => by
      have ⟨hx, xs'⟩ := left.cons
      have ⟨hy, ys'⟩ := right.cons
      have high := compare_answer xs ys xs' ys'
      refine rules.compareDigits x xs y ys (cmpD xs ys) _ high ?_
      cases same : cmpD xs ys with
      | eq => simpa [cmpD, same] using rules.compareThenEq x y _ (nibbleCompare_answer rules hx hy)
      | lt => simpa [cmpD, same] using rules.compareThenLt x y
      | gt => simpa [cmpD, same] using rules.compareThenGt x y

theorem compare_digits_answer (a b : Nat) :
    step (compareQ (Nat.digits 16 a) (Nat.digits 16 b)) (orderIs (compare a b)) := by
  simpa [cmpD_digits] using compare_answer rules _ _ (digital_digits a) (digital_digits b)

/-- **`R16Lex` compares words lexicographically**: the first difference decides, and a prefix comes first. -/
theorem lex_answer : ∀ (xs ys : Digits), Digital xs → Digital ys → step (lexQ xs ys) (orderIs (lexD xs ys))
  | [], [], _, _ => by simpa [lexD] using rules.lexEmpty
  | [], y :: ys, _, _ => by simpa [lexD] using rules.lexShorter y ys
  | x :: xs, [], _, _ => by simpa [lexD] using rules.lexLonger x xs
  | x :: xs, y :: ys, left, right => by
      have ⟨hx, xs'⟩ := left.cons
      have ⟨hy, ys'⟩ := right.cons
      refine rules.lexDigits x xs y ys (compare x y) _ (nibbleCompare_answer rules hx hy) ?_
      cases same : compare x y with
      | eq => simpa [lexD, same] using rules.lexThenEq xs ys _ (lex_answer xs ys xs' ys')
      | lt => simpa [lexD, same] using rules.lexThenLt xs ys
      | gt => simpa [lexD, same] using rules.lexThenGt xs ys

/-! ## Division -/

/-- **`R16DigitDiv` divides by repeated subtraction.** By zero it answers the quotient zero and the dividend, as
natural-number division does. -/
theorem digitDiv_answer (r w : Nat) :
    step (digitDivQ (Nat.digits 16 r) (Nat.digits 16 w)) (digitDivIs (r / w) (Nat.digits 16 (r % w))) := by
  rcases Nat.eq_zero_or_pos w with rfl | positive
  · simpa using rules.digitDivByZero (Nat.digits 16 r)
  induction r using Nat.strong_induction_on with
  | _ r ih =>
      obtain ⟨y, ys, shape⟩ : ∃ y ys, Nat.digits 16 w = y :: ys := ⟨_, _, digits_of_pos positive⟩
      rw [shape]
      refine rules.digitDivBy _ y ys (compare r w) _ (shape ▸ compare_digits_answer rules r w) ?_
      rcases lt_or_ge r w with below | above
      · rw [compare_lt_iff_lt.mpr below, (div_mod_of_lt below).1, (div_mod_of_lt below).2]
        exact rules.digitDivThenLt _ _
      · have notBelow : compare r w ≠ .lt := by
          rw [Ne, compare_lt_iff_lt]; omega
        have rest := sub_digits_answer rules above
        rw [shape] at rest
        have smaller := ih (r - w) (by omega)
        rw [shape] at smaller
        rw [(div_mod_of_le positive above).1, (div_mod_of_le positive above).2]
        exact rules.digitDivThenGe _ _ _ _ _ _ notBelow rest smaller

/-- **`R16DivMod` divides with remainder**, one digit of the dividend at a time from its high end. By zero it answers
the quotient zero and the dividend. -/
theorem divMod_answer (a b : Nat) :
    step (divModQ (Nat.digits 16 a) (Nat.digits 16 b)) (divIs (Nat.digits 16 (a / b)) (Nat.digits 16 (a % b))) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | positive
      · simpa using rules.divModEnd (Nat.digits 16 b)
      rw [digits_of_pos positive]
      have higher := ih (a / 16) (Nat.div_lt_self positive (by norm_num))
      have hx : a % 16 < 16 := Nat.mod_lt _ (by norm_num)
      have partial_ := trimCons_answer rules hx (Nat.digits 16 (a / 16 % b))
      rw [trimCons_digits _ _ hx] at partial_
      have digit := digitDiv_answer rules (a % 16 + 16 * (a / 16 % b)) b
      have split := split_answer rules ((a % 16 + 16 * (a / 16 % b)) / b)
      have small : (a % 16 + 16 * (a / 16 % b)) / b < 16 := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · exact (div_digit_step hx hb).2.2
      rw [Nat.mod_eq_of_lt small] at split
      have quotient := trimCons_answer rules small (Nat.digits 16 (a / 16 / b))
      rw [trimCons_digits _ _ small] at quotient
      have result := rules.divModDigit _ _ _ _ _ _ _ _ _ _ _ higher partial_ digit split quotient
      have whole : a % 16 + 16 * (a / 16) = a := Nat.mod_add_div a 16
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa [whole] using result
      · obtain ⟨q, m, -⟩ := div_digit_step (m := a / 16) hx hb
        rw [whole] at q m
        rw [q, m]
        convert result using 3

/-! ## The only answers -/

variable (deterministic : ∀ {source target other : Pattern}, step source target → step source other → target = other)
include deterministic

theorem add_iff (a b : Nat) {c : Nat} (hc : c ≤ 1) (answer : Pattern) :
    step (addQ (Nat.digits 16 a) (Nat.digits 16 b) c) answer ↔ answer = wordIs (Nat.digits 16 (a + b + c)) :=
  ⟨fun found => deterministic found (add_digits_answer rules a b hc), fun same => same ▸ add_digits_answer rules a b hc⟩

theorem sub_iff {a b : Nat} (h : b ≤ a) (answer : Pattern) :
    step (subQ (Nat.digits 16 a) (Nat.digits 16 b) 1) answer ↔ answer = wordIs (Nat.digits 16 (a - b)) :=
  ⟨fun found => deterministic found (sub_digits_answer rules h), fun same => same ▸ sub_digits_answer rules h⟩

theorem mul_iff (a b : Nat) (answer : Pattern) :
    step (mulQ (Nat.digits 16 a) (Nat.digits 16 b)) answer ↔ answer = wordIs (Nat.digits 16 (a * b)) :=
  ⟨fun found => deterministic found (mul_answer rules a b), fun same => same ▸ mul_answer rules a b⟩

theorem divMod_iff (a b : Nat) (answer : Pattern) :
    step (divModQ (Nat.digits 16 a) (Nat.digits 16 b)) answer ↔
      answer = divIs (Nat.digits 16 (a / b)) (Nat.digits 16 (a % b)) :=
  ⟨fun found => deterministic found (divMod_answer rules a b), fun same => same ▸ divMod_answer rules a b⟩

theorem compare_iff (a b : Nat) (answer : Pattern) :
    step (compareQ (Nat.digits 16 a) (Nat.digits 16 b)) answer ↔ answer = orderIs (compare a b) :=
  ⟨fun found => deterministic found (compare_digits_answer rules a b),
    fun same => same ▸ compare_digits_answer rules a b⟩

theorem lex_iff {xs ys : Digits} (left : Digital xs) (right : Digital ys) (answer : Pattern) :
    step (lexQ xs ys) answer ↔ answer = orderIs (lexD xs ys) :=
  ⟨fun found => deterministic found (lex_answer rules xs ys left right),
    fun same => same ▸ lex_answer rules xs ys left right⟩

theorem ofCount_iff (n : Nat) (answer : Pattern) :
    step (ofCountQ n) answer ↔ answer = wordIs (Nat.digits 16 n) :=
  ⟨fun found => deterministic found (ofCount_answer rules n), fun same => same ▸ ofCount_answer rules n⟩


namespace Controls

omit deterministic rules

/-- **Closure alone fixes no answer**: the full relation is closed under every rule, and relates a sum to a wrong
word. The answers are the only ones for a deterministic relation (`add_iff`). -/
theorem full_relation_closed : Rules (fun _ _ => True) := by constructor <;> intros <;> trivial

theorem full_relation_wrong_sum : (fun _ _ : Pattern => True) (addQ [15] [1] 0) (wordIs [1]) := trivial

/-- The sum the rules compute for `15 + 1` is the word of sixteen, `[0, 1]`. -/
example : Nat.digits 16 (15 + 1 + 0) = [0, 1] := by norm_num

/-- A word is not its digits read the other way round: `[1, 0]` is no word of sixteen (it has a high zero). -/
example : Nat.digits 16 16 ≠ [1, 0] := by norm_num

end Controls

end Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic

#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.add_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.divMod_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.mul_iff
