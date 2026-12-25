module

public import Mettapedia.Computability.RegularLanguages.Regex

/-!
# Regular expressions with sets of letters and difference

A page of syntax describes its words by sets of letters, and it can leave out the words of a second expression.
Mathlib's regular expressions have no difference, and a set of letters cannot be mapped to another alphabet like a
literal. So these expressions are a type of their own. Every expression over literals and the wildcard is one of them,
with the same language (`ofRegex`).

A derivative asks of a letter only to which of the sets it belongs. So letters that no set tells apart have the same
derivative (`derivative_alike`), and a matcher can read classes of letters.
-/

@[expose] public section

set_option autoImplicit false

open scoped Computability

namespace Mettapedia.Computability.RegularLanguages

universe u

/-- A regular expression over sets of letters. `minus a b` has the words of `a` that are not words of `b`. -/
inductive GeneralizedRegex (α : Type u) where
  | zero
  | epsilon
  | letters (set : α → Bool)
  | plus (a b : GeneralizedRegex α)
  | comp (a b : GeneralizedRegex α)
  | star (a : GeneralizedRegex α)
  | minus (a b : GeneralizedRegex α)

namespace GeneralizedRegex
variable {α : Type u}

/-- The words of an expression. -/
def language : GeneralizedRegex α → Language α
  | .zero => 0
  | .epsilon => 1
  | .letters set => {w | ∃ a, set a = true ∧ w = [a]}
  | .plus a b => a.language + b.language
  | .comp a b => a.language * b.language
  | .star a => a.language∗
  | .minus a b => {w | w ∈ a.language ∧ w ∉ b.language}

/-- Whether the empty word belongs to the expression. -/
def nullable : GeneralizedRegex α → Bool
  | .zero | .letters _ => false
  | .epsilon | .star _ => true
  | .plus a b => a.nullable || b.nullable
  | .comp a b => a.nullable && b.nullable
  | .minus a b => a.nullable && !b.nullable

theorem nullable_correct (x : GeneralizedRegex α) : x.nullable = true ↔ [] ∈ x.language := by
  induction x with
  | zero => simp [nullable, language]
  | epsilon => simp [nullable, language]
  | letters set =>
    change false = true ↔ ∃ a, set a = true ∧ ([] : List α) = [a]
    simp
  | plus a b ha hb => rw [nullable, Bool.or_eq_true_iff, language, Language.mem_add, ha, hb]
  | comp a b ha hb =>
    rw [nullable, Bool.and_eq_true_iff, language, Language.mem_mul, ha, hb]
    constructor
    · rintro ⟨one, two⟩
      exact ⟨[], one, [], two, rfl⟩
    · rintro ⟨u, one, v, two, same⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp same
      exact ⟨one, two⟩
  | star a _ => exact ⟨fun _ => Language.nil_mem_kstar _, fun _ => rfl⟩
  | minus a b ha hb =>
    change (a.nullable && !b.nullable) = true ↔ [] ∈ a.language ∧ [] ∉ b.language
    rw [Bool.and_eq_true_iff, ha, Bool.not_eq_true', ← Bool.not_eq_true, hb]

/-- What the words of an expression still need after the letter `a`. -/
def derivative (a : α) : GeneralizedRegex α → GeneralizedRegex α
  | .zero | .epsilon => .zero
  | .letters set => if set a then .epsilon else .zero
  | .plus x y => .plus (x.derivative a) (y.derivative a)
  | .comp x y =>
    if x.nullable then .plus (.comp (x.derivative a) y) (y.derivative a) else .comp (x.derivative a) y
  | .star x => .comp (x.derivative a) (.star x)
  | .minus x y => .minus (x.derivative a) (y.derivative a)

/-- **The derivative has the words of the expression that begin with the letter, without it.** -/
theorem derivative_language (a : α) (x : GeneralizedRegex α) :
    (x.derivative a).language = leftDerivative a x.language := by
  classical
  induction x with
  | zero => exact (leftDerivative_zero a).symm
  | epsilon => exact (leftDerivative_one a).symm
  | letters set =>
    rw [language, leftDerivative_letters, derivative]
    split <;> rfl
  | plus x y hx hy => rw [derivative, language, language, leftDerivative_add, hx, hy]
  | comp x y hx hy =>
    by_cases empty : x.nullable = true
    · simp only [derivative, language, leftDerivative_mul, ite_eq_left empty, hx, hy,
        ite_eq_left ((nullable_correct x).mp empty)]
    · have absent : [] ∉ x.language := fun member => empty ((nullable_correct x).mpr member)
      simp only [derivative, language, leftDerivative_mul, ite_eq_right empty, ite_eq_right absent, hx, add_zero]
  | star x hx => simp only [derivative, language, leftDerivative_kstar, hx]
  | minus x y hx hy =>
    ext w
    change w ∈ (x.derivative a).language ∧ w ∉ (y.derivative a).language ↔ a :: w ∈ x.language ∧ a :: w ∉ y.language
    rw [hx, hy, mem_leftDerivative, mem_leftDerivative]

/-- Match an entire word, letter by letter. -/
def fullMatch : GeneralizedRegex α → List α → Bool
  | x, [] => x.nullable
  | x, a :: rest => fullMatch (x.derivative a) rest

theorem fullMatch_correct (x : GeneralizedRegex α) (word : List α) : x.fullMatch word = true ↔ word ∈ x.language := by
  induction word generalizing x with
  | nil => exact nullable_correct x
  | cons a rest ih => rw [fullMatch, ih, derivative_language, mem_leftDerivative]

/-! ## Classes of letters -/

/-- No set of the expression tells the two letters apart. -/
def Alike (a b : α) : GeneralizedRegex α → Prop
  | .zero | .epsilon => True
  | .letters set => set a = set b
  | .plus x y | .comp x y | .minus x y => x.Alike a b ∧ y.Alike a b
  | .star x => x.Alike a b

theorem Alike.refl (a : α) : ∀ x : GeneralizedRegex α, x.Alike a a
  | .zero | .epsilon => trivial
  | .letters _ => rfl
  | .plus x y | .comp x y | .minus x y => ⟨refl a x, refl a y⟩
  | .star x => refl a x

theorem derivative_alike {a b : α} : ∀ {x : GeneralizedRegex α}, x.Alike a b → x.derivative a = x.derivative b
  | .zero, _ | .epsilon, _ => rfl
  | .letters _, alike => by rw [derivative, derivative, show _ = _ from alike]
  | .plus x y, ⟨hx, hy⟩ | .comp x y, ⟨hx, hy⟩ | .minus x y, ⟨hx, hy⟩ => by
      simp only [derivative, derivative_alike hx, derivative_alike hy]
  | .star x, alike => by simp only [derivative, derivative_alike (x := x) alike]

/-- A derivative has no new sets. -/
theorem Alike.derivative {a b : α} (c : α) : ∀ {x : GeneralizedRegex α}, x.Alike a b → (x.derivative c).Alike a b
  | .zero, _ | .epsilon, _ => trivial
  | .letters set, _ => by
      rw [GeneralizedRegex.derivative]
      split <;> trivial
  | .plus _ _, ⟨hx, hy⟩ | .minus _ _, ⟨hx, hy⟩ => ⟨hx.derivative c, hy.derivative c⟩
  | .comp x y, ⟨hx, hy⟩ => by
      rw [GeneralizedRegex.derivative]
      split
      · exact ⟨⟨hx.derivative c, hy⟩, hy.derivative c⟩
      · exact ⟨hx.derivative c, hy⟩
  | .star x, alike => ⟨Alike.derivative (x := x) c alike, alike⟩

/-! ## The expressions over literals and the wildcard -/

/-- An expression over literals and the wildcard. -/
def ofRegex [DecidableEq α] : Regex α → GeneralizedRegex α
  | .zero => .zero
  | .epsilon => .epsilon
  | .char atom => .letters atom.accepts
  | .plus p q => .plus (ofRegex p) (ofRegex q)
  | .comp p q => .comp (ofRegex p) (ofRegex q)
  | .star p => .star (ofRegex p)

theorem ofRegex_language [DecidableEq α] (p : Regex α) :
    (ofRegex p).language = Mettapedia.Computability.RegularLanguages.language p := by
  induction p with
  | zero | epsilon => rfl
  | char atom =>
    ext w
    cases atom with
    | literal expected =>
      change (∃ a, decide (expected = a) = true ∧ w = [a]) ↔ w = [expected]
      simp
    | any =>
      change (∃ a, true = true ∧ w = [a]) ↔ ∃ a, w = [a]
      simp
  | plus p q hp hq => exact congrArg₂ (· + ·) hp hq
  | comp p q hp hq => exact congrArg₂ (· * ·) hp hq
  | star p hp => exact congrArg (·∗) hp

/-! ## An example -/

namespace Controls

/-- Names of letters, but not the name `if`. -/
def names : GeneralizedRegex Char :=
  .minus (.comp (.letters Char.isAlpha) (.star (.letters Char.isAlpha)))
    (.comp (.letters (· == 'i')) (.letters (· == 'f')))

theorem iff_is_a_name : "iff".toList ∈ names.language := (fullMatch_correct _ _).mp (by decide +kernel)

theorem if_is_no_name : "if".toList ∉ names.language := fun member =>
  absurd ((fullMatch_correct _ _).mpr member) (by decide +kernel)

/-- `a` and `b` belong to the same sets, but `f` does not. -/
theorem alike : names.Alike 'a' 'b' ∧ ¬ names.Alike 'a' 'f' := by
  simp only [names, Alike]
  decide +kernel
end Controls
end GeneralizedRegex

end Mettapedia.Computability.RegularLanguages
