module

public import Mathlib.Data.String.Basic

/-!
# Constructor heads and operations on syntax

The language may itself declare a constructor named `$eval`. Object
application and an operation on a pattern therefore have distinct heads.
The existing string-labelled syntax stores the following sum injectively.
Only the constructor namespace beginning with two dollars is quoted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Syntax.Pattern

inductive Head where
  | constructor (name : String)
  | eval
  | zip
  | map
  deriving DecidableEq, Repr

@[match_pattern] def zipHead : String := "$$zip"
@[match_pattern] def mapHead : String := "$$map"
@[match_pattern] def evalHead : String := "$$eval"

/-- Embed an authored label. A label in the operation namespace is
quoted once, even if it already begins with several dollars. -/
def literalHead (label : String) : String :=
  match label.toList with
  | '$' :: '$' :: xs => String.ofList ('$' :: '$' :: '$' :: xs)
  | _ => label

def Head.code : Head → String
  | .constructor name => literalHead name
  | .eval => evalHead
  | .zip => zipHead
  | .map => mapHead

def Head.read (s : String) : Head :=
  match s.toList with
  | '$' :: '$' :: '$' :: xs => .constructor (String.ofList ('$' :: '$' :: xs))
  | _ =>
    if s = evalHead then .eval
    else if s = zipHead then .zip
    else if s = mapHead then .map
    else .constructor s

@[simp] theorem Head.read_literalHead (label : String) :
    Head.read (literalHead label) = .constructor label := by
  unfold literalHead
  split
  · rename_i xs h
    have eq : String.ofList ('$' :: '$' :: xs) = label := by rw [← h,String.ofList_toList]
    unfold Head.read
    rw [String.toList_ofList]
    exact congrArg Head.constructor eq
  · rename_i h
    unfold Head.read
    split
    · rename_i xs hx
      exact False.elim (h ('$' :: xs) hx)
    · split
      · next eq => cases eq; exact False.elim (h _ rfl)
      · split
        · next eq => cases eq; exact False.elim (h _ rfl)
        · split
          · next eq => cases eq; exact False.elim (h _ rfl)
          · rfl

@[simp] theorem Head.read_code (h : Head) : Head.read h.code = h := by
  cases h with
  | constructor => exact read_literalHead _
  | _ => rfl

theorem Head.code_injective : Function.Injective Head.code :=
  Function.LeftInverse.injective read_code

theorem literalHead_injective : Function.Injective literalHead := by
  intro a b h
  exact Head.constructor.inj (Head.code_injective (a₁ := .constructor a) (a₂ := .constructor b) h)

theorem literalHead_ordinary (s : String) :
    literalHead s ≠ zipHead ∧ literalHead s ≠ mapHead ∧ literalHead s ≠ evalHead := by
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> have h := Head.read_literalHead s <;> rw [eq] at h
  · change Head.zip = .constructor _ at h; contradiction
  · change Head.map = .constructor _ at h; contradiction
  · change Head.eval = .constructor _ at h; contradiction

/-- Print constructor labels as supplied, including labels that look
exactly like an operation's internal name. -/
def displayHead (s : String) : String :=
  match Head.read s with
  | .constructor x => x
  | .zip => "$zip"
  | .map => "$map"
  | .eval => "$eval"

@[simp] theorem display_literalHead (name : String) : displayHead (literalHead name) = name := by
  simp [displayHead]

example : Head.read "$eval" = .constructor "$eval" ∧
    Head.read (literalHead "$$eval") = .constructor "$$eval" ∧
    Head.read evalHead = .eval := by decide

end Mettapedia.OSLF.MeTTaIL.Syntax.Pattern
