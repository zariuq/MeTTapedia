module

public import Mettapedia.GSLT.Compilation.Correctness.DependentCalls
public import Mettapedia.Data.ScopedString

/-!
# Literal free names in a dependent movement

A rigid name is typed at its declared sort. Freshness tests compare
the spelling, even across different sorts. Lambda binders are still
ordinary de Bruijn variables and do not enter this support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-- The length separates the word from the sort. Authored operators
starting with two dollars have a third dollar in the representation. -/
def nominalHead (sort word : String) : String :=
  ScopedString.encode word.toList.length
    (String.ofList ('$' :: '$' :: 'n' :: (word.toList ++ sort.toList)))

def nominalName? (label : String) : Option String := do
  let '$' :: '$' :: 'n' :: chars := label.toList | none
  let width ← ScopedString.scope? label
  return String.ofList (chars.take width)

private theorem body (sort word : String) :
    (nominalHead sort word).toList =
      '$' :: '$' :: 'n' :: (word.toList ++ sort.toList ++ ("#" ++ Nat.repr word.toList.length).toList) := by
  simp [nominalHead,ScopedString.encode]

@[simp] theorem wordAt (sort word : String) : nominalName? (nominalHead sort word) = some word := by
  unfold nominalName?
  rw [body]
  simp [nominalHead,List.append_assoc]

@[simp] theorem literal (label : String) : nominalName? (Pattern.literalHead label) = none := by
  unfold Pattern.literalHead
  split
  · simp [nominalName?]
  · rename_i h
    unfold nominalName?
    split
    · rename_i xs eq
      exact False.elim (h _ eq)
    · rfl

theorem private_head (sort word label : String) :
    nominalHead sort word ≠ Pattern.literalHead label := by
  intro same
  have wrong := congrArg nominalName? same
  simp at wrong

theorem sortAt {a b x y : String} (same : nominalHead a x = nominalHead b y) :
    a = b ∧ x = y := by
  have words := congrArg nominalName? same
  rw [wordAt,wordAt] at words
  obtain rfl := Option.some.inj words
  have names := (ScopedString.encode_equal_iff ..).mp same
  have chars : a.toList = b.toList := by simpa using congrArg String.toList names.2
  exact ⟨by simpa using congrArg String.ofList chars,rfl⟩

/-- Registration is checked before a free leaf may be read at this sort. -/
def nominal? (e : Entry) (sort word : String) : Option String := do
  let label := nominalHead sort word
  let op ← constructor e label
  guard (op.before.arity = 0)
  return label

def headWords : DeclName → List String
  | .str .anonymous name => (nominalName? name).toList
  | _ => []

def words : {n : Nat} → Term n → List String
  | _,.var _ | _,.head _ => []
  | _,.const c => headWords c
  | _,.pi a b | _,.sigma a b => words a ++ words b
  | _,.id a x y => words a ++ words x ++ words y
  | _,.app a b | _,.pair a b => words a ++ words b
  | _,.lam x | _,.fst x | _,.snd x | _,.refl x => words x

theorem words_rename {n m : Nat} (x : Term n) (ρ : Fin n → Fin m) :
    words (rename ρ x) = words x := by
  induction x generalizing m <;> simp [words,rename, *]

@[simp] theorem free_word {n : Nat} (s x : String) :
    words (n := n) (.const (Lean.Name.mkSimple (nominalHead s x))) = [x] := by
  simp [words,headWords]

@[simp] theorem constructor_word {n : Nat} (s : String) :
    words (n := n) (.const (Lean.Name.mkSimple (Pattern.literalHead s))) = [] := by
  simp [words,headWords]

#print axioms private_head
#print axioms sortAt
#print axioms words_rename

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
