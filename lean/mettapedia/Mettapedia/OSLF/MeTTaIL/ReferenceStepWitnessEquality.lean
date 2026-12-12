module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! # Decidable equality of source derivation witnesses -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

mutual
def witnessEq : (a b : Witness) → Decidable (a = b)
  | .base xs, .base ys =>
    if h : xs = ys then isTrue (by rw [h]) else isFalse (by intro eq; cases eq; exact h rfl)
  | .rule i xs ps, .rule j ys qs =>
    if h : i = j ∧ xs = ys then
      match witnessListEq ps qs with
      | isTrue rest => isTrue (by rw [h.1, h.2, rest])
      | isFalse rest => isFalse (by intro eq; cases eq; exact rest rfl)
    else isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl⟩)
  | .premiseStep a x b c, .premiseStep a' x' b' c' =>
    if h : x = x' ∧ b = b' ∧ c = c' then
      match witnessEq a a' with
      | isTrue first => isTrue (by rw [first, h.1, h.2.1, h.2.2])
      | isFalse first => isFalse (by intro eq; cases eq; exact first rfl)
    else isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl,rfl⟩)
  | .forAll xs, .forAll ys =>
    match witnessListEq xs ys with
    | isTrue fields => isTrue (by rw [fields])
    | isFalse fields => isFalse (by intro eq; cases eq; exact fields rfl)
  | .base _, .rule .. | .base _, .premiseStep .. | .base _, .forAll _
  | .rule .., .base _ | .rule .., .premiseStep .. | .rule .., .forAll _
  | .premiseStep .., .base _ | .premiseStep .., .rule .. | .premiseStep .., .forAll _
  | .forAll _, .base _ | .forAll _, .rule .. | .forAll _, .premiseStep .. => isFalse (by intro eq; cases eq)

def witnessListEq : (a b : List Witness) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro eq; cases eq)
  | x :: xs, y :: ys =>
    match witnessEq x y, witnessListEq xs ys with
    | isTrue head, isTrue tail => isTrue (by rw [head, tail])
    | isFalse head, _ => isFalse (by intro eq; cases eq; exact head rfl)
    | _, isFalse tail => isFalse (by intro eq; cases eq; exact tail rfl)
end

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
