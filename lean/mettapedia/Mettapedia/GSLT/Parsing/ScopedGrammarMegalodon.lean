module

public import Mettapedia.GSLT.Parsing.ScopedGrammarLatest
public import Mettapedia.GSLT.Parsing.ScopedGrammarAliases

/-!
# Megalodon's notation profile

The language profile specifies which productions are installed and
which priorities are reserved. These are different data. In particular
the nonassociative notation for exponentiation is installed at 790,
while the initial reservation at 790 is for right infixes. Projection
names have a built-in postfix interpretation before table lookup.

The short fixity names below identify operator classes. The operand
tests describe Megalodon's Pratt calls. They do not add lexical forms
to its source language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Megalodon

open KeyedParserDispatch (Phase Key)
open Mettapedia.GSLT.Readers.MM0.Math (Prec)

inductive Alias
  | yfx | xfy | fy | yf
  deriving DecidableEq, Repr

def Alias.fixity : Alias → Fixity
  | .yfx => .left
  | .xfy => .right
  | .fy => .pre
  | .yf => .postfix

/-- Only left infix decreases the inclusive right bound. The
right-associative case recurs at the same inclusive level. Its left
operand has already been parsed, just as for nonassociative infix. -/
theorem operands_at {a : Alias} {p : Nat} (valid : megalodon.allows a.fixity.owner p) :
    emit megalodon a.fixity p =
      match a with
      | .yfx => some ⟨some (.num p),some (.num (p-1))⟩
      | .xfy => some ⟨some (.num p),some (.num p)⟩
      | .fy => some ⟨none,some (.num p)⟩
      | .yf => some ⟨some (.num p),none⟩ := by
  have positive := (admitted.mp valid).1
  rw [emit,ite_eq_left valid]
  cases p with
  | zero => omega
  | succ p => cases a <;> rfl

theorem plain_as_left (p : Nat) :
    emit megalodon .plain p = emit megalodon .left p := by
  unfold emit
  rfl

theorem at_one {p : Nat} {owner : Class} (valid : megalodon.allows owner p) :
    (request 1).allows (.operator (.num p)) = false ∧
    (request 1).allows .juxtaposition = true ∧
    (request 0).allows .juxtaposition = false := by
  refine ⟨?_,rfl,rfl⟩
  have := (admitted.mp valid).1
  apply Bool.eq_false_iff.mpr
  intro allowed
  have := (precision 1 p).mp allowed
  omega

/-- The initial reservations are deliberately independent of the
operator metadata in the lookup table. -/
def initial (cat : String) : Stacks String String where
  buckets key :=
    if key = ⟨cat,.leading,some "fun"⟩ then [⟨.binder,["=>"]⟩]
    else if key = ⟨cat,.leading,some "forall"⟩ then [⟨.binder,[","]⟩]
    else if key = ⟨cat,.trailing,some "->"⟩ then [⟨.operator .right 800,["->"]⟩]
    else if key = ⟨cat,.trailing,some "^"⟩ then [⟨.operator .plain 790,["^"]⟩]
    else []
  counts key := if key.1.1 = cat ∧ (key.1.2 = 800 ∨ key.1.2 = 790) ∧ key.2 = .right then 1 else 0

def start (cat : String) : Machine String String := ⟨initial cat,[]⟩

theorem initial_safe (cat : String) : (start cat).Safe := by
  change Separated (initial cat)
  intro k a b left right
  have ha : a = .right := Classical.byContradiction fun no => by simp [initial,no] at left
  have hb : b = .right := Classical.byContradiction fun no => by simp [initial,no] at right
  exact ha.trans hb.symm

theorem remains_safe {cat : String} {events : List (Event String String)} {z : Machine String String}
    (ok : run megalodon (start cat) events = .ok z) : z.Safe :=
  (initial_safe cat).run ok

def projection (name : String) : Bool :=
  match name.toList with
  | '_' :: digit :: rest => digit.isDigit && rest.all Char.isDigit
  | _ => false

theorem projection_iff (name : String) :
    projection name ↔ ∃ ds, name.toList = '_' :: ds ∧ ds ≠ [] ∧ ∀ c ∈ ds, c.isDigit := by
  unfold projection
  generalize name.toList = cs
  cases cs with
  | nil => simp
  | cons c cs =>
    by_cases h : c = '_'
    · subst c
      cases cs <;> simp [List.all_eq_true]
    · simp [h]

def lookupToken (t : Live String String) (key : Key String) : Option (Bucket String) :=
  match key.phase,key.token with
  | .trailing,some n =>
    if projection n then some ⟨.operator .postfix 1,[n]⟩ else t.entries key
  | _,_ => t.entries key

theorem projection_wins (t : Live String String) (cat name : String) (ok : projection name) :
    lookupToken t ⟨cat,.trailing,some name⟩ = some ⟨.operator .postfix 1,[name]⟩ := by
  simp [lookupToken,ok]

theorem ordinary (t : Live String String) (cat name : String) (no : projection name = false) :
    lookupToken t ⟨cat,.trailing,some name⟩ =
      t.entries ⟨cat,.trailing,some name⟩ := by
  simp [lookupToken,no]

theorem leading (t : Live String String) (cat name : String) :
    lookupToken t ⟨cat,.leading,some name⟩ = t.entries ⟨cat,.leading,some name⟩ := rfl

end Mettapedia.GSLT.Parsing.ScopedGrammar.Megalodon
