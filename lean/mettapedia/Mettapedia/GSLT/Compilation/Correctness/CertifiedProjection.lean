module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Lean.Elab.BuiltinNotation
import all Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
import all Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.Parsing.PresentationExprSemantics
import all Init.Data.String.Basic
import all Init.Data.String.Slice
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.Nat.ToString
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.String

/-!
# Projection of a replayed derivation

The numeral on a production label is read on a character list. The
equation includes invalid numerals and the scanner's underscore rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open Mettapedia
open ModuleGrammar Notation
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue Atom)

def toNatK (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ (cs.all fun c => c.isDigit || c == '_') ∧ ¬ ['_', '_'] <:+: cs ∧ cs.head? ≠ some '_' ∧
      cs.getLast? ≠ some '_' then
    some (Nat.ofDigitChars 10 (cs.filter (· != '_')) 0)
  else none

theorem toNat?_ofList (cs : List Char) : (String.ofList cs).toNat? = toNatK cs := by
  unfold toNatK
  simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  split
  · rename_i h
    rw [String.toNat?_eq_some_ofDigitChars, String.toList_ofList]
    rw [String.isNat_iff, String.toList_ofList]
    refine ⟨?_, h.2⟩
    intro empty
    apply h.1
    rw [← String.toList_ofList (l := cs), empty]
    rfl
  · rename_i h
    apply String.toNat?_eq_none
    rw [Bool.eq_false_iff]
    intro isNat
    rw [String.isNat_iff, String.toList_ofList] at isNat
    refine h ⟨?_, isNat.2⟩
    rintro rfl
    exact isNat.1 rfl

def scopeK (identifier : String) : Option Nat :=
  toNatK (identifier.toList.reverse.takeWhile (fun c => c != '#')).reverse

theorem scope?_eq : ScopedString.scope? = scopeK := by
  funext identifier
  rw [ScopedString.scope?, scopeK, toNat?_ofList]


section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

deriving instance Lean.ToExpr for GroundedValue
deriving instance Lean.ToExpr for Atom

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens root | throwError "bad projected tree"
  return Lean.toExpr t

theorem dollar (s : String) : s.startsWith "$" = (s.toList.head? == some '$') := by
  apply Bool.eq_iff_iff.mpr
  rw [String.startsWith_string_iff, beq_iff_eq]
  constructor
  · rintro ⟨t,h⟩
    rw [← h]
    rfl
  · intro h
    obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp h
    exact ⟨t,ht.symm⟩

theorem projected : project reader.grammar.action tokens root = some tree := by
  rw [← parser_eq]
  change project (fun s => grammar.interpret s) tokens root = some tree
  unfold Format.interpret
  rw [scope?_eq]
  simp only [dollar]
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
