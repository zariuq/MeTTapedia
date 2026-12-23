module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Declarations

/-!
# An effective family with strictly growing providers

The table at index n contains the numerals below n. It is made by a
bounded iteration whose bound is the index, so the family itself has no
final table. A fact is first present at the successor of its numeral.
The theory, the relation, the sort of the numerals and their two
constructors can have any names.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

/-- Induction on the index, valid even when a step may reject its input. -/
theorem iterate_eq (step : Nat → Atom → Decode Atom) (initial : Atom) (state : Nat → Atom)
    (start : state 0 = initial)
    (advance : ∀ i, step i (state i) = .ok (state (i+1))) (n : Nat) :
    iterate step initial n = .ok (state n) := by
  induction n with
  | zero => rw [iterate,start]
  | succ n ih =>
    rw [iterate,ih]
    exact advance n

theorem natural_number (i : Nat) : SourceOperands.natural (number i) = .ok i := by
  simp [SourceOperands.natural,number,pure,Except.pure]

namespace GrowingTable

/-- The names in a growing table: the theory, its relation, and the sort
of the numerals with its two constructors. -/
structure Names where
  theory : String
  relation : String
  sort : String
  zero : String
  succ : String
  deriving DecidableEq, Repr

variable (ν : Names)

def numeral : Nat → Atom
  | 0 => .expression [text ν.zero]
  | n+1 => .expression [text ν.succ,numeral n]

theorem numeral_injective : Function.Injective (numeral ν) := by
  intro i
  induction i with
  | zero =>
    intro j eq
    cases j <;> simp [numeral] at eq ⊢
  | succ i ih =>
    intro j eq
    cases j with
    | zero => simp [numeral] at eq
    | succ j =>
      apply congrArg Nat.succ
      apply ih
      simpa only [numeral,Atom.expression.injEq,List.cons.injEq,and_true,true_and] using eq

def row (n : Nat) := Atom.expression [.symbol "tuple",numeral ν n]

def rows (n : Nat) := (List.range n).map (row ν)

def table (n : Nat) := Atom.expression (.symbol "relation-table" :: text ν.relation ::
  .expression [.symbol "sorts",text ν.sort] :: rows ν n)

theorem rows_succ (n : Nat) : rows ν (n+1) = rows ν n ++ [row ν n] := by
  simp [rows,List.range_succ]

theorem append (n : Nat) : appendField (table ν n) (row ν n) = .ok (table ν (n+1)) := by
  rw [table,table,rows_succ]
  rfl

theorem present (k n : Nat) : row ν k ∈ rows ν n ↔ k < n := by
  constructor
  · intro inside
    obtain ⟨i,atIndex,eq⟩ := List.mem_map.mp inside
    have same : i = k := numeral_injective ν (by simpa [row] using eq)
    exact same ▸ List.mem_range.mp atIndex
  · exact fun lt => List.mem_map_of_mem (List.mem_range.mpr lt)

theorem first_appearance (k : Nat) : row ν k ∉ rows ν k ∧ ∀ n ≥ k+1, row ν k ∈ rows ν n := by
  exact ⟨fun h => (Nat.lt_irrefl k) ((present ν k k).mp h),
    fun n larger => (present ν k n).mpr larger⟩

#print axioms first_appearance

end GrowingTable
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
