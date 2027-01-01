module

public import Init.Data.List.Lemmas
public import Init.Data.List.Perm

/-!
# Compiling character predicates with a finite set of exceptions

A table records one default answer and a list of symbols for which
the answer is reversed. The union of two exception lists suffices for
every Boolean operation. After removing duplicates and testing the
remaining symbols, the list is shortest among tables with this default.

The alphabet is arbitrary. Membership must mean equality of symbols.
A different comparison on the same alphabet need not license this code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.CharacterClass

universe u

structure Table (α : Type u) where
  other : Bool
  exceptions : List α

variable {α : Type u} [DecidableEq α]

def Table.test (t : Table α) (c : α) : Bool :=
  t.other != t.exceptions.contains c

def Table.complement (t : Table α) : Table α :=
  { t with other := !t.other }

def Table.combine (f : Bool → Bool → Bool) (a b : Table α) : Table α :=
  let defaultValue := f a.other b.other
  let support := (a.exceptions ++ b.exceptions).eraseDups
  ⟨defaultValue, support.filter fun c => f (a.test c) (b.test c) != defaultValue⟩

theorem Table.exception (t : Table α) (c : α) :
    c ∈ t.exceptions ↔ t.test c ≠ t.other := by
  simp only [test]
  cases h : t.exceptions.contains c <;> cases t.other <;>
    simp_all

theorem Table.outside (t : Table α) {c : α} (h : c ∉ t.exceptions) :
    t.test c = t.other := by
  simp [test, h]

theorem Table.test_complement (t : Table α) (c : α) :
    t.complement.test c = !t.test c := by
  simp only [test, complement]
  cases t.other <;> cases t.exceptions.contains c <;> rfl

theorem Table.support (f : Bool → Bool → Bool) (a b : Table α) (c : α) :
    c ∈ (a.combine f b).exceptions ↔ f (a.test c) (b.test c) ≠ f a.other b.other := by
  simp only [combine, List.mem_filter, List.mem_eraseDups, List.mem_append, bne_iff_ne]
  refine ⟨And.right, fun different => ⟨?_, different⟩⟩
  by_cases left : c ∈ a.exceptions
  · exact .inl left
  right
  apply Decidable.byContradiction
  intro absent
  exact different (by rw [a.outside left, b.outside absent])

theorem Table.test_combine (f : Bool → Bool → Bool) (a b : Table α) (c : α) :
    (a.combine f b).test c = f (a.test c) (b.test c) := by
  have eq := ((a.combine f b).exception c).symm.trans (Table.support f a b c)
  change (a.combine f b).test c ≠ f a.other b.other ↔ _ at eq
  revert eq
  cases (a.combine f b).test c <;> cases f (a.test c) (b.test c) <;>
    cases f a.other b.other <;> decide

private theorem unique (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, unique _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Table.least (f : Bool → Bool → Bool) (a b candidate : Table α)
    (defaultValue : candidate.other = f a.other b.other)
    (same : ∀ c, candidate.test c = f (a.test c) (b.test c)) :
    (a.combine f b).exceptions.length ≤ candidate.exceptions.length := by
  have distinct : (a.combine f b).exceptions.Nodup := (unique _).filter _
  apply distinct.length_le_of_subset
  intro c present
  rw [candidate.exception, same, defaultValue]
  exact (Table.support f a b c).mp present

/-- A source predicate that reads the character only through
a finite list of constants, equality and Boolean operations. -/
inductive Predicate (α : Type u) where
  | one (symbol : α)
  | among (symbols : List α)
  | neg (p : Predicate α)
  | binary (op : Bool → Bool → Bool) (p q : Predicate α)

def Predicate.eval (c : α) : Predicate α → Bool
  | .one a => decide (c = a)
  | .among xs => decide (c ∈ xs)
  | .neg p => !p.eval c
  | .binary op p q => op (p.eval c) (q.eval c)

def Predicate.compile : Predicate α → Table α
  | .one a => ⟨false, [a]⟩
  | .among xs => ⟨false, xs.eraseDups⟩
  | .neg p => p.compile.complement
  | .binary op p q => p.compile.combine op q.compile

theorem Predicate.correct (p : Predicate α) (c : α) :
    p.compile.test c = p.eval c := by
  induction p with
  | one a => simp [compile, Table.test, eval]
  | among xs => simp [compile, Table.test, eval]
  | neg p ih => simp only [compile, Table.test_complement, eval, ih]
  | binary op p q ih jh => simp only [compile, Table.test_combine, eval, ih, jh]

/-- On an unbounded alphabet the default is forced by the function.
For a finite alphabet the minimum depends on which side is stored. -/
theorem forced_default (spare : ∀ xs : List α, ∃ c, c ∉ xs) (a b : Table α)
    (same : ∀ c, a.test c = b.test c) : a.other = b.other := by
  obtain ⟨c, out⟩ := spare (a.exceptions ++ b.exceptions)
  simp only [List.mem_append, not_or] at out
  exact (a.outside out.1).symm.trans ((same c).trans (b.outside out.2))

theorem finite_choice :
    let a : Table Bool := ⟨false, [true, false]⟩
    let b : Table Bool := ⟨true, []⟩
    (∀ c, a.test c = b.test c) ∧ b.exceptions.length < a.exceptions.length := by
  exact ⟨fun c => by cases c <;> decide, by decide⟩

end Mettapedia.GSLT.Parsing.CharacterClass
