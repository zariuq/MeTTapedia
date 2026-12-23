module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers

/-!
# A test of every inference, made in portions

What the general theorems ask of a definition are tests of its inferences, one by one: `fits`, `untested`. For a
definition with hundreds of inferences one theorem for the whole test is too large, because the kernel keeps all that it
has computed until the theorem is done. `testedFrom d test first count` tests the inferences with the numbers `first`,
`first + 1`, …, `count` numbers in all, and `everyReading_iff_portions` puts the portions together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading Position reading readings)

variable {H : Sorts} {d : Declarations H}

/-- Whether the inference at a position is read and passes a test. -/
def testedAt (d : Declarations H) (test : Reading d → Bool) (i : Position d) : Bool :=
  match reading d i with
  | .ok r => test r
  | .error _ => false

/-- Whether the inferences with the numbers `first`, `first + 1`, … are read and pass a test, `count` numbers in all. A
number without an inference counts as passed. -/
def testedFrom (d : Declarations H) (test : Reading d → Bool) (first count : Nat) : Bool :=
  (List.range count).all fun k => if h : first + k < d.rules.length then testedAt d test ⟨first + k, h⟩ else true

theorem testedAt_iff {test : Reading d → Bool} {i : Position d} :
    testedAt d test i = true ↔ ∃ r, reading d i = .ok r ∧ test r = true := by
  unfold testedAt
  cases reading d i with
  | error e => simp
  | ok r => simp

theorem testedFrom_iff {test : Reading d → Bool} {first count : Nat} :
    testedFrom d test first count = true ↔
      ∀ i : Position d, first ≤ i.val → i.val < first + count → testedAt d test i = true := by
  simp only [testedFrom, List.all_eq_true, List.mem_range]
  constructor
  · intro all i low high
    have here := all (i.val - first) (by omega)
    have place : first + (i.val - first) = i.val := by omega
    rw [dite_eq_left (by rw [place]; exact i.isLt)] at here
    convert here using 2
    exact Fin.ext place.symm
  · intro all k small
    split
    · rename_i h
      exact all ⟨first + k, h⟩ (Nat.le_add_right _ _) (Nat.add_lt_add_left small first)
    · rfl

/-- A test of all results of a list of computations, one at a time. -/
private theorem all_mapM {α β ε : Type} (f : α → Except ε β) (test : β → Bool) (xs : List α) :
    (match xs.mapM f with | .ok rs => rs.all test | .error _ => false) = true ↔
      ∀ x ∈ xs, ∃ r, f x = .ok r ∧ test r = true := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases here : f x with
    | error e => simp [bind, Except.bind, here]
    | ok r =>
      cases rest : xs.mapM f with
      | error e =>
        rw [rest] at ih
        simp only [bind, Except.bind, List.forall_mem_cons, here]
        constructor
        · intro impossible; cases impossible
        · intro ⟨_, all⟩; exact absurd (ih.mpr all) (by simp)
      | ok rs =>
        rw [rest] at ih
        simp only [bind, Except.bind, pure, Except.pure, List.all_cons, Bool.and_eq_true, List.forall_mem_cons, here,
          Except.ok.injEq, exists_eq_left']
        exact and_congr Iff.rfl ih

/-- **A definition passes a test exactly when the inference at each position does.** -/
theorem everyReading_iff {test : Reading d → Bool} :
    everyReading d test = true ↔ ∀ i : Position d, testedAt d test i = true := by
  have all := (all_mapM (reading d) test (List.finRange d.rules.length)).trans
    (⟨fun all i => testedAt_iff.mpr (all i (List.mem_finRange i)), fun all i _ => testedAt_iff.mp (all i)⟩ :
      _ ↔ ∀ i : Position d, testedAt d test i = true)
  unfold everyReading readings
  cases computed : (List.finRange d.rules.length).mapM (reading d) with
  | error e => rw [computed] at all; exact all
  | ok rs => rw [computed] at all; exact all

/-- **A test of every inference, made in portions.** -/
theorem everyReading_iff_portions {test : Reading d → Bool} (size portions : Nat)
    (enough : d.rules.length ≤ portions * size) :
    everyReading d test = true ↔ ∀ k < portions, testedFrom d test (k * size) size = true := by
  rw [everyReading_iff]
  constructor
  · intro all k _
    exact testedFrom_iff.mpr fun i _ _ => all i
  · intro all i
    have positive : 0 < size := by
      rcases Nat.eq_zero_or_pos size with none | some
      · have := i.isLt; rw [none, Nat.mul_zero] at enough; omega
      · exact some
    have place := Nat.div_add_mod i.val size
    have rest := Nat.mod_lt i.val positive
    have inside : i.val / size < portions := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt.trans_le enough)
    refine testedFrom_iff.mp (all _ inside) i ?_ ?_
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm]; omega

/-- A definition that passes a test passes every weaker one. -/
theorem everyReading_mono {test weaker : Reading d → Bool} (all : everyReading d test = true)
    (implies : ∀ r, test r = true → weaker r = true) : everyReading d weaker = true :=
  everyReading_iff.mpr fun i => have ⟨r, read, good⟩ := testedAt_iff.mp (everyReading_iff.mp all i)
    testedAt_iff.mpr ⟨r, read, implies r good⟩

/-- `fits` is such a test. -/
theorem fits_eq (d : Declarations H) : fits d = everyReading d fitting := rfl

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
