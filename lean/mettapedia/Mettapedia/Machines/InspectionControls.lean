module

public import Mettapedia.Machines.LibraryInspection

/-!
# Exact cuts, multiple faults, and legal coordinated changes
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Inspection.Controls

open VariableCells (answer addresses)

def either (m : Bool → Bool) := m false || m true
def both (m : Bool → Bool) := m false && m true
def blank (_ : Bool) := false
def one (b i : Bool) := decide (i = b)

theorem one_protects (b : Bool) : Protects Set.univ either (one b) {b} := by
  intro m _ fixed
  have yes : m b = true := (fixed b (Finset.mem_singleton_self _)).symm.trans (by simp [one])
  cases b <;> simp [either, one, yes]

theorem one_sensitive (b : Bool) : Sensitive Set.univ either (one b) b := by
  refine ⟨blank, Set.mem_univ _, ?_, ?_⟩
  · intro j ne
    simp [one, blank, ne]
  · cases b <;> decide

/-- Each of two accepting inputs has a one-probe certificate. No
single adaptive program attains both bounds. -/
theorem incompatible (q : Program Bool Bool Bool) (ok : Correct Set.univ either q) :
    ∃ b, 2 ≤ (addresses (one b) q).length := by
  have must (b : Bool) : b ∈ addresses (one b) q :=
    List.mem_toFinset.mp (required (reads_protect ok (Set.mem_univ _)) (one_sensitive b))
  cases q with
  | pure _ => exact (List.not_mem_nil (must true)).elim
  | read first next =>
    refine ⟨!first, ?_⟩
    have read := must (!first)
    rw [VariableCells.addresses_read, List.length_cons]
    rw [VariableCells.addresses_read, List.mem_cons] at read
    have visited := read.resolve_left (by cases first <;> decide)
    exact Nat.succ_le_succ (List.length_pos_of_mem visited)

/-- Two faults hide each other. Every single-cell edit keeps the
answer, but agreement on the empty set cannot justify reuse. -/
theorem coordinated_change :
    (∀ i, ¬ Sensitive Set.univ both blank i) ∧ ¬ Protects Set.univ both blank ∅ := by
  constructor
  · rintro i ⟨edited, _, same, different⟩
    apply different
    cases i
    · have h := same true (by decide)
      simp [both, blank, show edited true = false from h.symm]
    · have h := same false (by decide)
      simp [both, blank, show edited false = false from h.symm]
  · intro enough
    have impossible := enough (fun _ => true) (Set.mem_univ _) (by simp)
    contradiction

end Mettapedia.Machines.ReadOnlyQuery.Inspection.Controls

namespace Mettapedia.Machines.LibraryInspection.Controls

open Mettapedia.Logic.TierZero
open QMetagraph.Library DeclarationSlice
open VariableCells (addresses answer)

def rows : List Row :=
  [⟨[], []⟩, ⟨[], []⟩, ⟨[0, 0], [1]⟩, ⟨[], []⟩, ⟨[2], []⟩]

def page (i : Nat) := i / 2

def inspect (i x : Nat) (args : List Nat) : Bool :=
  x == i + 10 && args == (if i == 2 then [10, 10, 11] else if i == 4 then [12] else [])

def stored (f : Nat) : Data Nat := fun i =>
  if page i = f then some (i + 10) else none

/-- Two operands read the same declaration. Declaration 1 supplies an
environment dependency, and 3 shares a page without being required. -/
theorem packing :
    blocks rows {4} = {0, 1, 2, 4} ∧ logical rows {4} = {0, 2, 4} ∧
    frames page rows {4} = {0, 1, 2} ∧ verifyFrames inspect page rows {4} stored = true := by
  decide +kernel

theorem three (other : ReadOnlyQuery.Program Nat (Data Nat) Bool)
    (ok : ReadOnlyQuery.Inspection.Correct Set.univ (verifyFrames inspect page rows {4}) other) :
    (addresses stored (query inspect page rows {4})).length = 3 ∧
      3 ≤ (addresses stored other).length := by
  have count : (addresses stored (query inspect page rows {4})).length = 3 := by
    rw [reads_once, plan_length, packing.2.2.1]
    decide
  exact ⟨count, count ▸ optimal inspect page rows {4} packing.2.2.2 other ok⟩

theorem missing_dependency :
    verifyFrames inspect page rows {4} (fun f i => if i = 1 then none else stored f i) = false ∧
    verifyFrames inspect page rows {4} (fun f i => if i = 3 then none else stored f i) = true ∧
    verifyFrames inspect page rows {7} stored = false := by decide +kernel

end Mettapedia.Machines.LibraryInspection.Controls
