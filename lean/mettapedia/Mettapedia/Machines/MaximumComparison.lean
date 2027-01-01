module

public import Mettapedia.Machines.ComparisonCount
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# An exact lower bound for selecting a best occurrence

A strategy sees only ternary comparisons, including equality. Its next
pair may depend on all earlier replies. On every input, the comparisons
must connect the positions. Otherwise all scores in one component can be
raised above the answer without changing a single reply.

The argument applies when the family of inputs permits this change.
It does not charge for evaluating the candidates, or bound strategies
that can read absolute score values or exploit prior order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MaximumComparison

open ReadOnlyQuery

variable {I A R : Type} [LinearOrder R]

abbrev Strategy (I : Type) := Program (I × I) Ordering I

def table (rank : A → R) (input : I → A) (q : I × I) : Ordering :=
  compareOfLessAndEq (rank (input q.1)) (rank (input q.2))

def Correct (rank : A → R) (p : Strategy I) : Prop :=
  ∀ input : I → A, ∀ i, rank (input i) ≤ rank (input (run (table rank input) p).answer)

/-- For each threshold there is a uniform regrading which preserves
all pairwise observations and puts every affected entry above it. -/
def CanRaise (rank : A → R) : Prop :=
  ∀ a, ∃ f : A → A, (∀ b, rank a < rank (f b)) ∧
    ∀ x y, (rank (f x) < rank (f y) ↔ rank x < rank y) ∧
           (rank (f x) = rank (f y) ↔ rank x = rank y)

private theorem component {rank : A → R} (raise : CanRaise rank) (p : Strategy I)
    (correct : Correct rank p) (input : I → A) (bits : I → Bool)
    (same : ∀ q ∈ (run (table rank input) p).reads.map Prod.fst, bits q.1 = bits q.2) :
    ComparisonStrength.Binary.constant bits := by
  let best := (run (table rank input) p).answer
  obtain ⟨f, above, preserves⟩ := raise (input best)
  let changed (i : I) := if bits i = bits best then input i else f (input i)
  have agrees : Agrees (table rank changed) (run (table rank input) p).reads := by
    intro obs member
    have pair := same obs.1 (List.mem_map_of_mem member)
    rw [← run_agrees (table rank input) p obs member]
    have rel := preserves (input obs.1.1) (input obs.1.2)
    by_cases h : bits obs.1.2 = bits best
    · simp [table, changed, pair, h]
    · simp [table, changed, pair, h, compareOfLessAndEq, rel.1, rel.2]
  have equal (i : I) : bits i = bits best := by
    by_contra differs
    have top := correct changed i
    rw [run_eq_of_agrees _ _ p agrees] at top
    change rank (changed i) ≤ rank (changed best) at top
    simp only [changed, ite_eq_right differs, ite_true] at top
    exact (not_le.mpr (above (input i))) top
  exact fun i j => (equal i).trans (equal j).symm

/-- This bound includes paths with ties, repeated queries and self-comparisons. -/
theorem lower [Fintype I] {rank : A → R} (raise : CanRaise rank)
    (p : Strategy I) (correct : Correct rank p) (input : I → A) :
    Fintype.card I ≤ (run (table rank input) p).reads.length + 1 := by
  simpa only [List.length_map] using
    ComparisonStrength.Binary.lower (run (table rank input) p).answer
      ((run (table rank input) p).reads.map Prod.fst) (component raise p correct input)

theorem raise_nat : CanRaise (fun n : Nat => n) := by
  intro a
  exact ⟨fun n => a + 1 + n, fun n => by dsimp; omega, fun x y => by dsimp; omega⟩

end Mettapedia.Machines.MaximumComparison
