module

public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# Correlated choices at two positions

A row records two results delivered by one successful choice. Reading the
columns on separate visits can combine answers from different rows. This
file compares the two finite traces, with one segment per outer visit.
Any retained state is part of every observation.

The rows are taken after formation and before any quotient on duplicate
instructions. Questions about membership, occurrence counts and first
answers have different admission conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.CorrelatedRead

open Mettapedia.GSLT.Contracts.OccurrenceObservers
open ObservationQualified ObservationQualified.Applicability ObservationQualified.RegionRecipes

local notation "Answers" => Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace

variable {A B State : Type}

inductive Plan where
  | together
  | separate

def together (rows : List (A × B)) : Answers (A × B) := rows.map fun r => [r]

def separate (rows : List (A × B)) : Answers (A × B) :=
  rows.map fun x => rows.map fun y => (x.1, y.2)

def run (plan : Plan) (input : List (A × B) × State) : Answers (A × B) × State :=
  match plan with
  | .together => (together input.1, input.2)
  | .separate => (separate input.1, input.2)

theorem one_visit (rows : List (A × B)) : (together rows).flatten = rows := by
  induction rows with
  | nil => rfl
  | cons _ _ ih =>
    simp [together] at ih ⊢
    exact ih

theorem combinations (rows : List (A × B)) :
    (separate rows).flatten.length = rows.length * rows.length := by
  suffices ∀ xs : List (A × B),
      (xs.map fun x => rows.map fun y => (x.1,y.2)).flatten.length =
        xs.length * rows.length from this rows
  intro xs
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem same_first (rows : List (A × B)) :
    observe .first (separate rows) = observe .first (together rows) := by
  cases rows <;> rfl

theorem same_count (rows : List (A × B)) :
    observe .count (separate rows) = observe .count (together rows) ↔ rows.length ≤ 1 := by
  change (separate rows).flatten.length = (together rows).flatten.length ↔ _
  rw [combinations,one_visit]
  constructor
  · intro eq
    by_contra! h
    have := Nat.mul_le_mul_right rows.length (show 2 ≤ rows.length by omega)
    omega
  · intro h
    rcases (show rows.length = 0 ∨ rows.length = 1 by omega) with hz | ho <;> simp [*]

theorem exact_at (rows : List (A × B)) (d : Demand) :
    observe d (separate rows) = observe d (together rows) ↔
      (covers d .count = true → rows.length ≤ 1) := by
  constructor
  · intro eq need
    exact (same_count rows).mp ((determines_iff d .count).mpr need _ _ eq)
  · intro ok
    by_cases need : covers d .count = true
    · have h := ok need
      cases rows with
      | nil => rfl
      | cons a xs =>
        cases xs with
        | nil => rfl
        | cons b ys => simp at h
    · have first : covers .first d = true := by cases d <;> simp_all [covers]
      exact (determines_iff .first d).mpr first _ _ (same_first rows)

/-- All observations below the requested demand may be used later. -/
theorem plans (possible : Set (List (A × B) × State)) (d : Demand) :
    Plan.separate ∈ available run (run .together) (boundary (run .together) d).future possible ↔
      ∀ input ∈ possible, covers d .count = true → input.1.length ≤ 1 := by
  constructor
  · intro ok input mem need
    exact (same_count input.1).mp (congrArg Prod.fst (ok mem ⟨.count,need⟩))
  · intro ok input mem
    apply (boundary (run (A := A) (B := B) (State := State) .together) d).sufficient
    exact Prod.ext ((exact_at input.1 d).mpr (ok input mem)) rfl

open Mettapedia.Machines.AnswerCardinality (Grade Allows Refines refines_iff_probes)

/-- For the five occurrence grades the only separating size is two.
No materialized answer list is needed to check the guard. -/
def permits (d : Demand) (grade : Grade) : Bool :=
  decide (¬ (covers d .count = true ∧ Allows grade 2))

theorem permits_iff (d : Demand) (grade : Grade) :
    permits d grade = true ↔ (covers d .count = true → Refines grade .optional) := by
  rw [permits,decide_eq_true_eq]
  constructor
  · intro test count
    apply (refines_iff_probes ..).mpr
    intro n key allowed
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by simpa using key) with rfl | rfl | rfl
    · decide
    · decide
    · exact (test ⟨count,allowed⟩).elim
  · intro small bad
    exact (by decide : ¬ Allows .optional 2) (small bad.1 2 bad.2)

/-- The guard is complete when the only available evidence about the
input is the grade. A concrete two-row input witnesses every refusal. -/
theorem grade_test [Nonempty A] [Nonempty B] [Nonempty State] (d : Demand) (grade : Grade) :
    Plan.separate ∈ available run (run .together) (boundary (run .together) d).future
      {input : List (A × B) × State | Allows grade input.1.length} ↔
      permits d grade = true := by
  rw [plans]
  constructor
  · intro safe
    obtain ⟨x⟩ := ‹Nonempty A›
    obtain ⟨y⟩ := ‹Nonempty B›
    obtain ⟨s⟩ := ‹Nonempty State›
    rw [permits,decide_eq_true_eq]
    rintro ⟨count,two⟩
    exact (by decide : ¬ (2 ≤ 1)) (safe ([(x,y),(x,y)],s) two count)
  · intro allowed input evidence count
    exact (permits_iff ..).mp allowed count _ evidence

/-- Which pairs can be obtained, irrespective of how many times? -/
def membership (A B State : Type) : RegionObservations.Family (Answers (A × B) × State) where
  Question := A × B
  Answer _ := Prop × State
  read pair result := (pair ∈ result.1.flatten, result.2)

def Rectangular (rows : List (A × B)) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, (x.1,y.2) ∈ rows

theorem pair_iff {pair : A × B} {rows : List (A × B)} :
    pair ∈ (separate rows).flatten ↔
      ∃ x ∈ rows, ∃ y ∈ rows, (x.1,y.2) = pair := by
  simp [separate,List.mem_flatten]

theorem retained {pair : A × B} {rows : List (A × B)} (present : pair ∈ rows) :
    pair ∈ (separate rows).flatten :=
  pair_iff.mpr ⟨pair,present,pair,present,rfl⟩

theorem no_invention (rows : List (A × B)) :
    (∀ pair ∈ (separate rows).flatten, pair ∈ rows) ↔ Rectangular rows := by
  constructor
  · exact fun sound x hx y hy => sound _ (pair_iff.mpr ⟨x,hx,y,hy,rfl⟩)
  · intro closed pair seen
    obtain ⟨x,hx,y,hy,rfl⟩ := pair_iff.mp seen
    exact closed x hx y hy

theorem membership_plans (possible : Set (List (A × B) × State)) :
    Plan.separate ∈ available run (run .together) (membership A B State) possible ↔
      ∀ input ∈ possible, Rectangular input.1 := by
  constructor
  · intro valid input mem
    apply (no_invention _).mp
    intro p seen
    have same : (p ∈ (separate input.1).flatten) = (p ∈ (together input.1).flatten) :=
      congrArg Prod.fst (valid mem p)
    rw [one_visit] at same
    exact same.mp seen
  · intro closed input mem p
    have same : (p ∈ (separate input.1).flatten) = (p ∈ (together input.1).flatten) := by
      rw [one_visit]
      exact propext ⟨(no_invention _).mpr (closed input mem) p,retained⟩
    exact Prod.ext same rfl

/-- When both operands inherit a single choice, the two columns can
be separated for membership precisely when that choice is unique
among the answers present. Repeated occurrences are still allowed. -/
theorem diagonal {rows : List (A × A)} (aligned : ∀ r ∈ rows, r.1 = r.2) :
    Rectangular rows ↔ ∀ x ∈ rows, ∀ y ∈ rows, x.1 = y.1 := by
  constructor
  · intro closed x hx y hy
    exact (aligned _ (closed x hx y hy)).trans (aligned y hy).symm
  · intro unique x hx y hy
    rw [unique x hx y hy]
    exact hy

theorem repeated :
    let rows := [(3,3),(3,3)]
    Rectangular rows ∧ observe .count (separate rows) ≠ observe .count (together rows) := by
  dsimp only
  constructor
  · simp [Rectangular]
  · decide

theorem competing :
    let rows := [(none,none),(some "Par",some "Par")]
    (∀ r ∈ rows, r ∈ (separate rows).flatten) ∧
    (none, some "Par") ∈ (separate rows).flatten ∧
    (none, some "Par") ∉ rows ∧
    observe .first (separate rows) = observe .first (together rows) := by
  exact ⟨fun _ h => retained h,by decide,by decide,same_first _⟩

end Mettapedia.GSLT.Dynamics.CorrelatedRead

