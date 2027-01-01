module

public import Mettapedia.Machines.BinderTarget

/-!
# Sharp read bounds for checking a substitution against a target

The target and the plan are fixed before the input row arrives. The
only charged operation is asking for a term at one coordinate of that
row. The checker can use the solution of the target problem repeatedly.
It need not read the entire row when the proposed answer is impossible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans.Target

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.ReadOnlyQuery (Program)
open ReadOnlyQuery.Equality

variable {H : Type} [DecidableEq H]

def ask (n : Nat) (p : Plan H) (goal : Term H) : Program Nat (Term H) Bool :=
  match solve n p goal with
  | none => .pure false
  | some center => scan Images.same center (keys n p).dedup

def minimum (n : Nat) (p : Plan H) (goal : Term H) (row : Row H) : Nat :=
  match solve n p goal with
  | none => 0
  | some _ => if Images.same (image n p row) goal then (keys n p).dedup.length else 1

variable {n : Nat} {p : Plan H} {goal : Term H} {row : Row H}

theorem outside (failed : solve n p goal = none) (σ : Row H) : image n p σ ≠ goal := by
  intro eq
  have yes := complete eq
  simp [failed] at yes

theorem checks_target (n : Nat) (p : Plan H) (goal : Term H) :
    Checks (image n p) goal (ask n p goal) := by
  unfold ask
  cases h : solve n p goal with
  | none => exact (impossible (outside h)).1
  | some center => exact check (precise n p) Images.same Images.same_iff (found h)

theorem at_list (args : List (Term H)) (depth : Nat) (body goal : Term H) :
    (ReadOnlyQuery.run (slots args) (ask args.length (prepare depth body) goal)).answer ↔
      fill args depth body = goal := by
  rw [checks_target,← query_answer,from_body]

local instance distinctTerms : Nontrivial (Term H) := ⟨.idx 0,.idx 1,by nofun⟩

/-- At each row, some correct test attains the stated number and
no correct test has a lower cost there. -/
theorem pointwise (n : Nat) (p : Plan H) (goal : Term H) (row : Row H) :
    let cost := minimum n p goal row
    (∃ q, Checks (image n p) goal q ∧ (ReadOnlyQuery.run row q).reads.length = cost) ∧
    ∀ q, Checks (image n p) goal q → cost ≤ (ReadOnlyQuery.run row q).reads.length := by
  dsimp only [minimum]
  cases solved : solve n p goal with
  | none => exact ⟨⟨_,(impossible (outside solved)).1,rfl⟩,fun _ _ => Nat.zero_le _⟩
  | some center =>
    by_cases valid : image n p row = goal
    · have eq := (Images.same_iff ..).mpr valid
      simp only [eq,↓reduceIte]
      obtain ⟨achieve,must⟩ :=
        positive (precise n p) Images.same Images.same_iff (found solved) valid
      exact ⟨⟨_,check (precise n p) Images.same Images.same_iff (found solved),achieve⟩,must⟩
    · have miss := mt (Images.same_iff (image n p row) goal).mp valid
      simp only [ite_eq_right miss]
      exact negative (precise n p) Images.same Images.same_iff (found solved) valid

/-- The scan is worst-case optimal, including the case of a target
with no possible construction. -/
theorem worst_case (n : Nat) (p : Plan H) (goal : Term H)
    (other : Program Nat (Term H) Bool) (ok : Checks (image n p) goal other) :
    ∃ hard, ∀ row, (ReadOnlyQuery.run row (ask n p goal)).reads.length ≤
      (ReadOnlyQuery.run hard other).reads.length := by
  unfold ask
  cases h : solve n p goal with
  | none => exact ⟨Term.idx,fun _ => Nat.zero_le _⟩
  | some center =>
    have must := (positive (precise n p) Images.same Images.same_iff (found h) (found h)).2 other ok
    exact ⟨center,fun _ => (scan_limit ..).trans must⟩

/-- A single test minimizes reads at every input exactly in these
cases. The condition is decidable before any input is supplied. -/
theorem uniform (n : Nat) (p : Plan H) (goal : Term H) :
    (∃ q, Best (image n p) goal q) ↔
      (solve n p goal).isNone ∨ (keys n p).dedup.length ≤ 1 := by
  cases h : solve n p goal with
  | none => exact iff_of_true ⟨_,impossible (outside h)⟩ (.inl rfl)
  | some center =>
    simp only [Option.isNone_some,Bool.false_eq_true,false_or]
    exact simultaneous (precise n p) Images.same Images.same_iff (found h)

end Mettapedia.Machines.Delayed.BindingTrees.Plans.Target
