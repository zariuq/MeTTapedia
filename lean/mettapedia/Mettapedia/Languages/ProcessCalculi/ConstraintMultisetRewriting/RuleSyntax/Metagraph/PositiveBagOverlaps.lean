module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence
public import Mathlib.Data.Multiset.Dedup

/-! # Critical overlaps with positive reads and lower bounds on the entry bag
Takes reserve distinct occurrences. Reads may coincide with one another
but not with a take. Lower bounds inspect the whole entry bag, including
the atoms about to be consumed. The reduction to ordinary bag rules is
only for endpoints: the extra occurrences are witnesses, not writes. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps
open Relation
open Mettapedia.Logic.Relation (Confluent)
abbrev Bag (A : Type) := Multiset A
variable {A : Type} [DecidableEq A]

structure Law (A : Type) where
  take : List A
  read : List A
  atLeast : List A
  make : List A
  deriving DecidableEq, Repr

/-- Each repeated item in atLeast raises the required entry multiplicity
by one. Read tests, in contrast, are existential in the residual bag. -/
def Runs (r : Law A) (s t : Bag A) : Prop :=
  ∃ residual : Bag A, s = (r.take : Bag A) + residual ∧ t = (r.make : Bag A) + residual ∧
    (∀ a ∈ r.read, a ∈ residual) ∧ (r.atLeast : Bag A) ≤ s

def Step (rs : List (Law A)) (s t : Bag A) := ∃ r ∈ rs, Runs r s t

def reserve (r : Law A) : List A := r.read.dedup ++ r.atLeast.diff (r.take ++ r.read.dedup)
def lower (r : Law A) : GroundBagConfluence.Rule A := (r.take ++ reserve r,r.make ++ reserve r)

private theorem read_le (xs : List A) (rest : Bag A) :
    (↑xs.dedup : Bag A) ≤ rest ↔ ∀ a ∈ xs, a ∈ rest := by
  rw [← Multiset.coe_dedup,Multiset.le_iff_subset (Multiset.nodup_dedup _)]
  simp [Multiset.subset_iff]

/-- At each value the least necessary number is the larger of the
entry threshold and the number taken plus one if this value is read. -/
theorem minimum_count (r : Law A) (a : A) :
    ((lower r).1 : Bag A).count a =
      max (r.take.count a + (if a ∈ r.read then 1 else 0)) (r.atLeast.count a) := by
  simp only [lower,reserve,Multiset.coe_count,List.count_append,List.count_diff,List.count_dedup]
  omega

theorem reserve_exact (r : Law A) (rest : Bag A) :
    (reserve r : Bag A) ≤ rest ↔ (∀ a ∈ r.read, a ∈ rest) ∧ (r.atLeast : Bag A) ≤ (r.take : Bag A)+rest := by
  rw [← read_le]
  simp only [Multiset.le_iff_count,Multiset.count_add,Multiset.coe_count,reserve,List.count_append,List.count_diff]
  constructor
  · intro h
    exact ⟨fun a => by have := h a; omega,fun a => by have := h a; omega⟩
  · rintro ⟨ls,hs⟩ a; have := ls a; have := hs a; omega

theorem runs_exact (r : Law A) (s t : Bag A) : Runs r s t ↔
    ∃ remainder : Bag A, s = ((lower r).1 : Bag A)+remainder ∧ t = ((lower r).2 : Bag A)+remainder := by
  constructor
  · rintro ⟨res,rfl,rfl,reads,guard⟩
    obtain ⟨extra,h⟩ := Multiset.le_iff_exists_add.mp ((reserve_exact ..).mpr ⟨reads,guard⟩)
    exact ⟨extra,by simp [lower,← Multiset.coe_add,add_assoc,h],by simp [lower,← Multiset.coe_add,add_assoc,h]⟩
  · rintro ⟨extra,rfl,rfl⟩
    obtain ⟨reads,guard⟩ := (reserve_exact r ((reserve r : Bag A)+extra)).mp (by simpa using Multiset.zero_le extra)
    exact ⟨(reserve r : Bag A)+extra,by simp [lower,← Multiset.coe_add,add_assoc],
      by simp [lower,← Multiset.coe_add,add_assoc],reads,by simpa [lower,← Multiset.coe_add,add_assoc] using guard⟩

theorem step_exact (rs : List (Law A)) (s t : Bag A) :
    Step rs s t ↔ GroundBagConfluence.Step (rs.map lower) s t := by
  unfold Step GroundBagConfluence.Step
  simp only [List.mem_map]
  constructor
  · rintro ⟨r,active,h⟩
    exact ⟨lower r,⟨r,active,rfl⟩,(runs_exact ..).mp h⟩
  · rintro ⟨_,⟨r,active,rfl⟩,h⟩
    exact ⟨r,active,(runs_exact ..).mpr h⟩

def ranked (w : A → Nat) (rs : List (Law A)) := rs.all fun r =>
  decide (GroundBagConfluence.score w r.make < GroundBagConfluence.score w r.take)

theorem ranks_agree (w : A → Nat) (rs : List (Law A)) :
    GroundBagConfluence.decreasesBy w (rs.map lower) = ranked w rs := by
  simp [ranked,GroundBagConfluence.decreasesBy,lower,GroundBagConfluence.score,Function.comp_def]; rfl

def check (w : A → Nat) (rs : List (Law A)) := GroundBagConfluence.checkBy w (rs.map lower)

theorem check_exact (w : A → Nat) (rs : List (Law A)) :
    check w rs = true ↔ ranked w rs = true ∧ Confluent (Step rs) := by
  have rel : Step rs = GroundBagConfluence.Step (rs.map lower) := funext₂ fun a b => propext (step_exact rs a b)
  rw [rel,check,GroundBagConfluence.check_by_exact,ranks_agree]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps
