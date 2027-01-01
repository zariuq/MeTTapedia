module

public import Mettapedia.Machines.Step.StableRunsCost
public import Mettapedia.Languages.MeTTa.PeTTa.LibTransform

/-!
# Restoring the order of a match after edits

Ranks are stable occurrence identities in increasing entry order.
Equal atoms can occupy different ranks. A new occurrence is past the
entry cut. Removing an older occurrence puts its rank in the journal,
in any enumeration order. Appending that journal to the survivors recovers a
permutation, which suffices for a bag and can change an effectful future.

A scan need only sort the removed portion, then merge the two ordered
runs. The result below counts key comparisons for that reconstruction.
The rank-to-atom function retains the old contents for the lifetime of
the reader. Mutable positions after compaction are not ranks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.EntryOrder

open Mettapedia.Machines.Step
open Mettapedia.Machines.Step.StableRuns

structure Window where
  live : List ℕ
  lost : List ℕ
  deriving DecidableEq

def keep (cut : ℕ) (s : Window) := s.live.filter (fun r => decide (r < cut))

/-- Each deletion names the actual position occupied by the rank.
Newly appended rows need not be logged on removal. -/
inductive Edit (cut : ℕ) : Window → Window → Prop
  | add {s x} (late : cut ≤ x) : Edit cut s ⟨s.live ++ [x],s.lost⟩
  | remove {l x r lost} : Edit cut ⟨l ++ x :: r,lost⟩
      ⟨l ++ r,if x < cut then x :: lost else lost⟩
  | enumerate {retained} {a b : List ℕ} (same : a.Perm b) : Edit cut ⟨retained,a⟩ ⟨retained,b⟩

def Aligned (cut : ℕ) (xs : List ℕ) (s : Window) : Prop :=
  Ordered id (keep cut s) ∧ (keep cut s ++ s.lost).Perm xs

variable {cut : ℕ} {s t : Window} {xs : List ℕ}

theorem opening (ordered : Ordered id xs) (early : ∀ i ∈ xs, i < cut) :
    Aligned cut xs ⟨xs,[]⟩ := by
  have before : keep cut ⟨xs,[]⟩ = xs :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (early i hi)
  simp [Aligned, before, ordered]

theorem Aligned.step (prior : Aligned cut xs s) (edit : Edit cut s t) : Aligned cut xs t := by
  obtain ⟨ordered,perm⟩ := prior
  cases edit with
  | add late =>
    simpa [Aligned,keep,List.filter_append,not_lt.mpr late] using
      And.intro ordered perm
  | enumerate same => exact ⟨ordered,(List.Perm.append_left _ same.symm).trans perm⟩
  | @remove l x r lost =>
    by_cases h : x < cut
    · simp [Ordered,keep,List.filter_append,h,List.pairwise_append] at ordered
      constructor
      · simp [Ordered,keep,List.filter_append,List.pairwise_append]
        exact ⟨ordered.1,ordered.2.1.2,fun a ha b => (ordered.2.2 a ha b).2⟩
      · apply List.Perm.trans _ perm
        simp only [keep,List.filter_append,List.filter_cons,h,decide_true,↓reduceIte,
          List.append_assoc,List.cons_append]
        exact List.Perm.append_left _ List.perm_middle
    · simpa [Aligned,keep,List.filter_append,h] using And.intro ordered perm

theorem Aligned.after (prior : Aligned cut xs s) (edits : Relation.ReflTransGen (Edit cut) s t) :
    Aligned cut xs t := by
  induction edits with
  | refl => exact prior
  | tail _ e ih => exact ih.step e

def rebuild (cut : ℕ) (s : Window) : List ℕ × ℕ := refresh id (keep cut s) s.lost

theorem Aligned.ordered (h : Aligned cut xs s) (source : Ordered id xs) :
    (rebuild cut s).1 = xs ∧ (rebuild cut s).2 ≤ xs.length - 1 := by
  obtain ⟨sorted,cmp⟩ := counted_run id (keep cut s) (sort id s.lost)
  constructor
  · rw [rebuild,refresh,sorted]
    have produced := ordered_combine id h.1 (StableRuns.ordered id s.lost)
    apply List.Perm.eq_of_pairwise (le := fun a b => (a : ℕ) ≤ b)
      (fun a b _ _ => Nat.le_antisymm) produced source
    exact (List.merge_perm_append ..).trans
      ((List.Perm.append_left _ (perm id s.lost)).trans h.2)
  · rw [rebuild,refresh,← h.2.length_eq,List.length_append]
    rwa [(perm id s.lost).length_eq] at cmp

/-- Sorting cost depends only on the number of lost entry rows. -/
theorem Aligned.comparisons (h : Aligned cut xs s) (source : Ordered id xs) :
    ∃ c, Build id s.lost (sort id s.lost) c ∧
      c + (rebuild cut s).2 ≤ s.lost.length * Nat.clog 2 s.lost.length + (xs.length - 1) := by
  obtain ⟨c,build,work⟩ := StableRuns.comparisons id s.lost
  exact ⟨c,build,Nat.add_le_add work (h.ordered source).2⟩

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- A one-part conjunction has exactly the single pattern's matches.
No internal connective needs to escape to the language's evaluator. -/
theorem singleton (store : Store) (pattern : Atom) (seed : Subst) :
    jointIn store seed [pattern] =
      (matchesIn store seed pattern).map (fun r => (r.1,[r.2])) := by
  simp [jointIn]
  induction matchesIn store seed pattern with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Equality of the search under every continuation, including a
continuation that edits the space before asking for the next answer. -/
theorem joined {W A : Type} (entry : Ordered id xs) (early : ∀ i ∈ xs, i < cut)
    (edits : Relation.ReflTransGen (Edit cut) ⟨xs,[]⟩ s) (atRank : ℕ → Atom)
    (patterns : List Atom) (seed : Subst) (consume : Subst × List Atom → Search W A) :
    (Search.superpose (jointIn ((rebuild cut s).1.reverse.map atRank) seed patterns)).bind consume =
      (Search.superpose (jointIn (xs.reverse.map atRank) seed patterns)).bind consume := by
  rw [(((opening entry early).after edits).ordered entry).1]

end Mettapedia.Machines.Cursor.EntryOrder
