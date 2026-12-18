module

public import Mettapedia.GSLT.Dynamics.ConjunctiveRegionProvenance
public import Mettapedia.GSLT.Dynamics.SupportCounts

/-!
# Grouping occurrence joins under revisions

A complete record uses *one* assignment, chosen before taking a
product of the local occurrence counts. Each assignment can select a
different set of rows. The route that licenses an assignment can itself
use further tokens. Summing over assignments before taking the product
changes the question. Repeated alternatives count, even when the visible
record does not say which route was used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.CoherentRecords

open ConjunctiveRegionProvenance SupportProfiles

variable {P A B : Type} [DecidableEq P] [DecidableEq B]

def present (removed : Finset P) (p : P) : ℕ :=
  if p ∈ removed then 0 else 1

omit [DecidableEq B] in
theorem indicator (r : Finset P) (d : List P) :
    (d.map (present r)).prod =
      if Disjoint d.toFinset r then 1 else 0 := by
  induction d with
  | nil => simp
  | cons p rest ih =>
    by_cases h : p ∈ r <;> simp [ih, present, h, Finset.disjoint_insert_left]

omit [DecidableEq B] in
theorem filtered_count (r : Finset P) (ds : List (List P)) :
    interpretation (present r) ds = (retain List.toFinset r ds).length := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    unfold interpretation retain at ih ⊢
    rw [List.map_cons, List.sum_cons, indicator, ih]
    by_cases h : Disjoint d.toFinset r <;> simp [h, Nat.add_comm]

/-- Each row of the directory supplies a valuation and its grounds,
including named bridges or review tokens. -/
structure Reading (A B P : Type) where
  assignment : A → B
  grounds : List P

variable (factors : List (Factor A B P))

def explicit (readings : List (Reading A B P)) :=
  readings.flatMap fun i => (witnesses i.assignment factors).map (i.grounds ++ ·)

def grouped (r : Finset P) (readings : List (Reading A B P)) :=
  (readings.map fun i =>
    (i.grounds.map (present r)).prod * factorized (present r) i.assignment factors).sum

theorem grouped_exact (r : Finset P) (readings : List (Reading A B P)) :
    grouped factors r readings =
      (retain List.toFinset r (explicit factors readings)).length := by
  rw [← filtered_count]
  induction readings with
  | nil => rfl
  | cons i rest ih =>
    simp only [grouped,explicit,List.map_cons,List.sum_cons,List.flatMap_cons] at ih ⊢
    rw [ih, factorized_exact]
    simp only [interpretation, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.prod_append, List.sum_map_mul_left]

/-- Classifying future behaviour of optimized queries uses their
histograms of whole proofs, not counts per individual field. -/
theorem comparing (readings more : List (Reading A B P)) :
    (∀ r, grouped factors r readings = grouped factors r more) ↔
      multiplicity List.toFinset (explicit factors readings) =
        multiplicity List.toFinset (explicit factors more) := by
  simp only [grouped_exact, counts_exact]

namespace TwoSites

def field (k : ℕ) : Factor Unit Bool ℕ :=
  ⟨1,fun _ => .variable (), [(2*k,fun _ => false), (2*k+1, fun _ => true)]⟩

def menu : List (Reading Unit Bool ℕ) :=
  [⟨fun _ => false,[]⟩, ⟨fun _ => true,[]⟩]

def separate : List (Reading ℕ Bool ℕ) :=
  (List.range 64).map fun n => ⟨fun i => n.testBit i,[]⟩

def independent (k : ℕ) : Factor ℕ Bool ℕ :=
  ⟨1,fun _ => .variable k, [(2*k,fun _ => false), (2*k+1, fun _ => true)]⟩

def paired : Reading ℕ Bool ℕ :=
  ⟨fun i => i % 2 == 0, [12,13]⟩

def summary (removed : Finset ℕ) :=
  (grouped ((List.range 6).map independent) removed separate,
    grouped ((List.range 6).map field) removed menu,
    grouped ((List.range 6).map independent) removed [paired])

theorem panel :
    summary ∅ = (64,2,1) ∧ summary {0} = (32,1,1) ∧
    summary {0,3} = (16,0,1) ∧ summary {0,3,12} = (16,0,0) ∧
    summary {0,3,13} = (16,0,0) := by
  decide +kernel

theorem two_links_one_record (removed : Finset ℕ) :
    grouped ((List.range 6).map independent) removed [paired,paired] =
    2 * grouped ((List.range 6).map independent) removed [paired] := by
  simp [grouped,two_mul]

end TwoSites
end Mettapedia.GSLT.Dynamics.CoherentRecords
