module

public import Mettapedia.Machines.GuardBitmap
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort

/-!
# Minimum number of bounded windows for a finite set of scalar tests

Choose the least remaining value as the next base and cover everything
within one span. The number of groups is minimal among arbitrary covers
by intervals of at most that width. A singleton may be emitted as one
ordinary comparison. This result counts intervals, not bytes or cycles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardBitmap

def tail (span : Nat) (base : Int) (s : Finset Int) : Finset Int :=
  s.filter (fun x => base + span ≤ x)

theorem fewer {span : Nat} (pos : 0 < span) {s : Finset Int} (more : s.Nonempty) :
    tail span (s.min' more) s ⊂ s := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro sub
  have wrong := (Finset.mem_filter.mp (sub (s.min'_mem more))).2
  omega

def starts (span : Nat) (pos : 0 < span) (s : Finset Int) : List Int :=
  if more : s.Nonempty then
    let base := s.min' more
    base :: starts span pos (tail span base s)
  else []
termination_by s.card
decreasing_by exact Finset.card_lt_card (fewer pos more)

def Covers (span : Nat) (s : Finset Int) (bases : List Int) :=
  ∀ x ∈ s, ∃ b ∈ bases, b ≤ x ∧ x < b + span

theorem covers (span : Nat) (pos : 0 < span) (s : Finset Int) :
    Covers span s (starts span pos s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x h
    have more : s.Nonempty := ⟨_,h⟩
    rw [starts,dite_eq_left more]
    let base := s.min' more
    by_cases small : x < base + span
    · exact ⟨_,List.mem_cons_self,s.min'_le x h,small⟩
    obtain ⟨b,mem,hit⟩ := ih _ (fewer pos more) x
      (Finset.mem_filter.mpr ⟨h,le_of_not_gt small⟩)
    exact ⟨b,List.mem_cons_of_mem _ mem,hit⟩

theorem minimum {span : Nat} (pos : 0 < span) (s : Finset Int)
    (bases : List Int) (covered : Covers span s bases) :
    (starts span pos s).length ≤ bases.length := by
  induction s using Finset.strongInductionOn generalizing bases with
  | _ s ih =>
    rw [starts]
    split
    next more =>
      obtain ⟨b,inList,left,_⟩ := covered _ (s.min'_mem more)
      have rest : Covers span (tail span (s.min' more) s) (bases.erase b) := by
        intro x h
        obtain ⟨hs,high⟩ := Finset.mem_filter.mp h
        obtain ⟨a,active,low,lt⟩ := covered x hs
        have different : a ≠ b := by omega
        exact ⟨a,(List.mem_erase_of_ne different).mpr active,low,lt⟩
      have bound := ih _ (fewer pos more) _ rest
      rw [List.length_erase_of_mem inList] at bound
      have present := List.length_pos_of_mem inList
      simp only [List.length_cons]
      omega
    next => exact Nat.zero_le _

def members (span : Nat) (s : Finset Int) (base : Int) : List Int :=
  ((s.filter fun x => base ≤ x ∧ x < base + span).sort (· ≤ ·))

theorem mem_members (span : Nat) (s : Finset Int) (base x : Int) :
    x ∈ members span s base ↔ x ∈ s ∧ base ≤ x ∧ x < base + span := by
  simp [members]

abbrev Table := List (Int × Window)

def compile (span : Nat) (pos : 0 < span) (s : Finset Int) : Table :=
  (starts span pos s).map fun base => (base,build base span (members span s base))

def contains (table : Table) (x : Int) : Bool :=
  table.any fun row => probe row.2 (offset (2^64) row.1 x)

theorem exact_table {span : Nat} (pos : 0 < span) (short : span ≤ 256)
    {s : Finset Int} (values : ∀ i ∈ s, Immediate i) {x : Int} (fits : Immediate x) :
    contains (compile span pos s) x ↔ x ∈ s := by
  have law (base : Int) :=
    exact_probe (base := base) (xs := members span s base) short
      (fun i h => ⟨values i ((mem_members ..).mp h).1,((mem_members ..).mp h).2⟩) fits
  simp only [contains,compile,List.any_map,Function.comp_def,List.any_eq_true,law,mem_members]
  constructor
  · rintro ⟨_,_,h,_⟩; exact h
  · intro h
    obtain ⟨b,used,interval⟩ := covers span pos s x h
    exact ⟨b,used,h,interval⟩

theorem least_rows {span : Nat} (pos : 0 < span) (s : Finset Int)
    (bases : List Int) (covered : Covers span s bases) :
    (compile span pos s).length ≤ bases.length := by
  rw [compile,List.length_map]
  exact minimum pos s bases covered

end Mettapedia.Machines.GuardBitmap
