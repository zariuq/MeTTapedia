module

public import Mettapedia.Machines.VariableCells.Costs

/-!
# Resolving a table of shared prefixes

A row is either a whole value or the extension of a strictly earlier
row by one component. The component store is separate from the shape of
the table. One can request any row in any order. The reader accumulates
the pending components on descent, stopping at the first saved value.

The resource measured here is the number of component addresses read.
The shape and the saved values are already available to every algorithm
in the comparison. A component may itself be of arbitrary size.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedPrefixes

open ReadOnlyQuery (Program)
open VariableCells (answer addresses answer_congr)

universe u v
variable {A : Type u} {V : Type v}

/-- A root can be the empty prefix or a whole value supplied by
another representation. Different rows may have equal values. -/
structure Shape (V : Type v) where
  row : (i : Nat) → V ⊕ Fin i

abbrev Cache (V : Type v) := Nat → Option V

variable (s : Shape V) (extend : V → A → V) (data : Nat → A)

/-- Bottom-up meaning, independent of all caching choices. -/
def value (i : Nat) : V :=
  match s.row i with
  | .inl v => v
  | .inr j => extend (value j.val) (data i)
termination_by i
decreasing_by exact j.isLt

def components (i : Nat) : List Nat :=
  match s.row i with
  | .inl _ => []
  | .inr j => i :: components j.val
termination_by i
decreasing_by exact j.isLt

/-- Validity is pointwise. Correctness requires no restriction on
which rows were remembered or forgotten. -/
def Valid (cache : Cache V) : Prop :=
  ∀ i v, cache i = some v → value s extend data i = v

variable (cache : Cache V)

/-- Read from the last component towards the root. The pending
components are then applied from the root outwards. -/
def resolve (i : Nat) (pending : List A) : Program Nat A V :=
  match cache i with
  | some v => .pure (pending.foldl extend v)
  | none =>
    match s.row i with
    | .inl v => .pure (pending.foldl extend v)
    | .inr j => .read i (fun x => resolve j.val (x :: pending))
termination_by i
decreasing_by exact j.isLt

def needed (i : Nat) : List Nat :=
  match cache i with
  | some _ => []
  | none =>
    match s.row i with
    | .inl _ => []
    | .inr j => i :: needed j.val
termination_by i
decreasing_by exact j.isLt

theorem correct (ok : Valid s extend data cache) (i : Nat) (pending : List A) :
    answer data (resolve s extend cache i pending) =
      pending.foldl extend (value s extend data i) := by
  induction i using Nat.strongRecOn generalizing pending with
  | ind i ih =>
    rw [resolve]
    cases hit : cache i with
    | some v => simp [ok i v hit]
    | none =>
      rw [value]
      cases s.row i with
      | inl v => simp
      | inr j => simp [ih j.val j.isLt]

theorem reads (i : Nat) (pending : List A) :
    addresses data (resolve s extend cache i pending) = needed s cache i := by
  induction i using Nat.strongRecOn generalizing pending with
  | ind i ih =>
    rw [resolve, needed]
    cases cache i with
    | some v => simp
    | none =>
      cases s.row i with
      | inl v => simp
      | inr j => simp [ih j.val j.isLt]

theorem earlier (i j : Nat) (h : j ∈ needed s cache i) : j ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [needed] at h
    split at h
    · contradiction
    split at h
    · contradiction
    next k _ =>
      rcases List.mem_cons.mp h with rfl | before
      · exact Nat.le_refl _
      exact Nat.le_trans (ih k.val k.isLt before) (Nat.le_of_lt k.isLt)

theorem once (i : Nat) : (needed s cache i).Nodup := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [needed]
    cases cache i with
    | some _ => simp
    | none =>
      cases s.row i with
      | inl v => simp
      | inr k =>
        refine List.nodup_cons.mpr ⟨?_, ih k.val k.isLt⟩
        intro h
        exact (Nat.not_le.mpr k.isLt) (earlier s cache _ _ h)

/-- The constructor preserves both the preceding prefix and the
last component. An update to any component of the path is visible. -/
def Faithful : Prop :=
  ∀ {x y a b}, extend x a = extend y b → x = y ∧ a = b

theorem value_eq_iff (inj : Faithful extend) (other : Nat → A) (i : Nat) :
    value s extend data i = value s extend other i ↔
      ∀ j ∈ components s i, data j = other j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold value components
    cases s.row i with
    | inl v => simp
    | inr k =>
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · intro same
        have pair := inj same
        exact ⟨pair.2, (ih k.val k.isLt).mp pair.1⟩
      · rintro ⟨equal, before⟩
        exact congrArg₂ extend ((ih k.val k.isLt).mpr before) equal

/-- A component is already determined by a visible result when
it occurs in one of the corresponding paths. -/
def Covered (j : Nat) : Prop :=
  ∃ i v, cache i = some v ∧ j ∈ components s i

theorem same_observations (inj : Faithful extend) (ok : Valid s extend data cache)
    (other : Nat → A) :
    Valid s extend other cache ↔ ∀ j, Covered s cache j → data j = other j := by
  constructor
  · intro valid j h
    obtain ⟨i, v, hit, part⟩ := h
    exact (value_eq_iff s extend data inj other i).mp
      ((ok i v hit).trans (valid i v hit).symm) j part
  · intro same i v hit
    have eq := (value_eq_iff s extend data inj other i).mpr
      (fun j part => same j ⟨i, v, hit, part⟩)
    exact eq.symm.trans (ok i v hit)

/-- Every program that works on all component stores compatible
with the same visible cache must read each free component on the
path. This includes adaptive programs that read in a different order. -/
theorem required (inj : Faithful extend) (ok : Valid s extend data cache)
    (alternative : ∀ a : A, ∃ b, a ≠ b) (i : Nat) (program : Program Nat A V)
    (right : ∀ d, Valid s extend d cache → answer d program = value s extend d i)
    (j : Nat) (part : j ∈ components s i) (free : ¬ Covered s cache j) :
    j ∈ addresses data program := by
  obtain ⟨b, changed⟩ := alternative (data j)
  let other (k : Nat) := if k = j then b else data k
  have good : Valid s extend other cache := by
    refine (same_observations s extend data cache inj ok other).mpr ?_
    intro k hit
    have ne : k ≠ j := by rintro rfl; exact free hit
    simp [other, ne]
  by_contra missing
  have agrees : answer data program = answer other program := by
    apply answer_congr
    intro k used
    have ne : k ≠ j := by rintro rfl; exact missing used
    simp [other, ne]
  rw [right data ok, right other good] at agrees
  have eq := (value_eq_iff s extend data inj other i).mp agrees j part
  exact changed (by simpa [other] using eq)

/-- Publishing all prefixes on the way back, or keeping only roots,
gives this invariant. Arbitrary eviction need not preserve it. -/
def Closed : Prop := ∀ j, Covered s cache j → cache j ≠ none

theorem needed_iff (closed : Closed s cache) (i j : Nat) :
    j ∈ needed s cache i ↔ j ∈ components s i ∧ ¬ Covered s cache j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [needed]
    cases hit : cache i with
    | some v =>
      constructor
      · intro h; contradiction
      · rintro ⟨part, free⟩
        exact (free ⟨i, v, hit, part⟩).elim
    | none =>
      have free : ¬ Covered s cache i := fun known => closed i known hit
      rw [components]
      cases s.row i with
      | inl v => simp
      | inr k =>
        simp only [List.mem_cons, ih k.val k.isLt]
        by_cases equal : j = i
        · simp [equal, free]
        · simp [equal]

/-- Sharp component-read bound. The constructor need not be
surjective and neither the addresses nor the results need be unique. -/
theorem least_reads (inj : Faithful extend) (ok : Valid s extend data cache)
    (closed : Closed s cache) (alternative : ∀ a : A, ∃ b, a ≠ b)
    (i : Nat) (program : Program Nat A V)
    (right : ∀ d, Valid s extend d cache → answer d program = value s extend d i) :
    (addresses data (resolve s extend cache i [])).length ≤ (addresses data program).length := by
  rw [reads]
  refine (once s cache i).length_le_of_subset ?_
  intro j part
  exact (needed_iff s cache closed i j).mp part |>.elim
    (required s extend data cache inj ok alternative i program right j)

theorem path_of_member (i j : Nat) (part : j ∈ components s i) :
    (∃ k, s.row j = .inr k) ∧ components s j ⊆ components s i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [components] at part
    split at part
    · contradiction
    next k row =>
      rcases List.mem_cons.mp part with eq | inside
      · subst j
        exact ⟨⟨k, row⟩, List.Subset.refl _⟩
      obtain ⟨step, sub⟩ := ih k.val k.isLt inside
      refine ⟨step, ?_⟩
      have atRow : components s i = i :: components s k.val := by rw [components, row]
      rw [atRow]
      exact fun _ h => List.mem_cons_of_mem _ (sub h)

/-- The prior result at a descendant can determine an uncached
prefix. No inspection of any component is then needed to answer a
question about that prefix. This is a lower bound comparison with
the fixed shape and the fixed cache visible to the competitor. -/
theorem covered_fixed (inj : Faithful extend) (ok : Valid s extend data cache)
    {j : Nat} (seen : Covered s cache j) (d : Nat → A) (valid : Valid s extend d cache) :
    value s extend data j = value s extend d j := by
  obtain ⟨i, v, hit, part⟩ := seen
  have full := (value_eq_iff s extend data inj d i).mp
    ((ok i v hit).trans (valid i v hit).symm)
  exact (value_eq_iff s extend data inj d j).mpr fun _ h =>
    full _ ((path_of_member s i j part).2 h)

/-- Exact region for optimality on *every* requested row. A hole
below a saved result is safe but defeats optimality. The comparison
is nonuniform in the visible cache, never in the hidden components. -/
theorem optimal_iff (inj : Faithful extend) (ok : Valid s extend data cache)
    (alternative : ∀ a : A, ∃ b, a ≠ b) :
    (∀ i (program : Program Nat A V),
      (∀ d, Valid s extend d cache → answer d program = value s extend d i) →
      (addresses data (resolve s extend cache i [])).length ≤ (addresses data program).length)
      ↔ Closed s cache := by
  constructor
  · intro best j seen missing
    have noWork := best j (.pure (value s extend data j))
      (fun d valid => covered_fixed s extend data cache inj ok seen d valid)
    obtain ⟨i, _, _, part⟩ := seen
    obtain ⟨k, step⟩ := (path_of_member s i j part).1
    rw [reads, needed, missing] at noWork
    simp [step] at noWork
  · intro closed
    exact least_reads s extend data cache inj ok closed alternative

end Mettapedia.Machines.SharedPrefixes
