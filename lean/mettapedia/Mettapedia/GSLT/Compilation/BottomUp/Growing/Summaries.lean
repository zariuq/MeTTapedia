module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Edits
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# Updating the join when an occurrence disappears

Let a row have an abstract value in a join semilattice. The summary
is the join over the live occurrences. For each upper test u count
rows whose value is not below u. A count of zero says exactly that
the summary is below u. This works even for a nondistributive lattice.

The tests can be a separating family chosen for a particular analysis.
Taking all elements suffices for any finite semilattice. The work per
edit then depends on its size, not on the number of equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Analysis

variable {R S : Type*} [SemilatticeSup S] [OrderBot S] (value : R → S)

def summary : Book R → S
  | [] => ⊥
  | e::rs => value e.2 ⊔ summary rs

theorem below (rs : Book R) (u : S) :
    summary value rs ≤ u ↔ ∀ e ∈ rs, value e.2 ≤ u := by
  induction rs with
  | nil => simp [summary]
  | cons e rest ih => simp [summary,sup_le_iff,ih]

theorem unchanged (e : Row R) (rs : Book R) :
    summary value (e::rs) = summary value rs ↔ value e.2 ≤ summary value rs := by
  rw [summary,sup_eq_right]

variable [DecidableLE S]

def contribution (e : Row R) (u : S) := if value e.2 ≤ u then 0 else 1

def counts (rs : Book R) (u : S) :=
  rs.countP fun e => decide (¬ value e.2 ≤ u)

theorem zero_iff (rs : Book R) (u : S) :
    counts value rs u = 0 ↔ summary value rs ≤ u := by
  simp [counts,below]

omit [OrderBot S] in
theorem put (e : Row R) (rs : Book R) (u : S) :
    counts value (e::rs) u = counts value rs u + contribution value e u := by
  by_cases le : value e.2 ≤ u <;> simp [counts,contribution,le]

omit [OrderBot S] in
theorem take {e : Row R} {rs : Book R} (ord : Ordered rs) (hit : e ∈ rs) (u : S) :
    counts value rs u = counts value (dropAt e.1 rs) u + contribution value e u := by
  induction rs with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨prior,ordered⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hit with rfl|inside
    · have kept : dropAt e.1 t = t := by
        apply List.filter_eq_self.mpr
        intro a ha
        exact bne_iff_ne.mpr (Nat.ne_of_lt (prior a ha))
      have remove : dropAt e.1 (e::t) = t := by
        simpa [dropAt] using kept
      rw [remove,put]
    · have diff := (Nat.ne_of_lt (prior e inside)).symm
      have drop : dropAt e.1 (h::t) = h :: dropAt e.1 t := by simp [dropAt,diff]
      rw [drop,put,put,ih ordered inside]
      omega

def adjust (old : S → Nat) : Edit R → S → Nat
  | .put e => fun u => old u + contribution value e u
  | .erase e => fun u => old u - contribution value e u

omit [OrderBot S] in
theorem adjusted {edit : Edit R} {rs : Book R}
    (ordered : Ordered rs) (admit : edit.Admitted rs) :
    adjust value (counts value rs) edit = counts value (edit.apply rs) := by
  funext u
  cases edit with
  | put e => exact (put value e rs u).symm
  | erase e =>
    simp only [Edit.apply,adjust]
    rw [take value ordered (show e ∈ rs from admit)]
    omega

omit [OrderBot S] in
theorem after_edits {edits : List (Edit R)} {rs : Book R}
    (ordered : Ordered rs) (path : History rs edits) :
    edits.foldl (adjust value) (counts value rs) = counts value (applyAll rs edits) := by
  induction path with
  | nil => rfl
  | cons ok _ ih => rw [List.foldl_cons,adjusted value ordered ok];exact ih (Edit.ordered ordered ok)

/-- A deletion changes the join exactly when some upper test loses
its last counterexample. -/
theorem last_support {e : Row R} {rs : Book R} (ord : Ordered rs) (hit : e ∈ rs) :
    summary value (dropAt e.1 rs) ≠ summary value rs ↔
      ∃ u, ¬ value e.2 ≤ u ∧ counts value rs u = 1 := by
  have lower : summary value (dropAt e.1 rs) ≤ summary value rs := by
    apply (below ..).mpr
    intro a ha
    exact (below ..).mp le_rfl _ (List.mem_filter.mp ha).1
  constructor
  · intro diff
    let u := summary value (dropAt e.1 rs)
    have full : counts value (dropAt e.1 rs) u = 0 := (zero_iff ..).mpr le_rfl
    have nonzero : counts value rs u ≠ 0 :=
      fun z => diff (le_antisymm lower ((zero_iff ..).mp z))
    rw [take value ord hit,full,contribution] at nonzero
    have lost : ¬value e.2 ≤ u := fun le => nonzero (by simp [le])
    exact ⟨u,lost,by rw [take value ord hit,full];simp [contribution,lost]⟩
  · rintro ⟨u,lost,one⟩ same
    have zero : counts value (dropAt e.1 rs) u = 0 := by
      rw [take value ord hit] at one
      simpa [contribution,lost] using one
    have gone := (zero_iff ..).mp zero
    rw [same] at gone
    exact lost ((below ..).mp gone _ hit)

/-- The upper tests actually tracked by a particular analysis may
be fewer than the whole semilattice. -/
def Separates (targets : Set S) : Prop :=
  ∀ a b : S, (∀ t ∈ targets, (a ≤ t ↔ b ≤ t)) → a = b

omit [OrderBot S] [DecidableLE S] in
theorem all_separate : Separates (Set.univ : Set S) := by
  intro a b h
  exact le_antisymm ((h _ (Set.mem_univ b)).mpr le_rfl) ((h _ (Set.mem_univ a)).mp le_rfl)

theorem same_iff {targets : Set S} (distinct : Separates targets) (xs ys : Book R) :
    summary value xs = summary value ys ↔
      ∀ t ∈ targets, (counts value xs t = 0 ↔ counts value ys t = 0) := by
  simp only [zero_iff]
  exact ⟨fun eq _ _ => by rw [eq],distinct _ _⟩

end Analysis

end Mettapedia.GSLT.Compilation.BottomUp.Growing
