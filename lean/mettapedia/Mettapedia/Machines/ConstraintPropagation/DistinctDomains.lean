module

public import Mathlib.Combinatorics.Hall.Basic

/-!
# Finite reasons for decisions under an all-different constraint

There may be infinitely many questions. Each has a finite menu.
An answer is decided if it occurs in a solution and every rival has a
finite obstruction. Pinning the requested value before applying Hall's
theorem gives the obstruction. The witness of feasibility is a separate
obligation: an inconsistent problem must never decide every answer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.DistinctDomains

variable {Q V : Type*} [DecidableEq V] (D : Q → Finset V)

def Solutions : Set (Q → V) :=
  {w | Function.Injective w ∧ ∀ q, w q ∈ D q}

def Shortage (s : Finset Q) : Prop :=
  (s.biUnion D).card < s.card

theorem impossible_iff : Solutions D = ∅ ↔ ∃ s, Shortage D s := by
  rw [← Set.not_nonempty_iff_eq_empty]
  change (¬ ∃ w, Function.Injective w ∧ ∀ q, w q ∈ D q) ↔ _
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  simp [Shortage]

variable [DecidableEq Q]

def pin (q : Q) (v : V) (i : Q) : Finset V :=
  if i = q then (D i).filter (· = v) else D i

theorem mem_pin {q : Q} {v : V} {w : Q → V} :
    w ∈ Solutions (pin D q v) ↔ w ∈ Solutions D ∧ w q = v := by
  constructor
  · rintro ⟨inj, fits⟩
    have here : w q ∈ D q ∧ w q = v := by simpa [pin] using fits q
    refine ⟨⟨inj, fun i => ?_⟩, here.2⟩
    by_cases h : i = q
    · exact h.symm ▸ here.1
    · simpa [pin,h] using fits i
  · rintro ⟨⟨inj, fits⟩, e⟩
    refine ⟨inj, fun i => ?_⟩
    by_cases h : i = q
    · subst i; simpa [pin,e] using fits q
    · simpa [pin,h] using fits i

def Decides (q : Q) (v : V) : Prop :=
  (∃ w ∈ Solutions D, w q = v) ∧ ∀ w ∈ Solutions D, w q = v

theorem decision_iff (q : Q) (v : V) :
    Decides D q v ↔ (∃ w ∈ Solutions D, w q = v) ∧
      ∀ a ∈ D q, a ≠ v → ∃ s, Shortage (pin D q a) s := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro only a _ ne
    rw [← impossible_iff, Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨h, rfl⟩ := (mem_pin D).mp hw
    exact ne (only w h)
  · intro blocks w hw
    by_contra ne
    have empty := (impossible_iff _).mpr (blocks _ (hw.2 q) ne)
    exact (Set.eq_empty_iff_forall_notMem.mp empty w) ((mem_pin D).mpr ⟨hw,rfl⟩)

/-- A finite read footprint protects uniqueness against arbitrary edits
elsewhere. Existence may be lost elsewhere, so it must be re-established. -/
theorem finite_support {q : Q} {v : V} (dec : Decides D q v) :
    ∃ support : Finset Q, ∀ E : Q → Finset V,
      (∀ i ∈ support, E i = D i) → (Solutions E).Nonempty → Decides E q v := by
  classical
  have blocks := ((decision_iff D q v).mp dec).2
  have witnesses : ∀ a, ∃ s, a ∈ D q → a ≠ v → Shortage (pin D q a) s := by
    intro a
    by_cases h : a ∈ D q ∧ a ≠ v
    · obtain ⟨s,hs⟩ := blocks a h.1 h.2
      exact ⟨s,fun _ _ => hs⟩
    · exact ⟨∅,fun m ne => (h ⟨m,ne⟩).elim⟩
  choose cut hcut using witnesses
  refine ⟨insert q ((D q).biUnion cut), ?_⟩
  intro E stable feasible
  have only : ∀ w ∈ Solutions E, w q = v := by
    intro w hw
    by_contra ne
    have mem : w q ∈ D q := by rw [← stable q (by simp)]; exact hw.2 q
    have same : (cut (w q)).biUnion (pin E q (w q)) =
        (cut (w q)).biUnion (pin D q (w q)) := by
      apply Finset.biUnion_congr rfl
      intro i hi
      have ei := stable i (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨_,mem,hi⟩))
      simp only [pin, ei]
    have shortage : Shortage (pin E q (w q)) (cut (w q)) := by
      unfold Shortage
      rw [same]
      exact hcut _ mem ne
    have none := (impossible_iff _).mpr ⟨_,shortage⟩
    exact (Set.eq_empty_iff_forall_notMem.mp none w) ((mem_pin E).mpr ⟨hw,rfl⟩)
  obtain ⟨w, hw⟩ := feasible
  exact ⟨⟨w,hw,only w hw⟩,only⟩

/-- A tight group reserves its pool for its own members. The algorithm
can delete all these edges at once, not just a single candidate. -/
def prune (s : Finset Q) (i : Q) : Finset V :=
  if i ∈ s then D i else D i \ s.biUnion D

theorem tight_preserves {s : Finset Q} (tight : (s.biUnion D).card = s.card) :
    Solutions (prune D s) = Solutions D := by
  ext w
  constructor
  · rintro ⟨inj, fits⟩
    refine ⟨inj, fun i => ?_⟩
    specialize fits i
    unfold prune at fits
    split at fits
    · exact fits
    · exact (Finset.mem_sdiff.mp fits).1
  · rintro ⟨inj, fits⟩
    have used : s.image w = s.biUnion D := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_biUnion.mpr ⟨i, hi, fits i⟩
      · rw [tight, Finset.card_image_of_injective _ inj]
    refine ⟨inj, fun i => ?_⟩
    unfold prune
    split
    · exact fits i
    · rename_i outside
      refine Finset.mem_sdiff.mpr ⟨fits i, ?_⟩
      rw [← used]
      intro hi
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hi
      exact outside (inj e ▸ hj)

/-- No finite inspection protects *existence* on an infinite index set.
Even the identity assignment with every question fixed is vulnerable
to a single newly empty menu outside the inspected region. -/
theorem unseen_conflict [Infinite Q] (q : Q) :
    let fixed : Q → Finset Q := fun i => {i}
    Decides fixed q q ∧ ∀ support : Finset Q, ∃ E : Q → Finset Q,
      (∀ i ∈ support, E i = fixed i) ∧ Solutions E = ∅ ∧ ¬ Decides E q q := by
  intro fixed
  constructor
  · refine ⟨⟨id, ⟨Function.injective_id, fun i => by simp [fixed]⟩, rfl⟩, ?_⟩
    exact fun w h => Finset.mem_singleton.mp (h.2 q)
  intro support
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (insert q support)
  let E := fun i => if i = j then ∅ else fixed i
  have none : Solutions E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have := hw.2 j
    simp [E] at this
  refine ⟨E, fun i hi => ?_, none, ?_⟩
  · have ne : i ≠ j := by
      rintro rfl
      exact hj (Finset.mem_insert_of_mem hi)
    simp [E, ne]
  · rintro ⟨⟨w, hw, _⟩, _⟩
    exact Set.eq_empty_iff_forall_notMem.mp none w hw

end Mettapedia.Machines.ConstraintPropagation.DistinctDomains
