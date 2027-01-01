module

public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Reads needed to compare a computed object with a fixed target

An exact support means that changing one of its coordinates changes
the object. Membership in one fibre is a coarser observation. A
positive answer still needs every supported coordinate, but a negative
answer can stop on the first disagreement with any representative
of the fibre. Coordinates outside the support cannot witness failure.

The query may choose its reads adaptively. The metric counts external
reads, excluding preparation of the fixed target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Equality

variable {K V A : Type} {make : (K → V) → A} {target : A}
  {p : Program K V Bool} {keys : List K} {row saved : K → V}

def Checks (make : (K → V) → A) (target : A) (p : Program K V Bool) :=
  ∀ input, (run input p).answer = true ↔ make input = target

def addresses (p : Program K V Bool) (row : K → V) :=
  (run row p).reads.map Prod.fst

theorem same_path (input other : K → V) (q : Program K V Bool)
    (agree : ∀ i ∈ addresses q input, other i = input i) :
    run input q = run other q := by
  symm
  apply run_eq_of_agrees
  intro item hit
  exact (agree _ (List.mem_map.mpr ⟨item,hit,rfl⟩)).trans (run_agrees input q _ hit)

variable (support : ExactSupport make keys)

include support

theorem accepts_all [DecidableEq K] [Nontrivial V] (ok : Checks make target p)
    (yes : make row = target) (i : K) (used : i ∈ keys) :
    i ∈ addresses p row := by
  by_contra absent
  obtain ⟨a,ne⟩ := exists_ne (row i)
  let changed := Function.update row i a
  have same : run row p = run changed p := by
    apply same_path
    intro k hit
    exact Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ _
  have accepted := (ok _).mpr yes
  rw [same] at accepted
  have still := (support _ _).mp (((ok _).mp accepted).trans yes.symm) i used
  exact ne (by simpa [changed] using still)

/-- Restrict the disagreement to a relevant coordinate. Unrelated
values, even ones different from the representative, cannot suffice. -/
theorem refuses_one [DecidableEq K] (ok : Checks make target p)
    (center : make saved = target) (no : make row ≠ target) :
    ∃ i ∈ addresses p row, i ∈ keys ∧ row i ≠ saved i := by
  by_contra missing
  let mixed := fun i => if i ∈ keys then saved i else row i
  have valid : make mixed = target :=
    ((support mixed saved).mpr fun _ h => ite_eq_left h).trans center
  have same : run row p = run mixed p := by
    apply same_path
    intro i hit
    unfold mixed
    split
    · rename_i relevant
      exact (not_not.mp (fun h => missing ⟨i,hit,relevant,h⟩)).symm
    · rfl
  have accepted := (ok _).mpr valid
  rw [← same] at accepted
  exact no ((ok _).mp accepted)

def scan (equal : V → V → Bool) (saved : K → V) : List K → Program K V Bool
  | [] => .pure true
  | i :: is => .read i fun v => if equal v (saved i) then scan equal saved is else .pure false

variable (equal : V → V → Bool) (reflects : ∀ x y, equal x y = true ↔ x = y)

omit support in
include reflects in
theorem scan_success (saved row : K → V) (order : List K) :
    (run row (scan equal saved order)).answer = true ↔ ∀ i ∈ order, row i = saved i := by
  induction order with
  | nil => simp [scan,run]
  | cons i is ih =>
    cases h : equal (row i) (saved i) with
    | true => simp [scan,run,reflects,ih,(reflects ..).mp h]
    | false =>
      have ne : row i ≠ saved i := fun e => Bool.false_ne_true (h.symm.trans ((reflects ..).mpr e))
      simp [scan,run,h,ne]

omit support in
theorem scan_limit (saved row : K → V) (order : List K) :
    (run row (scan equal saved order)).reads.length ≤ order.length := by
  induction order with
  | nil => exact le_rfl
  | cons i is ih =>
    cases h : equal (row i) (saved i) <;> simp [scan,run,h,ih]

include reflects

theorem checks (center : make saved = target) {order : List K}
    (exactKeys : ∀ i, i ∈ order ↔ i ∈ keys) :
    Checks make target (scan equal saved order) := by
  intro input
  rw [scan_success equal reflects,← center,support]
  simp only [exactKeys]

variable [DecidableEq K]

theorem check (center : make saved = target) :
    Checks make target (scan equal saved keys.dedup) :=
  checks support equal reflects center fun _ => List.mem_dedup

/-- At every successful input a single scan attains the pointwise
lower bound and is therefore also optimal in the worst case. -/
theorem positive [Nontrivial V] (center : make saved = target) (yes : make row = target) :
    (run row (scan equal saved keys.dedup)).reads.length = keys.dedup.length ∧
      ∀ p : Program K V Bool, Checks make target p → keys.dedup.length ≤ (run row p).reads.length := by
  have bound : ∀ p : Program K V Bool, Checks make target p →
      keys.dedup.length ≤ (run row p).reads.length := by
    intro prog ok
    have sub : keys.dedup ⊆ addresses prog row :=
      fun {i} hit => accepts_all support ok yes i (List.mem_dedup.mp hit)
    simpa [addresses] using (List.nodup_dedup keys).length_le_of_subset sub
  exact ⟨Nat.le_antisymm (scan_limit ..) (bound _ (check support equal reflects center)),bound⟩

theorem negative (center : make saved = target) (no : make row ≠ target) :
    (∃ p : Program K V Bool, Checks make target p ∧ (run row p).reads.length = 1) ∧
      ∀ p : Program K V Bool, Checks make target p → 0 < (run row p).reads.length := by
  constructor
  · have diff : ¬ ∀ i ∈ keys, row i = saved i :=
      fun eq => no (((support ..).mpr eq).trans center)
    push Not at diff
    obtain ⟨i,mem,ne⟩ := diff
    have first := List.cons_perm_iff_perm_erase.mpr
      (show i ∈ keys.dedup ∧ (keys.dedup.erase i).Perm (keys.dedup.erase i) from
        ⟨List.mem_dedup.mpr mem,List.Perm.refl _⟩)
    have miss : equal (row i) (saved i) = false :=
      Bool.eq_false_iff.mpr fun y => ne ((reflects ..).mp y)
    refine ⟨_,checks support equal reflects center
      (order := i :: keys.dedup.erase i) (fun _ => first.mem_iff.trans List.mem_dedup),?_⟩
    simp [scan,run,miss]
  · intro test correct
    obtain ⟨i,hit,_⟩ := refuses_one support correct center no
    simpa [addresses] using List.length_pos_of_mem hit

end Mettapedia.Machines.ReadOnlyQuery.Equality
