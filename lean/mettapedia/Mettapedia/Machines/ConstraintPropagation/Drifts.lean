module

public import Mettapedia.Machines.ConstraintPropagation.LinearSums
public import Mathlib.Algebra.Order.Group.Pointwise.Bounds

/-!
# What can wait until somebody asks

A set of integers with an end on one side only **drifts** if finitely many numbers go from it. A set
with both ends, or with none, does not drift; it only counts as one that stays the same.

Suppose that each sum has rested once, and that since then its sets have done nothing but drift. Whatever
sums run now, in any order and as often as one likes, all sets do nothing but drift (`run_drifts`). So nobody
finds a contradiction, no unknown gets its value, and no set gets an end that it did not have
(`Drift.nonempty`, `Drift.value`, `Drift.below`, `Drift.above`). Hence a sum that has heard of drifts only can wait
until somebody asks for a set. Counting a list of unknowns, where each new element moves the ends of all
earlier ones, is linear then.

The reason for `a₁ x₁ + ... + aₙ xₙ ≤ b` (`trim_drifts`): the sum looks at the least value of each term. If the
least value of a term has moved by a drift, this term has no greatest one. But the sum has rested, and it bounds a
term unless another one has no least value. If there are two of these, nothing follows for anybody. If there is one,
only that one is cut, at its greatest value, and on the other side it still has no end. An equation is two such
inequalities, with the filter by remainders (`divisors_drifts`). If two unknowns are left in it, it carries over the
whole sets (`pair_drifts`).

A set with two ends is another matter: a move of one end can leave one value (`Examples.two_ends`). And whoever looks
at a set and is no sum has to be told at once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.LinearSums

open RestingPoints Finset

/-- `B` is `A` without finitely many numbers. If any are gone, `A` has exactly one end. -/
structure Drift (A B : Set ℤ) : Prop where
  less : B ⊆ A
  few : (A \ B).Finite
  one_end : B = A ∨ ¬ (BddBelow A ↔ BddAbove A)

namespace Drift

variable {A B C : Set ℤ}

theorem refl (A : Set ℤ) : Drift A A := ⟨subset_rfl, by simp, .inl rfl⟩

theorem covers (_ : Drift A B) : A ⊆ B ∪ (A \ B) := fun x here => by
  by_cases stays : x ∈ B
  exacts [.inl stays, .inr ⟨here, stays⟩]

theorem below (h : Drift A B) : BddBelow B ↔ BddBelow A :=
  ⟨fun low => (low.union h.few.bddBelow).mono h.covers, fun low => low.mono h.less⟩

theorem above (h : Drift A B) : BddAbove B ↔ BddAbove A :=
  ⟨fun high => (high.union h.few.bddAbove).mono h.covers, fun high => high.mono h.less⟩

/-- A set with two ends has not drifted. -/
theorem same (h : Drift A B) (low : BddBelow B) (high : BddAbove B) : B = A :=
  h.one_end.resolve_right fun one => one (iff_of_true (h.below.mp low) (h.above.mp high))

theorem nonempty (h : Drift A B) (full : A.Nonempty) : B.Nonempty := by
  by_contra none
  rw [Set.not_nonempty_iff_eq_empty] at none
  exact full.ne_empty (h.same (by simp [none]) (by simp [none]) ▸ none)

/-- Whoever has one value left had it before. -/
theorem value (h : Drift A B) {u : ℤ} (only : B = {u}) : A = {u} :=
  h.same (by simp [only]) (by simp [only]) ▸ only

theorem trans (h : Drift A B) (k : Drift B C) : Drift A C := by
  refine ⟨k.less.trans h.less, (h.few.union k.few).subset fun x ⟨here, gone⟩ => ?_, ?_⟩
  · by_cases stays : x ∈ B
    exacts [.inr ⟨stays, gone⟩, .inl ⟨here, stays⟩]
  · rcases h.one_end with rfl | one
    exacts [k.one_end, .inr one]

/-- Two drifts of one set, the second one with fewer numbers: the second one is a drift of the first. -/
theorem after (h : Drift A B) (k : Drift A C) (less : C ⊆ B) : Drift B C := by
  refine ⟨less, k.few.subset (Set.sdiff_subset_sdiff_left h.less), ?_⟩
  rcases k.one_end with rfl | one
  · exact .inl (less.antisymm h.less)
  · exact .inr (by rwa [h.below, h.above])

end Drift

/-! ## Terms -/

theorem bddBelow_mul {c : ℤ} (positive : 0 < c) {A : Set ℤ} : BddBelow ((c * ·) '' A) ↔ BddBelow A := by
  constructor
  · rintro ⟨m, low⟩
    exact ⟨m / c, fun x here => Int.ediv_le_of_le_mul positive (by
      have := low ⟨x, here, rfl⟩
      simpa [mul_comm] using this)⟩
  · rintro ⟨m, low⟩
    exact ⟨c * m, by rintro _ ⟨x, here, rfl⟩; exact mul_le_mul_of_nonneg_left (low here) positive.le⟩

theorem bddAbove_mul {c : ℤ} (positive : 0 < c) {A : Set ℤ} : BddAbove ((c * ·) '' A) ↔ BddAbove A := by
  constructor
  · rintro ⟨m, high⟩
    exact ⟨m / c, fun x here => (Int.le_ediv_iff_mul_le positive).mpr (by
      have := high ⟨x, here, rfl⟩
      simpa [mul_comm] using this)⟩
  · rintro ⟨m, high⟩
    exact ⟨c * m, by rintro _ ⟨x, here, rfl⟩; exact mul_le_mul_of_nonneg_left (high here) positive.le⟩

/-- A factor keeps the ends or exchanges them, so it keeps how many there are. -/
theorem one_end_mul {c : ℤ} (nonzero : c ≠ 0) (A : Set ℤ) :
    (BddBelow ((c * ·) '' A) ↔ BddAbove ((c * ·) '' A)) ↔ (BddBelow A ↔ BddAbove A) := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have turned : (c * ·) '' A = Neg.neg '' ((-c * ·) '' A) := by
      rw [Set.image_image]
      exact Set.image_congr fun x _ => by ring
    rw [turned, Set.image_neg_eq_neg, bddBelow_neg, bddAbove_neg, bddAbove_mul (neg_pos.mpr negative),
      bddBelow_mul (neg_pos.mpr negative)]
    exact Iff.comm
  · rw [bddBelow_mul positive, bddAbove_mul positive]

theorem bddBelow_sub (c : ℤ) {A : Set ℤ} : BddBelow ((c - ·) '' A) ↔ BddAbove A := by
  constructor
  · rintro ⟨m, low⟩
    exact ⟨c - m, fun x here => by have := low ⟨x, here, rfl⟩; simp only at this; omega⟩
  · rintro ⟨m, high⟩
    exact ⟨c - m, by rintro _ ⟨x, here, rfl⟩; have := high here; simp only; omega⟩

theorem bddAbove_sub (c : ℤ) {A : Set ℤ} : BddAbove ((c - ·) '' A) ↔ BddBelow A := by
  constructor
  · rintro ⟨m, high⟩
    exact ⟨c - m, fun x here => by have := high ⟨x, here, rfl⟩; simp only at this; omega⟩
  · rintro ⟨m, low⟩
    exact ⟨c - m, by rintro _ ⟨x, here, rfl⟩; have := low here; simp only; omega⟩

theorem Drift.mul {A B : Set ℤ} (h : Drift A B) (c : ℤ) : Drift ((c * ·) '' A) ((c * ·) '' B) := by
  refine ⟨Set.image_mono h.less, (h.few.image _).subset (Set.subset_image_sdiff _ _ _), ?_⟩
  rcases h.one_end with rfl | one
  · exact .inl rfl
  · by_cases zero : c = 0
    · subst zero
      rcases A.eq_empty_or_nonempty with rfl | full
      · exact .inl (by rw [Set.subset_empty_iff.mp h.less])
      · exact .inl (by simp [(h.nonempty full).image_const, full.image_const])
    · exact .inr (one_end_mul zero A |>.not.mpr one)

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- All sets drift, or stay as they are. -/
def Drifts (D E : Sets Q) : Prop := ∀ q, Drift (D.ofDual q) (E.ofDual q)

variable {a : Q → ℤ} {b : ℤ} {D E : Sets Q}

omit [Fintype Q] [DecidableEq Q] in
/-- A term that has a least value after a drift had one before. If this has moved, the term has no greatest one. -/
theorem least_before {q : Q} (h : Drift (D.ofDual q) (E.ofDual q)) {l : ℤ} (least : IsLeast (termValues a E q) l) :
    ∃ m, IsLeast (termValues a D q) m ∧ (m = l ∨ ¬ BddAbove (termValues a D q)) := by
  have term : Drift (termValues a D q) (termValues a E q) := h.mul (a q)
  have low : BddBelow (termValues a D q) := term.below.mp ⟨l, least.2⟩
  obtain ⟨m, here⟩ | none := least_or_below ⟨l, term.less least.1⟩
  · refine ⟨m, here, term.one_end.imp (fun same => ?_) fun one high => one (iff_of_true low high)⟩
    rw [← same] at here
    exact here.unique least
  · obtain ⟨n, bound⟩ := low
    obtain ⟨x, here, le⟩ := none (n - 1)
    have := bound here
    omega

/-! ## At most -/

/-- A sum that rests answers drifts with drifts. -/
theorem trim_drifts (full : ∀ q, (D.ofDual q).Nonempty) (rest : trim a b D = D) (drifts : Drifts D E) :
    Drifts D (trim a b E) := by
  intro i
  have fullE := fun q => (drifts q).nonempty (full q)
  by_cases all : ∀ j, j ≠ i → ∃ l, IsLeast (termValues a E j) l
  swap
  · push Not at all
    obtain ⟨j, other, none⟩ := all
    rw [trim_of_unbounded fullE other none]
    exact drifts i
  choose! l least using all
  have before := fun j (other : j ≠ i) => least_before (drifts j) (least j other)
  choose! m low same using before
  have bound : ∀ v ∈ D.ofDual i, a i * v + ∑ q ∈ univ.erase i, m q ≤ b := fun v here =>
    ((mem_trim_of_least full low).mp (by rwa [rest])).2
  by_cases quiet : ∀ j, j ≠ i → m j = l j
  · -- No least value that the sum looks at has moved.
    have stays : (trim a b E).ofDual i = E.ofDual i := by
      ext v
      rw [mem_trim_of_least fullE least]
      refine and_iff_left_of_imp fun here => ?_
      rw [← sum_congr rfl fun q hq => quiet q (ne_of_mem_erase hq)]
      exact bound v ((drifts i).less here)
    rw [stays]
    exact drifts i
  · push Not at quiet
    obtain ⟨j, other, moved⟩ := quiet
    have open_term := (same j other).resolve_left moved
    -- The sum does not bound the term of `j`, so that of `i` has no least value.
    have none : ∀ k, ¬ IsLeast (termValues a D i) k := by
      intro k hk
      have others : ∀ q, q ≠ j → IsLeast (termValues a D q) (Function.update m i k q) := by
        intro q hq
        by_cases h : q = i
        · subst h
          simpa using hk
        · simpa [h] using low q h
      refine open_term ⟨b - ∑ q ∈ univ.erase j, Function.update m i k q, ?_⟩
      rintro _ ⟨v, here, rfl⟩
      have := ((mem_trim_of_least full others).mp (show v ∈ (trim a b D).ofDual j by rwa [rest])).2
      simp only
      omega
    have nonzero : a i ≠ 0 := fun zero => none 0 ((least_iff_of_zero a D zero).mpr ⟨full i, rfl⟩)
    refine ⟨fun v here => (drifts i).less here.1, ?_, .inr fun both => ?_⟩
    · refine ((drifts i).few.union ((Set.finite_Ioc (b - ∑ q ∈ univ.erase i, l q)
        (b - ∑ q ∈ univ.erase i, m q)).preimage (mul_right_injective₀ nonzero).injOn)).subset ?_
      rintro v ⟨here, gone⟩
      by_cases hE : v ∈ E.ofDual i
      · refine .inr ⟨?_, ?_⟩
        · by_contra le
          exact gone ((mem_trim_of_least fullE least).mpr ⟨hE, by simp only at le; omega⟩)
        · have := bound v here
          simp only
          omega
      · exact .inl ⟨here, hE⟩
    · have high : BddAbove (termValues a D i) := ⟨b - ∑ q ∈ univ.erase i, m q, by
        rintro _ ⟨v, here, rfl⟩
        have := bound v here
        simp only
        omega⟩
      have low : ¬ BddBelow (termValues a D i) := fun ⟨n, bound⟩ => by
        obtain ⟨k, hk⟩ | below := least_or_below ((full i).image (a i * ·))
        · exact none k hk
        · obtain ⟨x, here, le⟩ := below (n - 1)
          have := bound here
          omega
      exact low (((one_end_mul nonzero (D.ofDual i)).mpr both).mpr high)

/-! ## Equal -/

omit [Fintype Q] [DecidableEq Q] in
theorem onlyValue_drifts (drifts : Drifts D E) : onlyValue D = onlyValue E := by
  funext q
  refine Set.ext fun v => ⟨(drifts q).less.trans, fun only => ?_⟩
  have few : (E.ofDual q).Finite := (Set.finite_singleton v).subset only
  exact ((drifts q).same few.bddBelow few.bddAbove).superset.trans only

/-- The filter by remainders does not even notice. -/
theorem divisors_drifts (rest : (divisors a b).apply D = D) (drifts : Drifts D E) :
    (divisors a b).apply E = E :=
  divisors_listens a b (fun q => (drifts q).less) (onlyValue_drifts drifts) rest

/-- Between the last two unknowns of an equation the sets are carried over with their gaps. -/
theorem pair_drifts {i j : Q} (two : j ≠ i) (nonzero : a i ≠ 0 ∧ a j ≠ 0) {u : Q → ℤ}
    (known : ∀ q, q ≠ i → q ≠ j → D.ofDual q = {u q}) (rest : (common single (equals a b)).apply D = D)
    (drifts : Drifts D E) : Drift (D.ofDual i) (((common single (equals a b)).apply E).ofDual i) := by
  have knownE : ∀ q, q ≠ i → q ≠ j → E.ofDual q = {u q} := fun q hi hj => by
    have few : (E.ofDual q).Finite := (Set.finite_singleton (u q)).subset (known q hi hj ▸ (drifts q).less)
    rw [(drifts q).same few.bddBelow few.bddAbove, known q hi hj]
  set c := b - ∑ q ∈ (univ.erase i).erase j, a q * u q with hc
  have partner : ∀ v ∈ D.ofDual i, ∃ y ∈ D.ofDual j, a i * v + a j * y = c := fun v here =>
    ((equals_pair a b two known v).mp (by rwa [rest])).2
  have back : ∀ y ∈ D.ofDual j, ∃ v ∈ D.ofDual i, a i * v + a j * y = c := fun y here => by
    obtain ⟨-, v, hv, eq⟩ := (equals_pair a b two.symm
      (fun q hj hi => known q hi hj) y).mp (by rwa [rest])
    exact ⟨v, hv, by rw [hc, erase_right_comm]; linarith⟩
  have member : ∀ v, v ∈ ((common single (equals a b)).apply E).ofDual i ↔
      v ∈ E.ofDual i ∧ ∃ y ∈ E.ofDual j, a i * v + a j * y = c := equals_pair a b two knownE
  -- The terms of `i` are what the terms of `j` leave of `c`.
  have mirrored : (a i * ·) '' D.ofDual i = (c - ·) '' ((a j * ·) '' D.ofDual j) := by
    ext t
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, eq⟩ := partner v hv
      exact ⟨y, hy, by linarith⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨v, hv, eq⟩ := back y hy
      exact ⟨v, hv, by linarith⟩
  refine ⟨fun v here => (drifts i).less ((member v).mp here).1, ?_, ?_⟩
  · have gone : ((c - a i * ·) ⁻¹' ((a j * ·) '' (D.ofDual j \ E.ofDual j))).Finite :=
      ((drifts j).few.image _).preimage (fun x _ y _ eq => mul_left_cancel₀ nonzero.1 (by linarith))
    refine ((drifts i).few.union gone).subset ?_
    rintro v ⟨here, out⟩
    by_cases hE : v ∈ E.ofDual i
    · obtain ⟨y, hy, eq⟩ := partner v here
      refine .inr ⟨y, ⟨hy, fun hy' => out ((member v).mpr ⟨hE, y, hy', eq⟩)⟩, ?_⟩
      simp only
      linarith
    · exact .inl ⟨here, hE⟩
  · rcases (drifts i).one_end with same_i | one
    swap
    · exact .inr one
    rcases (drifts j).one_end with same_j | one
    · refine .inl (Set.ext fun v => (member v).trans ?_)
      rw [same_i, same_j]
      exact and_iff_left_of_imp (partner v)
    · refine .inr fun both => one ((one_end_mul nonzero.2 _).mp ?_)
      have terms := (one_end_mul nonzero.1 (D.ofDual i)).mpr both
      rw [mirrored, bddBelow_sub, bddAbove_sub] at terms
      exact terms.symm

/-! ## All of them, in any order -/

omit [Fintype Q] [DecidableEq Q] in
/-- Each propagator answers drifts of the sets at which it has rested with drifts, and it has heard of nothing else.
Then they can run in any order and as often as one likes, and the sets of `E` do nothing but drift. -/
theorem run_drifts {I : Type*} (p : I → Propagator (Sets Q)) (rested : I → Sets Q)
    (answers : ∀ (i : I) (E : Sets Q), Drifts (rested i) E → Drifts (rested i) ((p i).apply E))
    (schedule : List I) (heard : ∀ i, Drifts (rested i) E) :
    Drifts E (schedule.foldl (fun E i => (p i).apply E) E) := by
  induction schedule generalizing E with
  | nil => exact fun q => .refl _
  | cons i rest step =>
    have first : Drifts E ((p i).apply E) := fun q =>
      (heard i q).after (answers i E (heard i) q) ((p i).le_apply E q)
    exact fun q => (first q).trans (step (fun k q => (heard k q).trans (first q)) q)

/-! ## Examples -/

namespace Examples

/-- `x ≥ y + 1`, where `x` begins at `1`. If `y` begins at `5` now, `x` begins at `6`. That is a drift again. -/
theorem counting : trim ![-1, 1] (-1) (OrderDual.toDual ![Set.Ici 1, Set.Ici 5]) =
    (OrderDual.toDual ![Set.Ici 6, Set.Ici 5] : Sets (Fin 2)) := by
  have full : ∀ q : Fin 2, ((OrderDual.toDual ![Set.Ici 1, Set.Ici 5] : Sets (Fin 2)).ofDual q).Nonempty :=
    Fin.forall_fin_two.mpr ⟨Set.nonempty_Ici, Set.nonempty_Ici⟩
  refine OrderDual.ofDual.injective (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · ext v
    rw [mem_trim_of_least (l := ![0, 5]) full fun q other => by
      obtain rfl := Fin.eq_one_of_ne_zero q other
      exact (least_iff_of_pos _ _ (by decide)).mpr ⟨5, isLeast_Ici, rfl⟩]
    simp [show univ.erase (0 : Fin 2) = {1} by decide]
    omega
  · refine trim_of_unbounded (j := 0) full (by decide) fun l least => ?_
    obtain ⟨m, bound, -⟩ := (least_iff_of_neg _ _ (by decide)).mp least
    exact (lt_add_one m).not_ge (bound.2 (show (1 : ℤ) ≤ m + 1 from (bound.1 : (1 : ℤ) ≤ m).trans (by omega)))

/-- With two ends it is otherwise. `x ≤ y` rests where both are `0` or `1`. If `0` goes from `x`, one value is
left for `y`. -/
theorem two_ends :
    trim ![1, -1] 0 (OrderDual.toDual ![Set.Icc 0 1, Set.Icc 0 1] : Sets (Fin 2)) =
      OrderDual.toDual ![Set.Icc 0 1, Set.Icc 0 1] ∧
    (trim ![1, -1] 0 (OrderDual.toDual ![{1}, Set.Icc 0 1] : Sets (Fin 2))).ofDual 1 = {1} := by
  constructor
  · refine trim_eq_self (l := ![0, -1]) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) ?_
    · exact (least_iff_of_pos _ _ (by decide)).mpr ⟨0, isLeast_Icc (by decide), rfl⟩
    · exact (least_iff_of_neg _ _ (by decide)).mpr ⟨1, isGreatest_Icc (by decide), rfl⟩
    · simp only [Fin.forall_fin_two]
      exact ⟨fun v h => by simpa using h.2, fun v h => by simpa using h.1⟩
  · ext v
    rw [mem_trim_slack (l := ![1, -1]) (Fin.forall_fin_two.mpr ⟨
      (least_iff_of_pos _ _ (by decide)).mpr ⟨1, isLeast_singleton, rfl⟩,
      (least_iff_of_neg _ _ (by decide)).mpr ⟨1, isGreatest_Icc (by decide), rfl⟩⟩)]
    simp
    omega

end Examples

end Mettapedia.Machines.ConstraintPropagation.LinearSums
