module

public import Mettapedia.Machines.ConstraintPropagation.RestingPoints
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic

/-!
# Sums of integers

Known is a set of integers for each of finitely many unknowns. The sets may have gaps and may be
unbounded. A term `a q * x q` has a least value if its set has a low end (for a positive
coefficient) or a high end (for a negative one).

* **At most** (`trim`). A value `v` of `x i` stays exactly when `a i * v` plus the least values of
  the other terms is at most `b`. If another term has no least value, nothing follows for `x i`.
  This is the strongest propagator there is, for all coefficients and also with gaps
  (`trim_eq_common`), although it looks at one end of each set only (`trim_listens`). It cuts an
  end off and makes no hole (`trim_upper`, `trim_lower`), and once is enough (`trim_trim`).
* **Different** (`strike`). Nothing follows while two unknowns have more than one value. If all but
  `x i` are known, one value of `x i` goes, or none if the coefficient does not divide
  (`strike_last`). This is the strongest as well (`strike_eq_common`), and it has to look only
  when an unknown gets down to one value (`strike_listens`).
* **Equal**. The two inequalities together have the right law (`equation_rests`), and they look at both
  ends of each set (`equation_listens`). For an unknown whose partners have coefficients `1` and `-1` and
  sets without gaps they give all that follows (`equals_exact`), and if this holds for every unknown,
  one pass is enough (`one_pass`). With a gap or with another coefficient they do not give all
  (`gap_not_seen`, `coefficient_not_seen`). If only two unknowns are open, all that follows can be
  computed from their sets (`equals_pair`), but then every value counts and the ends are not enough as a
  view (`ends_not_enough`). In general the strongest propagator would have to decide whether some of the
  coefficients add up to `b` (`strongest_decides_subset_sum`).
* **The remainder** (`divisors`). What an unknown needs has to be a multiple of the greatest common divisor
  of the partners that are open. This filter loses no solution, decides every solved case by itself
  (`divisors_rests`), and has to look again only when an unknown has got down to one value
  (`divisors_listens`). If the partners are not restricted, nothing else follows (`divisor_exact`).

An unknown must not occur with coefficient `0` in a disequation (`zero_hides`), and a sum without
unknowns has to be decided at once (`RestingPoints.without_unknowns`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.LinearSums

open RestingPoints Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A set of integers for each unknown. -/
abbrev Sets (Q : Type*) := Domains (fun _ : Q => ℤ)

/-- The worlds whose sum lies in `B`. -/
def sumIn (a : Q → ℤ) (B : Set ℤ) : Set (Q → ℤ) := {w | ∑ q, a q * w q ∈ B}

abbrev atMost (a : Q → ℤ) (b : ℤ) : Set (Q → ℤ) := sumIn a (Set.Iic b)
abbrev equals (a : Q → ℤ) (b : ℤ) : Set (Q → ℤ) := sumIn a {b}
abbrev differs (a : Q → ℤ) (b : ℤ) : Set (Q → ℤ) := sumIn a {b}ᶜ

/-- The possible values of the term of `q`. -/
def termValues (a : Q → ℤ) (D : Sets Q) (q : Q) : Set ℤ := (a q * ·) '' D.ofDual q

variable (a : Q → ℤ) (b : ℤ) (D : Sets Q)

omit [Fintype Q] [DecidableEq Q] in
/-- With a positive coefficient the least value of a term comes from the low end. -/
theorem least_iff_of_pos {q : Q} (positive : 0 < a q) {l : ℤ} :
    IsLeast (termValues a D q) l ↔ ∃ m, IsLeast (D.ofDual q) m ∧ l = a q * m := by
  constructor
  · rintro ⟨⟨m, here, rfl⟩, below⟩
    exact ⟨m, ⟨here, fun x hx => le_of_mul_le_mul_left (below ⟨x, hx, rfl⟩) positive⟩, rfl⟩
  · rintro ⟨m, ⟨here, below⟩, rfl⟩
    refine ⟨⟨m, here, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (below hx) positive.le

omit [Fintype Q] [DecidableEq Q] in
/-- With a negative one it comes from the high end. -/
theorem least_iff_of_neg {q : Q} (negative : a q < 0) {l : ℤ} :
    IsLeast (termValues a D q) l ↔ ∃ m, IsGreatest (D.ofDual q) m ∧ l = a q * m := by
  constructor
  · rintro ⟨⟨m, here, rfl⟩, below⟩
    exact ⟨m, ⟨here, fun x hx => (mul_le_mul_left_of_neg negative).mp (below ⟨x, hx, rfl⟩)⟩, rfl⟩
  · rintro ⟨m, ⟨here, above⟩, rfl⟩
    refine ⟨⟨m, here, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonpos_left (above hx) negative.le

omit [Fintype Q] [DecidableEq Q] in
/-- With coefficient `0` the term is `0`, also if the set has no ends. -/
theorem least_iff_of_zero {q : Q} (zero : a q = 0) {l : ℤ} :
    IsLeast (termValues a D q) l ↔ (D.ofDual q).Nonempty ∧ l = 0 := by
  constructor
  · rintro ⟨⟨m, here, rfl⟩, -⟩
    exact ⟨⟨m, here⟩, by simp [zero]⟩
  · rintro ⟨⟨m, here⟩, rfl⟩
    refine ⟨⟨m, here, by simp [zero]⟩, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    simp [zero]

/-- What follows from any condition on the sum. -/
theorem stays_iff (B : Set ℤ) (i : Q) (v : ℤ) :
    v ∈ ((common single (sumIn a B)).apply D).ofDual i ↔ v ∈ D.ofDual i ∧
      ∃ x : Q → ℤ, (∀ q, q ≠ i → x q ∈ termValues a D q) ∧
        a i * v + ∑ q ∈ univ.erase i, x q ∈ B := by
  rw [domain_consistency]
  constructor
  · rintro ⟨w, solution, fits, rfl⟩
    refine ⟨fits i, fun q => a q * w q, fun q _ => ⟨w q, fits q, rfl⟩, ?_⟩
    rwa [add_sum_erase univ (fun q => a q * w q) (mem_univ i)]
  · rintro ⟨here, x, values, total⟩
    choose! y fits same using values
    refine ⟨Function.update y i v, ?_, fun q => ?_, Function.update_self ..⟩
    · rw [sumIn, Set.mem_ofPred_eq, ← add_sum_erase univ _ (mem_univ i), Function.update_self,
        sum_congr rfl fun q hq => ?_]
      · exact total
      · rw [Function.update_of_ne (ne_of_mem_erase hq)]
        exact same q (ne_of_mem_erase hq)
    · by_cases h : q = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact fits q h

/-! ## At most -/

theorem least_or_below {A : Set ℤ} (full : A.Nonempty) :
    (∃ l, IsLeast A l) ∨ ∀ n, ∃ x ∈ A, x ≤ n := by
  by_contra! h
  obtain ⟨none, n, above⟩ := h
  obtain ⟨l, here, least⟩ :=
    Int.exists_least_of_bdd (P := (· ∈ A)) ⟨n, fun z hz => (above z hz).le⟩ full
  exact none l ⟨here, fun z hz => least z hz⟩

omit [Fintype Q] in
/-- A sum of independent terms can be brought down to `n` unless their least values, if all have
one, already exceed it together. -/
theorem exists_sum_le_iff (s : Finset Q) {A : Q → Set ℤ} (full : ∀ q ∈ s, (A q).Nonempty) (n : ℤ) :
    (∃ x : Q → ℤ, (∀ q ∈ s, x q ∈ A q) ∧ ∑ q ∈ s, x q ≤ n) ↔
      ∀ l : Q → ℤ, (∀ q ∈ s, IsLeast (A q) (l q)) → ∑ q ∈ s, l q ≤ n := by
  constructor
  · rintro ⟨x, values, le⟩ l least
    exact (sum_le_sum fun q hq => (least q hq).2 (values q hq)).trans le
  · intro bound
    by_cases all : ∀ q ∈ s, ∃ l, IsLeast (A q) l
    · choose! l least using all
      exact ⟨l, fun q hq => (least q hq).1, bound l least⟩
    · push Not at all
      obtain ⟨j, hj, none⟩ := all
      choose! u fits using full
      obtain ⟨y, hy, le⟩ := ((least_or_below ⟨u j, fits j hj⟩).resolve_left
        fun ⟨l, hl⟩ => none l hl) (n - ∑ q ∈ s.erase j, u q)
      refine ⟨Function.update u j y, fun q hq => ?_, ?_⟩
      · by_cases h : q = j
        · subst h
          rwa [Function.update_self]
        · rw [Function.update_of_ne h]
          exact fits q hq
      · rw [← add_sum_erase s _ hj, Function.update_self,
          sum_congr rfl fun q hq => Function.update_of_ne (ne_of_mem_erase hq) y u]
        exact le_sub_iff_add_le.mp le

/-- A value of `i` stays exactly when it and the least values of the other terms make at most `b`.
If one of the others has no least value, there is no such `l` and every value stays. An empty set
is a contradiction. -/
def trim (D : Sets Q) : Sets Q := OrderDual.toDual fun i =>
  {v ∈ D.ofDual i | (∀ q, (D.ofDual q).Nonempty) ∧
    ∀ l : Q → ℤ, (∀ q, q ≠ i → IsLeast (termValues a D q) (l q)) →
      a i * v + ∑ q ∈ univ.erase i, l q ≤ b}

/-- The ends are enough, for all coefficients and with gaps. -/
theorem trim_eq_common : trim a b D = (common single (atMost a b)).apply D := by
  by_cases full : ∀ q, (D.ofDual q).Nonempty
  · refine OrderDual.ofDual.injective (funext fun i => Set.ext fun v => ?_)
    rw [stays_iff]
    refine and_congr_right fun _ => ?_
    have terms : ∀ q ∈ univ.erase i, (termValues a D q).Nonempty := fun q _ => (full q).image _
    have key := exists_sum_le_iff _ terms (b - a i * v)
    simp only [mem_erase, mem_univ, and_true, le_sub_iff_add_le'] at key
    exact (and_iff_right full).trans key.symm
  · have none : Open single D = ∅ := open_eq_empty_iff.mpr (by
      push Not at full
      exact full)
    rw [common_eq_top single (by rw [none, Set.empty_inter])]
    exact OrderDual.ofDual.injective (funext fun i =>
      Set.eq_empty_of_forall_notMem fun v hv => full hv.2.1)

/-- Both halves: it rests exactly where the sum is at most `b`. -/
theorem trim_rests [Nonempty Q] : rests single (trim a b) = atMost a b := by
  rw [show trim a b = (common single (atMost a b)).apply from funext (trim_eq_common a b)]
  exact domains_rests _

theorem trim_trim : trim a b (trim a b D) = trim a b D := by
  simp only [trim_eq_common, common_idempotent]

variable {a b D}

/-- If the other terms have the least values `l`, this is the test for `v`. -/
theorem mem_trim_of_least {i : Q} {v : ℤ} (full : ∀ q, (D.ofDual q).Nonempty) {l : Q → ℤ}
    (least : ∀ q, q ≠ i → IsLeast (termValues a D q) (l q)) :
    v ∈ (trim a b D).ofDual i ↔ v ∈ D.ofDual i ∧ a i * v + ∑ q ∈ univ.erase i, l q ≤ b := by
  refine and_congr_right fun _ => (and_iff_right full).trans
    ⟨fun h => h l least, fun h m other => ?_⟩
  rwa [sum_congr rfl fun q hq =>
    (other q (ne_of_mem_erase hq)).unique (least q (ne_of_mem_erase hq))]

/-- If one of the other terms has no least value, nothing follows. -/
theorem trim_of_unbounded {i j : Q} (full : ∀ q, (D.ofDual q).Nonempty) (other : j ≠ i)
    (none : ∀ l, ¬ IsLeast (termValues a D j) l) : (trim a b D).ofDual i = D.ofDual i :=
  Set.sep_eq_self_iff_mem_true.mpr fun _ _ => ⟨full, fun _ least => (none _ (least j other)).elim⟩

/-- With a least value for every term: a term may exceed its own by no more than what is left. -/
theorem mem_trim_slack {i : Q} {v : ℤ} {l : Q → ℤ} (least : ∀ q, IsLeast (termValues a D q) (l q)) :
    v ∈ (trim a b D).ofDual i ↔ v ∈ D.ofDual i ∧ a i * v ≤ l i + (b - ∑ q, l q) := by
  rw [mem_trim_of_least (fun q => (least q).nonempty.of_image) (fun q _ => least q),
    ← add_sum_erase univ l (mem_univ i)]
  exact and_congr_right fun _ => by constructor <;> intro <;> omega

/-- If all values pass this test, nothing changes. -/
theorem trim_eq_self {l : Q → ℤ} (least : ∀ q, IsLeast (termValues a D q) (l q))
    (fits : ∀ i, ∀ v ∈ D.ofDual i, a i * v ≤ l i + (b - ∑ q, l q)) : trim a b D = D :=
  OrderDual.ofDual.injective (funext fun i => Set.ext fun v =>
    (mem_trim_slack least).trans (and_iff_left_of_imp (fits i v)))

/-- A positive coefficient: the high end comes down, rounded down. -/
theorem trim_upper {i : Q} (full : ∀ q, (D.ofDual q).Nonempty) {l : Q → ℤ}
    (least : ∀ q, q ≠ i → IsLeast (termValues a D q) (l q)) (positive : 0 < a i) :
    (trim a b D).ofDual i = D.ofDual i ∩ Set.Iic ((b - ∑ q ∈ univ.erase i, l q) / a i) := by
  ext v
  rw [mem_trim_of_least full least, Set.mem_inter_iff, Set.mem_Iic, Int.le_ediv_iff_mul_le positive,
    mul_comm v, le_sub_iff_add_le]

/-- A negative coefficient: the low end goes up, rounded up. -/
theorem trim_lower {i : Q} (full : ∀ q, (D.ofDual q).Nonempty) {l : Q → ℤ}
    (least : ∀ q, q ≠ i → IsLeast (termValues a D q) (l q)) (negative : a i < 0) :
    (trim a b D).ofDual i = D.ofDual i ∩ Set.Ici (-((b - ∑ q ∈ univ.erase i, l q) / -a i)) := by
  ext v
  rw [mem_trim_of_least full least, Set.mem_inter_iff, Set.mem_Ici, neg_le,
    Int.le_ediv_iff_mul_le (neg_pos.mpr negative), neg_mul_neg, mul_comm v, le_sub_iff_add_le]

/-- There is no solution exactly when all terms have a least value and these make more than `b`. -/
theorem atMost_unsolvable_iff (full : ∀ q, (D.ofDual q).Nonempty) :
    Open single D ∩ atMost a b = ∅ ↔
      ∃ l : Q → ℤ, (∀ q, IsLeast (termValues a D q) (l q)) ∧ b < ∑ q, l q := by
  have key := exists_sum_le_iff univ (A := termValues a D) (fun q _ => (full q).image _) b
  simp only [mem_univ, true_imp_iff] at key
  rw [← not_iff_not, ← Ne, ← Set.nonempty_iff_ne_empty]
  push Not
  rw [← key]
  constructor
  · rintro ⟨w, possible, le⟩
    exact ⟨fun q => a q * w q, fun q => ⟨w q, mem_open.mp possible q, rfl⟩, le⟩
  · rintro ⟨x, values, le⟩
    choose w fits same using values
    exact ⟨w, mem_open.mpr fits, (sum_congr rfl fun q _ => same q).trans_le le⟩

open scoped Pointwise in
omit [Fintype Q] [DecidableEq Q] in
theorem termValues_neg (q : Q) : termValues (-a) D q = -termValues a D q := by
  ext z
  simp [termValues, neg_eq_iff_eq_neg]

omit [Fintype Q] [DecidableEq Q] in
theorem least_neg_iff {q : Q} {l : ℤ} :
    IsLeast (termValues (-a) D q) l ↔ IsGreatest (termValues a D q) (-l) := by
  rw [termValues_neg]
  exact ⟨fun h => ⟨h.1, fun x hx => le_neg.mp (h.2 (Set.neg_mem_neg.mpr hx))⟩,
    fun h => ⟨h.1, fun x hx => neg_le_neg_iff.mp (h.2 hx)⟩⟩

omit [DecidableEq Q] in
theorem atMost_neg (w : Q → ℤ) : w ∈ atMost (-a) (-b) ↔ b ≤ ∑ q, a q * w q := by
  simp [sumIn, sum_neg_distrib]

/-- The sum is at most `b` in all open worlds, and the propagator can leave, exactly when all terms
have a greatest value and these make at most `b`. -/
theorem atMost_entailed_iff (full : ∀ q, (D.ofDual q).Nonempty) :
    Open single D ⊆ atMost a b ↔
      ∃ h : Q → ℤ, (∀ q, IsGreatest (termValues a D q) (h q)) ∧ ∑ q, h q ≤ b := by
  have key := atMost_unsolvable_iff (a := -a) (b := -(b + 1)) full
  have same : Open single D ⊆ atMost a b ↔ Open single D ∩ atMost (-a) (-(b + 1)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    refine forall_congr' fun w => ?_
    rw [Set.mem_inter_iff, not_and, atMost_neg, Int.add_one_le_iff, not_lt]
    rfl
  rw [same, key]
  constructor
  · rintro ⟨l, least, more⟩
    refine ⟨-l, fun q => least_neg_iff.mp (least q), ?_⟩
    simp only [Pi.neg_apply, sum_neg_distrib]
    omega
  · rintro ⟨h, greatest, le⟩
    refine ⟨-h, fun q => least_neg_iff.mpr (by simpa using greatest q), ?_⟩
    simp only [Pi.neg_apply, sum_neg_distrib]
    omega

variable (a b D)

/-- The end that the sum looks at: the low one for a positive coefficient, the high one for a
negative one. A set of bounds is empty if there is no such end. -/
def ends (D : Sets Q) (q : Q) : Set ℤ :=
  if 0 < a q then lowerBounds (D.ofDual q) else upperBounds (D.ofDual q)

omit [Fintype Q] [DecidableEq Q] in
variable {a} in
theorem least_of_ends {D E : Sets Q} {q : Q} (fewer : E.ofDual q ⊆ D.ofDual q)
    (same : ends a D q = ends a E q) {l : ℤ} (least : IsLeast (termValues a E q) l) :
    IsLeast (termValues a D q) l := by
  refine ⟨Set.image_mono fewer least.1, ?_⟩
  rintro _ ⟨x, here, rfl⟩
  obtain ⟨m, _, rfl⟩ := least.1
  rcases lt_trichotomy (a q) 0 with negative | zero | positive
  · obtain ⟨n, end_, eq⟩ := (least_iff_of_neg a E negative).mp least
    simp only [ends, not_lt.mpr negative.le, ite_false] at same
    have bound : n ∈ upperBounds (D.ofDual q) := same ▸ end_.2
    exact eq.trans_le (mul_le_mul_of_nonpos_left (bound here) negative.le)
  · simp [zero]
  · obtain ⟨n, end_, eq⟩ := (least_iff_of_pos a E positive).mp least
    simp only [ends, positive, ite_true] at same
    have bound : n ∈ lowerBounds (D.ofDual q) := same ▸ end_.2
    exact eq.trans_le (mul_le_mul_of_nonneg_left (bound here) positive.le)

omit [Fintype Q] [DecidableEq Q] in
variable {a} in
theorem nonempty_of_ends {D E : Sets Q} {q : Q} (full : (D.ofDual q).Nonempty)
    (same : ends a D q = ends a E q) : (E.ofDual q).Nonempty := by
  obtain ⟨x, here⟩ := full
  by_contra empty
  rw [Set.not_nonempty_iff_eq_empty] at empty
  unfold ends at same
  split_ifs at same
  · have : x + 1 ∈ lowerBounds (D.ofDual q) := by rw [same, empty]; simp
    exact (lt_add_one x).not_ge (this here)
  · have : x - 1 ∈ upperBounds (D.ofDual q) := by rw [same, empty]; simp
    exact (sub_one_lt x).not_ge (this here)

/-- The sum has to look again only if one of these ends has moved. A hole in the middle or a move
of the other end wakes nobody. -/
theorem trim_listens : Listens (trim a b) (ends a) := by
  intro D E more same quiet
  refine le_antisymm (fun i v here => ?_) (trim_eq_common a b E ▸ (common single _).le_apply E)
  have stays : v ∈ (trim a b D).ofDual i := by
    rw [quiet]
    exact more i here
  exact ⟨here, fun q => nonempty_of_ends (stays.2.1 q) (congrFun same q), fun l least =>
    stays.2.2 l fun q other => least_of_ends (more q) (congrFun same q) (least q other)⟩

/-! ## Different -/

/-- A value of `i` goes only if all other unknowns are known and it makes the sum `b`. -/
def strike (D : Sets Q) : Sets Q := OrderDual.toDual fun i =>
  {v ∈ D.ofDual i | (∀ q, (D.ofDual q).Nonempty) ∧
    ∀ u : Q → ℤ, (∀ q, q ≠ i → D.ofDual q = {u q}) →
      a i * v + ∑ q ∈ univ.erase i, a q * u q ≠ b}

/-- Nothing more follows from a disequation. -/
theorem strike_eq_common (nonzero : ∀ q, a q ≠ 0) :
    strike a b D = (common single (differs a b)).apply D := by
  by_cases full : ∀ q, (D.ofDual q).Nonempty
  · refine OrderDual.ofDual.injective (funext fun i => Set.ext fun v => ?_)
    rw [stays_iff]
    refine and_congr_right fun _ => (and_iff_right full).trans ⟨fun h => ?_, ?_⟩
    · by_cases known : ∀ q, q ≠ i → ∃ u, D.ofDual q = {u}
      · choose! u only using known
        exact ⟨fun q => a q * u q, fun q other => ⟨u q, only q other ▸ rfl, rfl⟩, h u only⟩
      · push Not at known
        obtain ⟨j, other, several⟩ := known
        choose y fits using full
        obtain ⟨z, hz, new⟩ : ∃ z ∈ D.ofDual j, z ≠ y j := by
          by_contra! all
          exact several (y j) (Set.eq_singleton_iff_unique_mem.mpr ⟨fits j, all⟩)
        have values (z : ℤ) (hz : z ∈ D.ofDual j) (q : Q) (_ : q ≠ i) :
            a q * Function.update y j z q ∈ termValues a D q := by
          refine ⟨_, ?_, rfl⟩
          by_cases h : q = j
          · subst h
            rwa [Function.update_self]
          · rw [Function.update_of_ne h]
            exact fits q
        have total (z : ℤ) : ∑ q ∈ univ.erase i, a q * Function.update y j z q =
            a j * z + ∑ q ∈ (univ.erase i).erase j, a q * y q := by
          rw [← add_sum_erase _ _ (mem_erase.mpr ⟨other, mem_univ j⟩), Function.update_self,
            sum_congr rfl fun q hq => by rw [Function.update_of_ne (ne_of_mem_erase hq)]]
        by_cases first : a i * v + ∑ q ∈ univ.erase i, a q * Function.update y j (y j) q = b
        · refine ⟨_, values z hz, fun second => new ?_⟩
          rw [Set.mem_singleton_iff, total] at second
          rw [total] at first
          exact mul_left_cancel₀ (nonzero j) (by linarith)
        · exact ⟨_, values (y j) (fits j), first⟩
    · rintro ⟨x, values, different⟩ u only
      rwa [sum_congr rfl fun q hq => ?_] at different
      obtain ⟨y, hy, same⟩ := values q (ne_of_mem_erase hq)
      rw [only q (ne_of_mem_erase hq)] at hy
      rw [← same, Set.mem_singleton_iff.mp hy]
  · have none : Open single D = ∅ := open_eq_empty_iff.mpr (by
      push Not at full
      exact full)
    rw [common_eq_top single (by rw [none, Set.empty_inter])]
    exact OrderDual.ofDual.injective (funext fun i =>
      Set.eq_empty_of_forall_notMem fun v hv => full hv.2.1)

/-- Both halves: it rests exactly where the sum is different from `b`. -/
theorem strike_rests [Nonempty Q] (nonzero : ∀ q, a q ≠ 0) :
    rests single (strike a b) = differs a b := by
  rw [show strike a b = (common single (differs a b)).apply from
    funext fun D => strike_eq_common a b D nonzero]
  exact domains_rests _

variable {a b D}

/-- Nothing follows while two unknowns have more than one value. -/
theorem strike_two_open (full : ∀ q, (D.ofDual q).Nonempty) {i j : Q} (two : i ≠ j)
    (first : (D.ofDual i).Nontrivial) (second : (D.ofDual j).Nontrivial) : strike a b D = D := by
  refine OrderDual.ofDual.injective (funext fun k =>
    Set.sep_eq_self_iff_mem_true.mpr fun v _ => ⟨full, fun u only => ?_⟩)
  by_cases h : i = k
  · subst h
    exact (Set.not_nontrivial_singleton (only j two.symm ▸ second)).elim
  · exact (Set.not_nontrivial_singleton (only i h ▸ first)).elim

/-- If all but `i` are known, the value that would make the sum `b` goes. -/
theorem strike_last {i : Q} {u : Q → ℤ} (known : ∀ q, q ≠ i → D.ofDual q = {u q}) :
    (strike a b D).ofDual i =
      {v ∈ D.ofDual i | a i * v ≠ b - ∑ q ∈ univ.erase i, a q * u q} := by
  refine Set.ext fun v => and_congr_right fun here => ?_
  have full (q : Q) : (D.ofDual q).Nonempty := by
    by_cases h : q = i
    · exact h ▸ ⟨v, here⟩
    · exact known q h ▸ Set.singleton_nonempty _
  rw [and_iff_right full, Ne, eq_sub_iff_add_eq]
  refine ⟨fun h => h u known, fun h x only => ?_⟩
  rwa [sum_congr rfl fun q hq => by rw [Set.singleton_injective
    ((only q (ne_of_mem_erase hq)).symm.trans (known q (ne_of_mem_erase hq)))]]

theorem strike_last_of_dvd {i : Q} {u : Q → ℤ} (known : ∀ q, q ≠ i → D.ofDual q = {u q})
    (nonzero : a i ≠ 0) (divides : a i ∣ b - ∑ q ∈ univ.erase i, a q * u q) :
    (strike a b D).ofDual i = D.ofDual i \ {(b - ∑ q ∈ univ.erase i, a q * u q) / a i} := by
  rw [strike_last known]
  refine Set.ext fun v => and_congr_right fun _ => not_congr ?_
  rw [Set.mem_singleton_iff, eq_comm,
    Int.ediv_eq_iff_eq_mul_right nonzero divides |>.symm.trans eq_comm]

theorem strike_last_of_not_dvd {i : Q} {u : Q → ℤ} (known : ∀ q, q ≠ i → D.ofDual q = {u q})
    (rest : ¬ a i ∣ b - ∑ q ∈ univ.erase i, a q * u q) : (strike a b D).ofDual i = D.ofDual i := by
  rw [strike_last known]
  exact Set.sep_eq_self_iff_mem_true.mpr fun v _ same => rest ⟨v, same.symm⟩

/-- When this has happened, the disequation holds in all open worlds and can leave. -/
theorem strike_leaves {i : Q} {u : Q → ℤ} (known : ∀ q, q ≠ i → D.ofDual q = {u q}) :
    Open single (strike a b D) ⊆ differs a b := by
  intro w possible same
  have fits := mem_open.mp possible
  refine (fits i).2.2 u known ?_
  rw [← show ∑ q, a q * w q = b from same, ← add_sum_erase univ _ (mem_univ i)]
  refine congrArg (a i * w i + ·) (sum_congr rfl fun q hq => ?_)
  have here := (fits q).1
  rw [known q (ne_of_mem_erase hq)] at here
  rw [Set.mem_singleton_iff.mp here]

variable (a b)

/-- The value of an unknown if there is only one left. Empty, if there are more. -/
def onlyValue (D : Sets Q) (q : Q) : Set ℤ := {v | D.ofDual q ⊆ {v}}

omit [Fintype Q] [DecidableEq Q] in
theorem full_of_onlyValue {D E : Sets Q} (full : ∀ q, (D.ofDual q).Nonempty)
    (same : onlyValue D = onlyValue E) (q : Q) : (E.ofDual q).Nonempty := by
  obtain ⟨x, hx⟩ := full q
  by_contra empty
  rw [Set.not_nonempty_iff_eq_empty] at empty
  have all : x + 1 ∈ onlyValue D q := by
    rw [congrFun same q]
    simp [onlyValue, empty]
  exact (lt_add_one x).ne (all hx)

omit [Fintype Q] [DecidableEq Q] in
theorem eq_of_onlyValue {D E : Sets Q} {q : Q} {u : ℤ} (more : E.ofDual q ⊆ D.ofDual q)
    (same : onlyValue D q = onlyValue E q) (only : E.ofDual q = {u}) : D.ofDual q = {u} := by
  have one : u ∈ onlyValue D q := same ▸ only.subset
  exact Set.eq_singleton_iff_unique_mem.mpr
    ⟨more (only ▸ Set.mem_singleton u), fun x hx => one hx⟩

/-- A disequation has to look again only if an unknown has got down to one value. -/
theorem strike_listens : Listens (strike a b) onlyValue := by
  intro D E more same quiet
  refine le_antisymm (fun i v here => ?_) (fun i v h => h.1)
  have stays : v ∈ (strike a b D).ofDual i := by
    rw [quiet]
    exact more i here
  exact ⟨here, full_of_onlyValue stays.2.1 same, fun u only => stays.2.2 u fun q other =>
    eq_of_onlyValue (more q) (congrFun same q) (only q other)⟩

/-! ## Equal -/

omit [DecidableEq Q] in
theorem equals_eq_inter : equals a b = atMost a b ∩ atMost (-a) (-b) := by
  ext w
  rw [Set.mem_inter_iff, atMost_neg]
  exact le_antisymm_iff

/-- An equation as two propagators, one for each inequality. -/
def equation (up : Bool) : Propagator (Sets Q) :=
  if up then common single (atMost (-a) (-b)) else common single (atMost a b)

omit [DecidableEq Q] in
/-- Both rest at a solved case exactly if the equation holds. -/
theorem equation_rests [Nonempty Q] (w : Q → ℤ) :
    Quiescent (equation a b) (single w) ↔ ∑ q, a q * w q = b := by
  rw [all_rest_iff single (laws := fun up => if up then atMost (-a) (-b) else atMost a b)
    (by rintro (_ | _) <;> exact domains_rests _), Set.mem_iInter, Bool.forall_bool]
  exact (Set.ext_iff.mp (equals_eq_inter a b) w).symm

/-- Both ends of each set. -/
def bothEnds (D : Sets Q) (q : Q) : Set ℤ × Set ℤ := (lowerBounds (D.ofDual q), upperBounds (D.ofDual q))

/-- The two inequalities have to look again only if an end has moved. -/
theorem equation_listens (up : Bool) : Listens (equation a b up).apply bothEnds := by
  have ends_of (a : Q → ℤ) {D E : Sets Q} (same : bothEnds D = bothEnds E) : ends a D = ends a E := by
    funext q
    have both := congrFun same q
    unfold ends
    split
    exacts [congrArg Prod.fst both, congrArg Prod.snd both]
  have listens (a : Q → ℤ) (b : ℤ) : Listens (common single (atMost a b)).apply bothEnds := by
    rw [show (common single (atMost a b)).apply = trim a b from (funext (trim_eq_common a b)).symm]
    exact fun _ _ more same quiet => trim_listens a b more (ends_of a same) quiet
  cases up
  exacts [listens a b, listens (-a) (-b)]

open scoped Pointwise in
theorem ordConnected_add {A B : Set ℤ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    (A + B).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩ z ⟨low, high⟩
  change x + y ≤ z at low
  change z ≤ x' + y' at high
  by_cases h : z - y ≤ x'
  · exact ⟨z - y, hA.out hx hx' ⟨by omega, h⟩, y, hy, sub_add_cancel z y⟩
  · exact ⟨x', hx', z - x', hB.out hy hy' ⟨by omega, by omega⟩, add_sub_cancel x' z⟩

omit [Fintype Q] [DecidableEq Q] in
variable {a} in
theorem termValues_ordConnected {q : Q} (unit : a q = 1 ∨ a q = -1)
    (interval : (D.ofDual q).OrdConnected) : (termValues a D q).OrdConnected := by
  have same : termValues a D q = (a q * ·) ⁻¹' D.ofDual q := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases unit with h | h <;> simpa [h] using hx
    · intro hz
      exact ⟨a q * z, hz, by rcases unit with h | h <;> simp [h]⟩
  rw [same]
  rcases unit with h | h
  · exact interval.preimage_mono fun _ _ le => by simpa [h] using le
  · exact interval.preimage_anti fun _ _ le => by simpa [h] using le

open scoped Pointwise in
omit [Fintype Q] in
variable {a} in
theorem sums_ordConnected (s : Finset Q) (units : ∀ q ∈ s, a q = 1 ∨ a q = -1)
    (intervals : ∀ q ∈ s, (D.ofDual q).OrdConnected) :
    (∑ q ∈ s, termValues a D q).OrdConnected := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, ← Set.singleton_zero]
    exact Set.ordConnected_singleton
  | insert q s new ih =>
    rw [sum_insert new]
    exact ordConnected_add (termValues_ordConnected (units q (mem_insert_self q s))
      (intervals q (mem_insert_self q s)))
      (ih (fun p hp => units p (mem_insert_of_mem hp))
        fun p hp => intervals p (mem_insert_of_mem hp))

variable {a b} in
open scoped Pointwise in
/-- If the partners of `i` have coefficients `1` and `-1` and sets without gaps, the two
inequalities say all that follows for `i`. The coefficient of `i` and its own set do not matter. -/
theorem equals_exact {i : Q} (units : ∀ q, q ≠ i → a q = 1 ∨ a q = -1)
    (intervals : ∀ q, q ≠ i → (D.ofDual q).OrdConnected) (v : ℤ) :
    v ∈ ((common single (equals a b)).apply D).ofDual i ↔
      v ∈ (trim a b D).ofDual i ∧ v ∈ (trim (-a) (-b) D).ofDual i := by
  constructor
  · intro stays
    simp only [trim_eq_common]
    exact ⟨common_antitone single (equals_eq_inter a b ▸ Set.inter_subset_left) D i stays,
      common_antitone single (equals_eq_inter a b ▸ Set.inter_subset_right) D i stays⟩
  · simp only [trim_eq_common, stays_iff]
    rintro ⟨⟨here, x, values, low⟩, -, y, others, high⟩
    refine ⟨here, ?_⟩
    have connected := sums_ordConnected (a := a) (D := D) (univ.erase i)
      (fun q hq => units q (ne_of_mem_erase hq)) (fun q hq => intervals q (ne_of_mem_erase hq))
    have small : ∑ q ∈ univ.erase i, x q ∈ ∑ q ∈ univ.erase i, termValues a D q :=
      (Set.mem_finsetSum ..).mpr ⟨x, fun hq => values _ (ne_of_mem_erase hq), rfl⟩
    have large : ∑ q ∈ univ.erase i, -y q ∈ ∑ q ∈ univ.erase i, termValues a D q := by
      refine (Set.mem_finsetSum ..).mpr ⟨fun q => -y q, fun hq => ?_, rfl⟩
      obtain ⟨z, hz, same⟩ := others _ (ne_of_mem_erase hq)
      exact ⟨z, hz, by simp only [← same, Pi.neg_apply, neg_mul, neg_neg]⟩
    rw [Set.mem_Iic] at low high
    rw [Pi.neg_apply, neg_mul] at high
    rw [sum_neg_distrib] at large
    obtain ⟨z, fits, total⟩ := (Set.mem_finsetSum ..).mp
      (connected.out small large (show b - a i * v ∈ _ from ⟨by omega, by omega⟩))
    exact ⟨z, fun q other => fits (mem_erase.mpr ⟨other, mem_univ q⟩),
      by rw [total, Set.mem_singleton_iff]; omega⟩

variable {a} in
/-- If this holds for every unknown, one pass gives all that follows. With two unknowns or more it means that
all coefficients are `1` or `-1` and no set has a gap. A single unknown can have any coefficient and any
set. -/
theorem one_pass (units : ∀ i q, q ≠ i → a q = 1 ∨ a q = -1)
    (intervals : ∀ i q, q ≠ i → (D.ofDual q).OrdConnected) :
    trim (-a) (-b) (trim a b D) = (common single (equals a b)).apply D := by
  have first : Keeps single (equals a b) (trim a b) := fun D w h =>
    trim_eq_common a b D ▸ common_keeps single _ D ⟨h.1, (equals_eq_inter a b ▸ h.2).1⟩
  have second : Keeps single (equals a b) (trim (-a) (-b)) := fun D w h =>
    trim_eq_common (-a) (-b) D ▸ common_keeps single _ D ⟨h.1, (equals_eq_inter a b ▸ h.2).2⟩
  refine le_antisymm (common_strongest single (f := fun D => trim (-a) (-b) (trim a b D))
    (fun D w h => second _ ⟨first D h, h.2⟩) D) fun i v stays => ?_
  refine (equals_exact (units i) (intervals i) v).mpr ?_
  simp only [trim_eq_common] at stays ⊢
  exact ⟨(common single _).le_apply _ i stays,
    (common single _).monotone_apply ((common single _).le_apply D) i stays⟩

variable {a} in
/-- After this pass nobody has anything to add. -/
theorem one_pass_rests (units : ∀ i q, q ≠ i → a q = 1 ∨ a q = -1)
    (intervals : ∀ i q, q ≠ i → (D.ofDual q).OrdConnected) :
    Quiescent (equation a b) (trim (-a) (-b) (trim a b D)) := by
  rw [one_pass b units intervals]
  rintro (_ | _) <;> refine le_antisymm (le_trans ?_
    (common_idempotent single (equals a b) D).le) ((equation a b _).le_apply _)
  · exact common_antitone single (equals_eq_inter a b ▸ Set.inter_subset_left) _
  · exact common_antitone single (equals_eq_inter a b ▸ Set.inter_subset_right) _

/-! ### Two unknowns

If only two unknowns are open, the strongest propagator can be computed for whole sets: a value stays
if the value that it needs from the other one is there. So gaps are carried over. -/

theorem equals_pair {i j : Q} (two : j ≠ i) {u : Q → ℤ}
    (known : ∀ q, q ≠ i → q ≠ j → D.ofDual q = {u q}) (v : ℤ) :
    v ∈ ((common single (equals a b)).apply D).ofDual i ↔ v ∈ D.ofDual i ∧ ∃ y ∈ D.ofDual j,
      a i * v + a j * y = b - ∑ q ∈ (univ.erase i).erase j, a q * u q := by
  have inside : j ∈ univ.erase i := mem_erase.mpr ⟨two, mem_univ j⟩
  rw [stays_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, values, total⟩
    obtain ⟨y, hy, same⟩ := values j two
    refine ⟨y, hy, ?_⟩
    have rest : ∑ q ∈ (univ.erase i).erase j, x q = ∑ q ∈ (univ.erase i).erase j, a q * u q := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨other, hq⟩ := mem_erase.mp hq
      obtain ⟨z, hz, eq⟩ := values q (ne_of_mem_erase hq)
      rw [known q (ne_of_mem_erase hq) other] at hz
      rw [← eq, Set.mem_singleton_iff.mp hz]
    rw [Set.mem_singleton_iff, ← add_sum_erase _ x inside, rest, ← same] at total
    linarith
  · rintro ⟨y, hy, total⟩
    refine ⟨fun q => a q * Function.update u j y q, fun q other => ?_, ?_⟩
    · by_cases h : q = j
      · subst h
        exact ⟨y, hy, by simp⟩
      · refine ⟨u q, ?_, by simp [h]⟩
        rw [known q other h]
        exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff, ← add_sum_erase _ _ inside, Function.update_self,
        sum_congr rfl fun q hq => by rw [Function.update_of_ne (ne_of_mem_erase hq)]]
      linarith

/-! ### The remainder -/

/-- What the partners of `i` make together is a multiple of the greatest common divisor of their
coefficients. Those that are known already, here the ones in `F`, belong to the constant. So the
divisor can grow when another unknown gets its value. -/
theorem divisor_keeps {i : Q} {F : Finset Q} (separate : i ∉ F) {u w : Q → ℤ}
    (solution : w ∈ equals a b) (known : ∀ q ∈ F, w q = u q) :
    (univ \ insert i F).gcd a ∣ b - ∑ q ∈ F, a q * u q - a i * w i := by
  have split := sum_sdiff (f := fun q => a q * w q) (subset_univ (insert i F))
  have constant : ∑ q ∈ F, a q * w q = ∑ q ∈ F, a q * u q :=
    sum_congr rfl fun q hq => by rw [known q hq]
  rw [sum_insert separate, show ∑ q, a q * w q = b from solution, constant] at split
  rw [show b - ∑ q ∈ F, a q * u q - a i * w i = ∑ q ∈ univ \ insert i F, a q * w q by omega]
  exact dvd_sum fun q hq => (gcd_dvd hq).mul_right _

/-- The filter by remainders. For all sets `F` of unknowns that are known, what is left of `b` for the others
is a multiple of the greatest common divisor of their coefficients. The largest such `F` says the
most. -/
def divisors : Propagator (Sets Q) where
  apply D := OrderDual.toDual fun i => {v ∈ D.ofDual i | (∀ q, (D.ofDual q).Nonempty) ∧
    ∀ (F : Finset Q) (u : Q → ℤ), i ∉ F → (∀ q ∈ F, D.ofDual q = {u q}) →
      (univ \ insert i F).gcd a ∣ b - ∑ q ∈ F, a q * u q - a i * v}
  monotone_apply D E more i v := by
    rintro ⟨here, full, divides⟩
    refine ⟨more i here, fun q => (full q).mono (more q), fun F u separate known => ?_⟩
    exact divides F u separate fun q hq => Set.Nonempty.subset_singleton_iff (full q) |>.mp
      (known q hq ▸ more q)
  le_apply _ _ _ stays := stays.1

/-- It loses no solution of the equation, and it refuses every wrong solved case: if all partners are
known, their divisor is `0`, and only the right value is a multiple of it. -/
theorem divisors_rests [Nonempty Q] : rests single (divisors a b).apply = equals a b := by
  refine (rests_eq_iff single _ _).mpr ⟨fun D w ⟨possible, solution⟩ => ?_, fun w quiet => ?_⟩
  · refine mem_open.mpr fun i => ⟨mem_open.mp possible i, fun q => ⟨_, mem_open.mp possible q⟩,
      fun F u separate known => divisor_keeps a b separate solution fun q hq => ?_⟩
    simpa [known q hq] using mem_open.mp possible q
  · let i := Classical.arbitrary Q
    have stays : w i ∈ ((divisors a b).apply (single w)).ofDual i := by
      rw [show (divisors a b).apply (single w) = single w from quiet]
      exact Set.mem_singleton _
    have divides := stays.2.2 (univ.erase i) w (notMem_erase i univ) fun q _ => rfl
    rw [insert_erase (mem_univ i), sdiff_self, bot_eq_empty, gcd_empty, zero_dvd_iff] at divides
    change ∑ q, a q * w q = b
    rw [← add_sum_erase univ _ (mem_univ i)]
    omega

/-- It has to look again only if an unknown has got down to one value. -/
theorem divisors_listens : Listens (divisors a b).apply onlyValue := by
  intro D E more same quiet
  refine le_antisymm (fun i v here => ?_) ((divisors a b).le_apply E)
  have stays : v ∈ ((divisors a b).apply D).ofDual i := by
    rw [quiet]
    exact more i here
  refine ⟨here, full_of_onlyValue stays.2.1 same, fun F u separate known => ?_⟩
  refine stays.2.2 F u separate fun q hq => ?_
  exact eq_of_onlyValue (more q) (congrFun same q) (known q hq)

/-- If the partners are not restricted, nothing else follows. -/
theorem divisor_exact {i : Q} {F : Finset Q} (separate : i ∉ F) {u : Q → ℤ}
    (known : ∀ q ∈ F, D.ofDual q = {u q}) (free : ∀ q ∉ insert i F, D.ofDual q = Set.univ) (v : ℤ) :
    v ∈ ((common single (equals a b)).apply D).ofDual i ↔ v ∈ D.ofDual i ∧
      (univ \ insert i F).gcd a ∣ b - ∑ q ∈ F, a q * u q - a i * v := by
  rw [domain_consistency]
  constructor
  · rintro ⟨w, solution, fits, rfl⟩
    exact ⟨fits i, divisor_keeps a b separate solution fun q hq => by
      simpa [known q hq] using fits q⟩
  · rintro ⟨here, k, multiple⟩
    obtain ⟨g, bezout⟩ := gcd_eq_sum_mul (univ \ insert i F) a
    let w : Q → ℤ := fun q => if q = i then v else if q ∈ F then u q else g q * k
    have atI : w i = v := ite_eq_left rfl
    have onF {q : Q} (hq : q ∈ F) : w q = u q := by
      have other : q ≠ i := fun h => separate (h ▸ hq)
      simp [w, other, hq]
    have rest {q : Q} (hq : q ∈ univ \ insert i F) : w q = g q * k := by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hq
      simp [w, hq.1, hq.2]
    refine ⟨w, ?_, fun q => ?_, atI⟩
    · have others : ∑ q ∈ univ \ insert i F, a q * w q = (univ \ insert i F).gcd a * k := by
        rw [bezout, sum_mul]
        exact sum_congr rfl fun q hq => by rw [rest hq, mul_assoc]
      have constant : ∑ q ∈ F, a q * w q = ∑ q ∈ F, a q * u q :=
        sum_congr rfl fun q hq => by rw [onF hq]
      change ∑ q, a q * w q = b
      rw [← sum_sdiff (subset_univ (insert i F)), sum_insert separate, atI, others, constant,
        ← multiple]
      omega
    · by_cases h : q = i
      · exact h ▸ atI ▸ here
      · by_cases hF : q ∈ F
        · rw [known q hF, onF hF]
          rfl
        · rw [free q (by simp [h, hF])]
          trivial

/-! ## Examples -/

namespace Examples

/-- `2 x - 3 y ≤ 1` with `x` in `{0, 1, 5, 9}` and `y` in `{-1, 2}`. -/
theorem trim_example : trim ![2, -3] 1 (OrderDual.toDual ![{0, 1, 5, 9}, {-1, 2}]) =
    (OrderDual.toDual ![{0, 1}, {2}] : Sets (Fin 2)) := by
  have least : ∀ q : Fin 2, IsLeast (termValues ![2, -3]
      (OrderDual.toDual ![{0, 1, 5, 9}, {-1, 2}]) q) (![0, -6] q) := by
    intro q
    fin_cases q <;> simp [IsLeast, termValues]
  refine OrderDual.ofDual.injective (funext fun i => Set.ext fun v => ?_)
  rw [mem_trim_slack least]
  fin_cases i <;> simp <;> omega

/-- `x - y ≤ 0` with any `x` and `y` in `{0, 3}`: `x` has no low end, so nothing follows for `y`. -/
theorem trim_unbounded_example :
    (trim ![1, -1] 0 (OrderDual.toDual ![Set.univ, {0, 3}] : Sets (Fin 2))).ofDual 1 = {0, 3} := by
  refine trim_of_unbounded (j := 0) ?_ (by decide) fun l least => ?_
  · intro q
    fin_cases q
    · exact Set.univ_nonempty
    · exact ⟨0, .inl rfl⟩
  · obtain ⟨m, bound, -⟩ := (least_iff_of_pos _ _ (by decide)).mp least
    exact (sub_one_lt m).not_ge (bound.2 (Set.mem_univ (m - 1)))

/-- `x - y ≠ 0` with `y = 2`. -/
theorem strike_example :
    (strike ![1, -1] 0 (OrderDual.toDual ![{1, 2, 3}, {2}] : Sets (Fin 2))).ofDual 0 = {1, 3} := by
  rw [strike_last (u := ![0, 2]) (fun q other => by
    obtain rfl := Fin.eq_one_of_ne_zero q other
    rfl)]
  ext v
  simp [show univ.erase (0 : Fin 2) = {1} by decide]
  omega

/-- With a gap the ends do not see everything. In `x = y` with `x` in `{0, 2}` and `y` from `0` to
`2` they leave `y = 1`. -/
def gap : Sets (Fin 2) := OrderDual.toDual ![{0, 2}, Set.Icc 0 2]

theorem gap_not_seen : trim ![1, -1] 0 gap = gap ∧ trim (-![1, -1]) (-0) gap = gap ∧
    1 ∈ gap.ofDual 1 ∧ 1 ∉ ((common single (equals ![1, -1] 0)).apply gap).ofDual 1 := by
  refine ⟨trim_eq_self (l := ![0, -2]) ?_ ?_, trim_eq_self (l := ![-2, 0]) ?_ ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (least_iff_of_pos _ _ (by decide)).mpr ⟨0, by simp [gap, IsLeast], rfl⟩
    · exact (least_iff_of_neg _ _ (by decide)).mpr ⟨2, isGreatest_Icc (by decide), rfl⟩
  · simp only [gap, Fin.forall_fin_two]
    exact ⟨by simp, fun v h => by simpa using h.1⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (least_iff_of_neg _ _ (by decide)).mpr ⟨2, by simp [gap, IsGreatest], rfl⟩
    · exact (least_iff_of_pos _ _ (by decide)).mpr ⟨0, isLeast_Icc (by decide), rfl⟩
  · simp only [gap, Fin.forall_fin_two]
    exact ⟨by simp, fun v h => by simpa using h.2⟩
  · exact ⟨by decide, by decide⟩
  · rw [domain_consistency]
    rintro ⟨w, solution, fits, one⟩
    have total : ∑ q, ![1, -1] q * w q = 0 := solution
    have first : w 0 = 0 ∨ w 0 = 2 := fits 0
    simp [one] at total
    omega

/-- **An equation that carries gaps has to look at every value.** `x = y` with both from `0` to `2` rests. Then `1`
goes from `x`. No end has moved, and `1` has to go from `y`. So whoever asks the strongest propagator of an
equation cannot be woken by the ends alone. -/
theorem ends_not_enough : ¬ Listens (common single (equals ![1, -1] 0)).apply bothEnds := by
  intro listens
  let whole : Sets (Fin 2) := OrderDual.toDual fun _ => Set.Icc 0 2
  have quiet : (common single (equals ![1, -1] 0)).apply whole = whole := by
    refine le_antisymm (fun q v here => ?_) ((common single _).le_apply _)
    exact (domain_consistency (equals ![1, -1] 0) whole q v).mpr
      ⟨fun _ => v, by simp [sumIn], fun _ => here, rfl⟩
  have fewer : whole ≤ gap := Fin.forall_fin_two.mpr ⟨by
    rintro v (rfl | rfl)
    exacts [⟨le_rfl, by decide⟩, ⟨by decide, le_rfl⟩], subset_rfl⟩
  have same : bothEnds whole = bothEnds gap := by
    refine funext (Fin.forall_fin_two.mpr ⟨Prod.ext ?_ ?_, rfl⟩)
    · exact (isLeast_Icc (by decide)).lowerBounds_eq.trans
        (show IsLeast {(0 : ℤ), 2} 0 by simp [IsLeast]).lowerBounds_eq.symm
    · exact (isGreatest_Icc (by decide)).upperBounds_eq.trans
        (show IsGreatest {(0 : ℤ), 2} 2 by simp [IsGreatest]).upperBounds_eq.symm
  refine gap_not_seen.2.2.2 ?_
  rw [listens fewer same quiet]
  exact gap_not_seen.2.2.1

/-- **The strongest propagator of an equation decides subset sum.** With `0` and `1` for every unknown it finds a
contradiction exactly if no part of the coefficients adds up to `b`. So in general one has to do with
less, and by `answers` that is right. -/
theorem strongest_decides_subset_sum {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] (a : Q → ℤ)
    (b : ℤ) : (common single (equals a b)).apply (OrderDual.toDual fun _ => {0, 1}) = ⊤ ↔
      ¬ ∃ s : Finset Q, ∑ q ∈ s, a q = b := by
  constructor
  · rintro all ⟨s, total⟩
    let w : Q → ℤ := fun q => if q ∈ s then 1 else 0
    have solution : w ∈ equals a b := by
      change ∑ q, a q * w q = b
      simpa [w] using total
    have possible : w ∈ Open single (OrderDual.toDual fun _ : Q => ({0, 1} : Set ℤ)) :=
      mem_open.mpr fun q => by by_cases h : q ∈ s <;> simp [w, h]
    have stays := common_keeps single (equals a b) _ ⟨possible, solution⟩
    rw [all] at stays
    exact Set.notMem_empty _ (mem_open.mp stays (Classical.arbitrary Q))
  · refine fun none => common_eq_top single (Set.eq_empty_of_forall_notMem fun w h => none ?_)
    refine ⟨univ.filter fun q => w q = 1, ?_⟩
    rw [← show ∑ q, a q * w q = b from h.2, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases one : w q = 1
    · rw [ite_eq_left one, one, mul_one]
    · have zero : w q = 0 := (show w q = 0 ∨ w q = 1 from mem_open.mp h.1 q).resolve_right one
      rw [ite_eq_right one, zero, mul_zero]

/-- With another coefficient they do not either. In `2 x = y` with `x` from `0` to `1` and `y` from
`0` to `2` they leave `y = 1`. -/
def doubled : Sets (Fin 2) := OrderDual.toDual ![Set.Icc 0 1, Set.Icc 0 2]

theorem coefficient_not_seen : trim ![2, -1] 0 doubled = doubled ∧
    trim (-![2, -1]) (-0) doubled = doubled ∧
    1 ∈ doubled.ofDual 1 ∧ 1 ∉ ((common single (equals ![2, -1] 0)).apply doubled).ofDual 1 := by
  refine ⟨trim_eq_self (l := ![0, -2]) ?_ ?_, trim_eq_self (l := ![-2, 0]) ?_ ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (least_iff_of_pos _ _ (by decide)).mpr ⟨0, isLeast_Icc (by decide), rfl⟩
    · exact (least_iff_of_neg _ _ (by decide)).mpr ⟨2, isGreatest_Icc (by decide), rfl⟩
  · simp [doubled, Fin.forall_fin_two]
    omega
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (least_iff_of_neg _ _ (by decide)).mpr ⟨1, isGreatest_Icc (by decide), rfl⟩
    · exact (least_iff_of_pos _ _ (by decide)).mpr ⟨0, isLeast_Icc (by decide), rfl⟩
  · simp only [doubled, Fin.forall_fin_two]
    exact ⟨fun v h => by simpa using h.1, fun v h => by simpa using h.2⟩
  · exact ⟨by decide, by decide⟩
  · rw [domain_consistency]
    rintro ⟨w, solution, -, one⟩
    have total : ∑ q, ![2, -1] q * w q = 0 := solution
    simp [one] at total
    omega

/-- `x - y = 1` with `x` from `0` to `5` and `y` from `2` to `9`: one pass leaves `3` to `5` and `2` to `4`. -/
theorem one_pass_example :
    trim (-![1, -1]) (-1) (trim ![1, -1] 1 (OrderDual.toDual ![Set.Icc 0 5, Set.Icc 2 9])) =
      (OrderDual.toDual ![Set.Icc 3 5, Set.Icc 2 4] : Sets (Fin 2)) := by
  have intervals : ∀ q : Fin 2, ((OrderDual.toDual ![Set.Icc 0 5, Set.Icc 2 9] :
      Sets (Fin 2)).ofDual q).OrdConnected :=
    Fin.forall_fin_two.mpr ⟨Set.ordConnected_Icc, Set.ordConnected_Icc⟩
  rw [one_pass 1 (fun _ q _ => by fin_cases q <;> simp) fun _ q _ => intervals q]
  refine OrderDual.ofDual.injective (funext fun i => Set.ext fun v => ?_)
  fin_cases i
  · refine (equals_pair _ _ (i := 0) (j := 1) (u := 0) (by decide) (fun q first second => ?_) v).trans ?_
    · exact absurd (Fin.eq_one_of_ne_zero q first) second
    · simp only [show (univ.erase (0 : Fin 2)).erase 1 = ∅ by decide]
      exact ⟨fun ⟨here, y, hy, eq⟩ => by simp at here hy eq ⊢; omega,
        fun here => by simp at here ⊢; exact ⟨by omega, v - 1, by omega, by omega⟩⟩
  · refine (equals_pair _ _ (i := 1) (j := 0) (u := 0) (by decide) (fun q first second => ?_) v).trans ?_
    · exact absurd (Fin.eq_one_of_ne_zero q second) first
    · simp only [show (univ.erase (1 : Fin 2)).erase 0 = ∅ by decide]
      exact ⟨fun ⟨here, y, hy, eq⟩ => by simp at here hy eq ⊢; omega,
        fun here => by simp at here ⊢; exact ⟨by omega, v + 1, by omega, by omega⟩⟩

/-- `x + 2 y = 9` with `x` in `{1, 4, 5}` and `y` in `{1, 2, 7}`: only `5` and `2` are left. The ends would
leave `4` and `1` as well. -/
theorem pair_example (v : ℤ) :
    (v ∈ ((common single (equals ![1, 2] 9)).apply
        (OrderDual.toDual ![{1, 4, 5}, {1, 2, 7}])).ofDual 0 ↔ v = 5) ∧
      (v ∈ ((common single (equals ![1, 2] 9)).apply
        (OrderDual.toDual ![{1, 4, 5}, {1, 2, 7}])).ofDual 1 ↔ v = 2) := by
  constructor
  · refine (equals_pair _ _ (i := 0) (j := 1) (u := 0) (by decide) (fun q first second => ?_) v).trans ?_
    · exact absurd (Fin.eq_one_of_ne_zero q first) second
    · simp only [show (univ.erase (0 : Fin 2)).erase 1 = ∅ by decide]
      exact ⟨fun ⟨here, y, hy, eq⟩ => by simp at here hy eq ⊢; omega, by rintro rfl; simp⟩
  · refine (equals_pair _ _ (i := 1) (j := 0) (u := 0) (by decide) (fun q first second => ?_) v).trans ?_
    · exact absurd (Fin.eq_one_of_ne_zero q second) first
    · simp only [show (univ.erase (1 : Fin 2)).erase 0 = ∅ by decide]
      exact ⟨fun ⟨here, y, hy, eq⟩ => by simp at here hy eq ⊢; omega, by rintro rfl; simp⟩

/-- `x + y ≤ 9` with `x` from `0` to `4` and `y` from `1` to `5` holds in every open world and can leave. With `y`
up to `6` it cannot. -/
theorem leaves_example :
    Open single (OrderDual.toDual ![Set.Icc 0 4, Set.Icc 1 5]) ⊆ atMost ![1, 1] 9 ∧
      ¬ Open single (OrderDual.toDual ![Set.Icc 0 4, Set.Icc 1 6]) ⊆ atMost ![1, 1] 9 := by
  constructor
  · intro w possible
    have first := (mem_open.mp possible 0).2
    have second := (mem_open.mp possible 1).2
    change w 0 ≤ 4 at first
    change w 1 ≤ 5 at second
    simp only [sumIn, Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_Iic]
    simp
    omega
  · intro all
    have := all (show ![4, 6] ∈ _ from mem_open.mpr (Fin.forall_fin_two.mpr
      ⟨⟨by decide, le_rfl⟩, ⟨by decide, le_rfl⟩⟩))
    simp [sumIn] at this

/-- One unknown with any coefficient and any set: `2 x = 6` with `x` in `{1, 3, 8}` needs one pass. -/
theorem one_unknown :
    trim (-![2]) (-6) (trim ![2] 6 (OrderDual.toDual ![{1, 3, 8}] : Sets (Fin 1))) =
      (common single (equals ![2] 6)).apply (OrderDual.toDual ![{1, 3, 8}]) :=
  one_pass 6 (fun i q other => absurd (Subsingleton.elim q i) other)
    fun i q other => absurd (Subsingleton.elim q i) other

/-- In `2 x + 4 y + z = 7` the number `z` is odd. -/
theorem divisor_example {w : Fin 3 → ℤ} (solution : w ∈ equals ![2, 4, 1] 7) : 2 ∣ 7 - w 2 := by
  have divides :=
    divisor_keeps ![2, 4, 1] 7 (i := 2) (F := ∅) (by decide) (u := 0) solution (by simp)
  have two : (univ \ insert (2 : Fin 3) ∅).gcd ![(2 : ℤ), 4, 1] = 2 := by decide
  rw [two] at divides
  simpa using divides

/-- A disequation has to be freed of unknowns with coefficient `0`. In `0 x + 0 y + z ≠ 1` the
first two seem to be open, and nobody sees that `z = 1` is wrong. -/
theorem zero_hides : let D : Sets (Fin 3) := OrderDual.toDual ![{0, 1}, {0, 1}, {1}]
    strike ![0, 0, 1] 1 D = D ∧ Open single D ∩ differs ![0, 0, 1] 1 = ∅ := by
  intro D
  constructor
  · refine strike_two_open (i := 0) (j := 1) ?_ (by decide) ?_ ?_
    · intro q
      fin_cases q
      · exact ⟨0, .inl rfl⟩
      · exact ⟨0, .inl rfl⟩
      · exact ⟨1, rfl⟩
    · exact ⟨0, .inl rfl, 1, .inr rfl, by decide⟩
    · exact ⟨0, .inl rfl, 1, .inr rfl, by decide⟩
  · refine Set.eq_empty_of_forall_notMem fun w ⟨possible, different⟩ => different ?_
    have last : w 2 = 1 := mem_open.mp possible 2
    simp [Fin.sum_univ_three, last]

end Examples

end Mettapedia.Machines.ConstraintPropagation.LinearSums
