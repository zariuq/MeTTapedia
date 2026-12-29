module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Sort

/-!
# The multiset lexicographic delta law

A finite multiset over a linear order is represented canonically by its ascending sorted list
`toSortedList s := s.sort (· ≤ ·)`, ordered by strict lexicographic order `LexLt := List.Lex (· < ·)`.

## Main results

* **Minimum-difference characterization** (`lexLt_iff_of_min_diff_gt`, `lexLt_iff_of_min_diff_lt`,
  `lexLt_iff_exists_min_diff`): if two multisets agree in multiplicity below `x` and `s₁` has
  strictly more copies of `x` than `s₂`, then `toSortedList s₁ < toSortedList s₂` holds if and only
  if `s₂` contains some element strictly greater than `x`. Symmetrically, if `s₁` has strictly
  fewer copies of `x`, then `toSortedList s₁ < toSortedList s₂` holds if and only if every element
  of `s₁` is at most `x`.
* **Existence and uniqueness** (`exists_min_diff`, `existsUnique_min_diff`): distinct multisets
  have a unique minimum element at which their multiplicities differ.
* **Delta-step localization** (`step_count_lt_iff`, `diff_mem_delta`, `exists_gt_step_iff`,
  `delta_lexLt_iff`): for two candidate rewrite steps `S₁ = S - T₁ + M₁` and `S₂ = S - T₂ + M₂`
  with `T₁ ≤ S` and `T₂ ≤ S`, every differing element lies in `T₁ + M₁ + T₂ + M₂`, both the
  minimum differing element and the sign of the multiplicity difference depend only on
  `T₁, M₁, T₂, M₂`, and the lexicographic comparison reduces to a single upper-tail test on
  `M₂` and `S - T₂` (or `M₁` and `S - T₁`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta

section Core

variable {α : Type*} [LinearOrder α]

/-- Canonical ascending sorted list representation of a finite multiset. -/
def toSortedList (s : Multiset α) : List α :=
  s.sort (· ≤ ·)

/-- Strict lexicographic order on lists over a linear order: `[] < a :: l`, `a < b → a :: l₁ < b :: l₂`,
and `l₁ < l₂ → a :: l₁ < a :: l₂`. -/
abbrev LexLt (l₁ l₂ : List α) : Prop :=
  List.Lex (· < ·) l₁ l₂

theorem pairwise_toSortedList (s : Multiset α) : (toSortedList s).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort s (· ≤ ·)

@[simp]
theorem coe_toSortedList (s : Multiset α) : (toSortedList s : Multiset α) = s :=
  Multiset.sort_eq s (· ≤ ·)

@[simp]
theorem mem_toSortedList {s : Multiset α} {a : α} : a ∈ toSortedList s ↔ a ∈ s :=
  Multiset.mem_sort (· ≤ ·)

@[simp]
theorem count_toSortedList (s : Multiset α) (a : α) : (toSortedList s).count a = s.count a := by
  rw [← Multiset.coe_count, coe_toSortedList]

theorem toSortedList_injective : Function.Injective (toSortedList (α := α)) := by
  intro s₁ s₂ h
  rw [← coe_toSortedList s₁, ← coe_toSortedList s₂, h]

theorem toSortedList_eq_iff {s₁ s₂ : Multiset α} :
    toSortedList s₁ = toSortedList s₂ ↔ s₁ = s₂ :=
  toSortedList_injective.eq_iff

theorem toSortedList_coe_of_pairwise {l : List α} (hl : l.Pairwise (· ≤ ·)) :
    toSortedList (l : Multiset α) = l :=
  (Multiset.coe_eq_coe.mp (coe_toSortedList (l : Multiset α))).eq_of_pairwise' (r := (· ≤ ·))
    (pairwise_toSortedList _) hl

theorem toSortedList_eq_of_coe {s : Multiset α} {l : List α}
    (hs : s = (l : Multiset α)) (hl : l.Pairwise (· ≤ ·)) :
    toSortedList s = l := by
  rw [hs]
  exact toSortedList_coe_of_pairwise hl

theorem lexLt_irrefl (l : List α) : ¬ LexLt l l :=
  fun h => _root_.asymm h h

theorem lexLt_asymm {l₁ l₂ : List α} (h : LexLt l₁ l₂) : ¬ LexLt l₂ l₁ :=
  fun h' => _root_.asymm h h'

theorem lexLt_iff_not_lexLt_of_ne {l₁ l₂ : List α} (hne : l₁ ≠ l₂) :
    LexLt l₁ l₂ ↔ ¬ LexLt l₂ l₁ := by
  constructor
  · exact lexLt_asymm
  · intro hnot
    by_contra h12
    exact hne (Std.Trichotomous.trichotomous l₁ l₂ h12 hnot)

/-- Structural minimum-difference law on arbitrary ascending sorted lists. -/
theorem lexLt_iff_of_sorted_min_diff_gt
    {l₁ l₂ : List α} (hl₁ : l₁.Pairwise (· ≤ ·)) (hl₂ : l₂.Pairwise (· ≤ ·))
    {x : α} (hmin : ∀ z < x, l₁.count z = l₂.count z) (hgt : l₂.count x < l₁.count x) :
    LexLt l₁ l₂ ↔ ∃ y ∈ l₂, x < y := by
  induction l₁ generalizing l₂ with
  | nil =>
    simp at hgt
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; cases h
    | cons b t₂ =>
      obtain ⟨ha, ht₁⟩ := List.pairwise_cons.mp hl₁
      obtain ⟨hb, ht₂⟩ := List.pairwise_cons.mp hl₂
      have hx_mem : x ∈ a :: t₁ := List.count_pos_iff.mp (Nat.zero_lt_of_lt hgt)
      have ha_le_x : a ≤ x := by
        rcases List.mem_cons.mp hx_mem with rfl | hxt₁
        · exact le_rfl
        · exact ha x hxt₁
      rcases lt_or_eq_of_le ha_le_x with hax | hax
      · have ha_mem_l₂ : a ∈ b :: t₂ := by
          apply List.count_pos_iff.mp
          rw [← hmin a hax]
          exact List.count_pos_iff.mpr List.mem_cons_self
        have hb_le_a : b ≤ a := by
          rcases List.mem_cons.mp ha_mem_l₂ with h | h
          · exact le_of_eq h.symm
          · exact hb a h
        have hbx : b < x := lt_of_le_of_lt hb_le_a hax
        have hb_mem_l₁ : b ∈ a :: t₁ := by
          apply List.count_pos_iff.mp
          rw [hmin b hbx]
          exact List.count_pos_iff.mpr List.mem_cons_self
        have ha_le_b : a ≤ b := by
          rcases List.mem_cons.mp hb_mem_l₁ with h | h
          · exact le_of_eq h.symm
          · exact ha b h
        have hab : a = b := le_antisymm ha_le_b hb_le_a
        subst hab
        have hmin' : ∀ z < x, t₁.count z = t₂.count z := by
          intro z hz
          have hz_eq := hmin z hz
          simp only [List.count_cons] at hz_eq
          omega
        have hgt' : t₂.count x < t₁.count x := by
          have hx_lt := hgt
          simp only [List.count_cons] at hx_lt
          omega
        rw [LexLt, List.lex_cons_iff, ← LexLt, ih ht₁ ht₂ hmin' hgt']
        constructor
        · rintro ⟨y, hy, hxy⟩
          exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩
        · rintro ⟨y, hy, hxy⟩
          rcases List.mem_cons.mp hy with rfl | hyt₂
          · exact absurd (lt_trans hxy hax) (lt_irrefl x)
          · exact ⟨y, hyt₂, hxy⟩
      · subst a
        rcases lt_trichotomy b x with hbx | hbx_eq | hxb
        · exfalso
          have hb_mem_l₁ : b ∈ x :: t₁ := by
            apply List.count_pos_iff.mp
            rw [hmin b hbx]
            exact List.count_pos_iff.mpr List.mem_cons_self
          have hx_le_b : x ≤ b := by
            rcases List.mem_cons.mp hb_mem_l₁ with h | h
            · exact le_of_eq h.symm
            · exact ha b h
          exact not_lt_of_ge hx_le_b hbx
        · subst b
          have hmin' : ∀ z < x, t₁.count z = t₂.count z := by
            intro z hz
            have hz_eq := hmin z hz
            simp only [List.count_cons] at hz_eq
            omega
          have hgt' : t₂.count x < t₁.count x := by
            have hx_lt := hgt
            simp only [List.count_cons] at hx_lt
            omega
          rw [LexLt, List.lex_cons_iff, ← LexLt, ih ht₁ ht₂ hmin' hgt']
          constructor
          · rintro ⟨y, hy, hxy⟩
            exact ⟨y, List.mem_cons_of_mem x hy, hxy⟩
          · rintro ⟨y, hy, hxy⟩
            rcases List.mem_cons.mp hy with rfl | hyt₂
            · exact absurd hxy (lt_irrefl _)
            · exact ⟨y, hyt₂, hxy⟩
        · constructor
          · intro _
            exact ⟨b, List.mem_cons_self, hxb⟩
          · intro _
            exact List.Lex.rel hxb

/-- Core multiset lexicographic comparison when `s₁` has strictly more copies of the minimum
differing element `x`: `toSortedList s₁ < toSortedList s₂` iff `s₂` has an element strictly greater
than `x`. -/
theorem lexLt_iff_of_min_diff_gt {s₁ s₂ : Multiset α} {x : α}
    (hmin : ∀ z < x, s₁.count z = s₂.count z) (hgt : s₂.count x < s₁.count x) :
    LexLt (toSortedList s₁) (toSortedList s₂) ↔ ∃ y ∈ s₂, x < y := by
  have hmin' : ∀ z < x, (toSortedList s₁).count z = (toSortedList s₂).count z := by
    intro z hz
    rw [count_toSortedList, count_toSortedList]
    exact hmin z hz
  have hgt' : (toSortedList s₂).count x < (toSortedList s₁).count x := by
    rw [count_toSortedList, count_toSortedList]
    exact hgt
  rw [lexLt_iff_of_sorted_min_diff_gt (pairwise_toSortedList s₁) (pairwise_toSortedList s₂) hmin' hgt']
  simp only [mem_toSortedList]

/-- Symmetric multiset lexicographic comparison when `s₁` has strictly fewer copies of the minimum
differing element `x`: `toSortedList s₁ < toSortedList s₂` iff every element of `s₁` is at most
`x`. -/
theorem lexLt_iff_of_min_diff_lt {s₁ s₂ : Multiset α} {x : α}
    (hmin : ∀ z < x, s₁.count z = s₂.count z) (hlt : s₁.count x < s₂.count x) :
    LexLt (toSortedList s₁) (toSortedList s₂) ↔ ∀ y ∈ s₁, y ≤ x := by
  have hne : toSortedList s₁ ≠ toSortedList s₂ := by
    intro heq
    have hs : s₁ = s₂ := toSortedList_injective heq
    rw [hs] at hlt
    exact lt_irrefl _ hlt
  rw [lexLt_iff_not_lexLt_of_ne hne,
    lexLt_iff_of_min_diff_gt (fun z hz => (hmin z hz).symm) hlt]
  constructor
  · intro hnot y hy
    exact le_of_not_gt fun hxy => hnot ⟨y, hy, hxy⟩
  · rintro hall ⟨y, hy, hxy⟩
    exact not_lt_of_ge (hall y hy) hxy

/-- Uniqueness of the minimum element at which two multisets differ in multiplicity. -/
theorem min_diff_unique {s₁ s₂ : Multiset α} {x₁ x₂ : α}
    (hmin₁ : ∀ z < x₁, s₁.count z = s₂.count z) (hne₁ : s₁.count x₁ ≠ s₂.count x₁)
    (hmin₂ : ∀ z < x₂, s₁.count z = s₂.count z) (hne₂ : s₁.count x₂ ≠ s₂.count x₂) :
    x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · exact absurd (hmin₂ x₁ hlt) hne₁
  · exact heq
  · exact absurd (hmin₁ x₂ hgt) hne₂

/-- Any two distinct finite multisets have a minimum element at which their multiplicities differ. -/
theorem exists_min_diff {s₁ s₂ : Multiset α} (hne : s₁ ≠ s₂) :
    ∃ x, (∀ z < x, s₁.count z = s₂.count z) ∧ s₁.count x ≠ s₂.count x := by
  let D : Finset α := (s₁ + s₂).toFinset.filter (fun z => s₁.count z ≠ s₂.count z)
  have hmem_D : ∀ z, z ∈ D ↔ s₁.count z ≠ s₂.count z := by
    intro z
    simp only [D, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add]
    constructor
    · exact fun h => h.2
    · intro hne_z
      refine ⟨?_, hne_z⟩
      by_contra hnot
      have h1 : s₁.count z = 0 := Multiset.count_eq_zero_of_notMem fun h => hnot (Or.inl h)
      have h2 : s₂.count z = 0 := Multiset.count_eq_zero_of_notMem fun h => hnot (Or.inr h)
      exact hne_z (h1.trans h2.symm)
  have hD : D.Nonempty := by
    by_contra hempty
    apply hne
    refine Multiset.ext.mpr fun z => ?_
    by_contra hne_z
    exact hempty ⟨z, (hmem_D z).mpr hne_z⟩
  refine ⟨D.min' hD, ?_, (hmem_D _).mp (Finset.min'_mem D hD)⟩
  intro z hz
  by_contra hne_z
  exact not_le_of_gt hz (Finset.min'_le D z ((hmem_D z).mpr hne_z))

/-- Existence and uniqueness of the minimum element where two distinct multisets differ. -/
theorem existsUnique_min_diff {s₁ s₂ : Multiset α} (hne : s₁ ≠ s₂) :
    ∃! x, (∀ z < x, s₁.count z = s₂.count z) ∧ s₁.count x ≠ s₂.count x := by
  obtain ⟨x, hmin, hne_x⟩ := exists_min_diff hne
  exact ⟨x, ⟨hmin, hne_x⟩, fun y ⟨hmin_y, hne_y⟩ => min_diff_unique hmin_y hne_y hmin hne_x⟩

/-- Complete biconditional characterization of `LexLt (toSortedList s₁) (toSortedList s₂)` via the
minimum differing element. -/
theorem lexLt_iff_exists_min_diff (s₁ s₂ : Multiset α) :
    LexLt (toSortedList s₁) (toSortedList s₂) ↔
      ∃ x, (∀ z < x, s₁.count z = s₂.count z) ∧
        ((s₂.count x < s₁.count x ∧ ∃ y ∈ s₂, x < y) ∨
         (s₁.count x < s₂.count x ∧ ∀ y ∈ s₁, y ≤ x)) := by
  constructor
  · intro hlt
    have hne : s₁ ≠ s₂ := by
      intro heq
      subst heq
      exact lexLt_irrefl _ hlt
    obtain ⟨x, hmin, hne_x⟩ := exists_min_diff hne
    refine ⟨x, hmin, ?_⟩
    rcases lt_or_gt_of_ne hne_x with h12 | h21
    · exact Or.inr ⟨h12, (lexLt_iff_of_min_diff_lt hmin h12).mp hlt⟩
    · exact Or.inl ⟨h21, (lexLt_iff_of_min_diff_gt hmin h21).mp hlt⟩
  · rintro ⟨x, hmin, ⟨h21, hex⟩ | ⟨h12, hall⟩⟩
    · exact (lexLt_iff_of_min_diff_gt hmin h21).mpr hex
    · exact (lexLt_iff_of_min_diff_lt hmin h12).mpr hall

end Core

section Delta

variable {α : Type*} [LinearOrder α]

/-- Exact multiplicity formula for a multiset rewrite step `S - T + M`. -/
theorem count_step (S T M : Multiset α) (x : α) :
    (S - T + M).count x = S.count x - T.count x + M.count x := by
  rw [Multiset.count_add, Multiset.count_sub]

/-- Base-independent multiplicity comparison for two enabled candidate steps on a shared base `S`. -/
theorem step_count_lt_iff {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) (x : α) :
    (S - T₁ + M₁).count x < (S - T₂ + M₂).count x ↔
      M₁.count x + T₂.count x < M₂.count x + T₁.count x := by
  have h1 : T₁.count x ≤ S.count x := Multiset.le_iff_count.mp hT₁ x
  have h2 : T₂.count x ≤ S.count x := Multiset.le_iff_count.mp hT₂ x
  rw [count_step, count_step]
  omega

/-- Base-independent multiplicity equality for two enabled candidate steps on a shared base `S`. -/
theorem step_count_eq_iff {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) (x : α) :
    (S - T₁ + M₁).count x = (S - T₂ + M₂).count x ↔
      M₁.count x + T₂.count x = M₂.count x + T₁.count x := by
  have h1 : T₁.count x ≤ S.count x := Multiset.le_iff_count.mp hT₁ x
  have h2 : T₂.count x ≤ S.count x := Multiset.le_iff_count.mp hT₂ x
  rw [count_step, count_step]
  omega

/-- Base-independent multiplicity inequality for two enabled candidate steps on a shared base `S`. -/
theorem step_count_ne_iff {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) (x : α) :
    (S - T₁ + M₁).count x ≠ (S - T₂ + M₂).count x ↔
      M₁.count x + T₂.count x ≠ M₂.count x + T₁.count x :=
  not_congr (step_count_eq_iff hT₁ hT₂ x)

/-- Base-independent equality criterion for two enabled candidate steps on a shared base `S`. -/
theorem step_eq_iff {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) :
    S - T₁ + M₁ = S - T₂ + M₂ ↔ M₁ + T₂ = M₂ + T₁ := by
  rw [Multiset.ext, Multiset.ext]
  refine forall_congr' fun x => ?_
  rw [step_count_eq_iff hT₁ hT₂ x, Multiset.count_add, Multiset.count_add]

/-- Locality: any element where `S - T₁ + M₁` and `S - T₂ + M₂` differ in multiplicity must occur
in the combined delta footprint `T₁ + M₁ + T₂ + M₂`. -/
theorem diff_mem_delta {S T₁ M₁ T₂ M₂ : Multiset α} {x : α}
    (hne : (S - T₁ + M₁).count x ≠ (S - T₂ + M₂).count x) :
    x ∈ T₁ + M₁ + T₂ + M₂ := by
  by_contra hnot
  simp only [Multiset.mem_add, not_or] at hnot
  rcases hnot with ⟨⟨⟨hT₁, hM₁⟩, hT₂⟩, hM₂⟩
  apply hne
  rw [count_step, count_step,
    Multiset.count_eq_zero_of_notMem hT₁, Multiset.count_eq_zero_of_notMem hM₁,
    Multiset.count_eq_zero_of_notMem hT₂, Multiset.count_eq_zero_of_notMem hM₂]

/-- Any element where the delta balance `M₁ + T₂` vs `M₂ + T₁` differs belongs to the combined
delta footprint `T₁ + M₁ + T₂ + M₂`. -/
theorem delta_count_ne_mem {T₁ M₁ T₂ M₂ : Multiset α} {x : α}
    (hne : M₁.count x + T₂.count x ≠ M₂.count x + T₁.count x) :
    x ∈ T₁ + M₁ + T₂ + M₂ := by
  by_contra hnot
  simp only [Multiset.mem_add, not_or] at hnot
  rcases hnot with ⟨⟨⟨hT₁, hM₁⟩, hT₂⟩, hM₂⟩
  apply hne
  rw [Multiset.count_eq_zero_of_notMem hT₁, Multiset.count_eq_zero_of_notMem hM₁,
    Multiset.count_eq_zero_of_notMem hT₂, Multiset.count_eq_zero_of_notMem hM₂]

/-- Checking delta agreement below `x` only needs to inspect elements of `T₁ + M₁ + T₂ + M₂`. -/
theorem forall_lt_delta_iff {T₁ M₁ T₂ M₂ : Multiset α} {x : α} :
    (∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z) ↔
      ∀ z ∈ T₁ + M₁ + T₂ + M₂, z < x → M₁.count z + T₂.count z = M₂.count z + T₁.count z := by
  constructor
  · intro hall z _ hz
    exact hall z hz
  · intro hmem z hz
    by_contra hne
    exact hne (hmem z (delta_count_ne_mem hne) hz)

/-- Distinct enabled candidate steps have a minimum differing element inside `T₁ + M₁ + T₂ + M₂`,
characterized purely by the deltas `T₁, M₁, T₂, M₂`. -/
theorem exists_min_diff_delta {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) (hne : S - T₁ + M₁ ≠ S - T₂ + M₂) :
    ∃ x ∈ T₁ + M₁ + T₂ + M₂,
      (∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z) ∧
      M₁.count x + T₂.count x ≠ M₂.count x + T₁.count x := by
  obtain ⟨x, hmin, hne_x⟩ := exists_min_diff hne
  refine ⟨x, diff_mem_delta hne_x, ?_, (step_count_ne_iff hT₁ hT₂ x).mp hne_x⟩
  intro z hz
  exact (step_count_eq_iff hT₁ hT₂ z).mp (hmin z hz)

/-- Exact upper-witness decomposition for a step `S - T + M`. -/
theorem exists_gt_step_iff (S T M : Multiset α) (x : α) :
    (∃ y ∈ S - T + M, x < y) ↔ (∃ y ∈ M, x < y) ∨ (∃ y ∈ S - T, x < y) := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases Multiset.mem_add.mp hy with hST | hM
    · exact Or.inr ⟨y, hST, hxy⟩
    · exact Or.inl ⟨y, hM, hxy⟩
  · rintro (⟨y, hM, hxy⟩ | ⟨y, hST, hxy⟩)
    · exact ⟨y, Multiset.mem_add.mpr (Or.inr hM), hxy⟩
    · exact ⟨y, Multiset.mem_add.mpr (Or.inl hST), hxy⟩

/-- Dual upper-bound decomposition for a step `S - T + M`. -/
theorem forall_le_step_iff (S T M : Multiset α) (x : α) :
    (∀ y ∈ S - T + M, y ≤ x) ↔ (∀ y ∈ M, y ≤ x) ∧ (∀ y ∈ S - T, y ≤ x) := by
  constructor
  · intro hall
    exact ⟨fun y hM => hall y (Multiset.mem_add.mpr (Or.inr hM)),
      fun y hST => hall y (Multiset.mem_add.mpr (Or.inl hST))⟩
  · rintro ⟨hM, hST⟩ y hy
    rcases Multiset.mem_add.mp hy with h | h
    · exact hST y h
    · exact hM y h

/-- Residual upper-witness characterization for `S - T` without materializing the subtraction. -/
theorem exists_gt_sub_iff (S T : Multiset α) (x : α) :
    (∃ y ∈ S - T, x < y) ↔ ∃ y ∈ S, x < y ∧ T.count y < S.count y := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hlt : T.count y < S.count y := Multiset.mem_sub.mp hy
    have hyS : y ∈ S := Multiset.count_pos.mp (Nat.zero_lt_of_lt hlt)
    exact ⟨y, hyS, hxy, hlt⟩
  · rintro ⟨y, _, hxy, hlt⟩
    exact ⟨y, Multiset.mem_sub.mpr hlt, hxy⟩

/-- Residual upper-bound characterization for `S - T` without materializing the subtraction. -/
theorem forall_le_sub_iff (S T : Multiset α) (x : α) :
    (∀ y ∈ S - T, y ≤ x) ↔ ∀ y ∈ S, x < y → S.count y ≤ T.count y := by
  constructor
  · intro hall y _ hxy
    by_contra hnot
    have hlt : T.count y < S.count y := Nat.lt_of_not_ge hnot
    exact not_lt_of_ge (hall y (Multiset.mem_sub.mpr hlt)) hxy
  · intro hall y hy
    have hlt : T.count y < S.count y := Multiset.mem_sub.mp hy
    have hyS : y ∈ S := Multiset.count_pos.mp (Nat.zero_lt_of_lt hlt)
    exact le_of_not_gt fun hxy => not_le_of_gt hlt (hall y hyS hxy)

/-- Pointwise delta comparison when `S - T₁ + M₁` has strictly more copies of the minimum
differing element `x` (equivalently `M₂.count x + T₁.count x < M₁.count x + T₂.count x`). -/
theorem delta_lexLt_iff_of_min_diff_gt {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) {x : α}
    (hmin : ∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z)
    (hgt : M₂.count x + T₁.count x < M₁.count x + T₂.count x) :
    LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) ↔
      (∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S - T₂, x < y) := by
  have hmin' : ∀ z < x, (S - T₁ + M₁).count z = (S - T₂ + M₂).count z :=
    fun z hz => (step_count_eq_iff hT₁ hT₂ z).mpr (hmin z hz)
  have hgt' : (S - T₂ + M₂).count x < (S - T₁ + M₁).count x :=
    (step_count_lt_iff hT₂ hT₁ x).mpr hgt
  rw [lexLt_iff_of_min_diff_gt hmin' hgt', exists_gt_step_iff]

/-- Pointwise delta comparison when `S - T₁ + M₁` has strictly fewer copies of the minimum
differing element `x` (equivalently `M₁.count x + T₂.count x < M₂.count x + T₁.count x`). -/
theorem delta_lexLt_iff_of_min_diff_lt {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) {x : α}
    (hmin : ∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z)
    (hlt : M₁.count x + T₂.count x < M₂.count x + T₁.count x) :
    LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) ↔
      (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S - T₁, y ≤ x) := by
  have hmin' : ∀ z < x, (S - T₁ + M₁).count z = (S - T₂ + M₂).count z :=
    fun z hz => (step_count_eq_iff hT₁ hT₂ z).mpr (hmin z hz)
  have hlt' : (S - T₁ + M₁).count x < (S - T₂ + M₂).count x :=
    (step_count_lt_iff hT₁ hT₂ x).mpr hlt
  rw [lexLt_iff_of_min_diff_lt hmin' hlt', forall_le_step_iff]

/-- Full delta comparison theorem: deciding `LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂))`
requires only finding the minimum differing element `x ∈ T₁ + M₁ + T₂ + M₂` from `(T₁, M₁, T₂, M₂)`
and checking the upper tail `> x` in `M₂` and `S - T₂` (or `M₁` and `S - T₁`). -/
theorem delta_lexLt_iff {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) :
    LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) ↔
      ∃ x ∈ T₁ + M₁ + T₂ + M₂,
        (∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z) ∧
        ((M₂.count x + T₁.count x < M₁.count x + T₂.count x ∧
            ((∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S - T₂, x < y))) ∨
         (M₁.count x + T₂.count x < M₂.count x + T₁.count x ∧
            (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S - T₁, y ≤ x))) := by
  constructor
  · intro hlt
    have hne : S - T₁ + M₁ ≠ S - T₂ + M₂ := by
      intro heq
      rw [heq] at hlt
      exact lexLt_irrefl _ hlt
    obtain ⟨x, hx_mem, hmin, hne_x⟩ := exists_min_diff_delta hT₁ hT₂ hne
    refine ⟨x, hx_mem, hmin, ?_⟩
    rcases lt_or_gt_of_ne hne_x with h12 | h21
    · exact Or.inr ⟨h12, (delta_lexLt_iff_of_min_diff_lt hT₁ hT₂ hmin h12).mp hlt⟩
    · exact Or.inl ⟨h21, (delta_lexLt_iff_of_min_diff_gt hT₁ hT₂ hmin h21).mp hlt⟩
  · rintro ⟨x, _, hmin, ⟨h21, htail⟩ | ⟨h12, hbound⟩⟩
    · exact (delta_lexLt_iff_of_min_diff_gt hT₁ hT₂ hmin h21).mpr htail
    · exact (delta_lexLt_iff_of_min_diff_lt hT₁ hT₂ hmin h12).mpr hbound

end Delta

section Controls

/-- Positive control: a shorter prefix multiset `{1, 2}` precedes `{1, 2, 2}`. -/
theorem control_prefix_lt :
    LexLt (toSortedList ({1, 2} : Multiset ℕ)) (toSortedList ({1, 2, 2} : Multiset ℕ)) := by
  rw [toSortedList_eq_of_coe (l := [1, 2]) (by decide) (by decide),
    toSortedList_eq_of_coe (l := [1, 2, 2]) (by decide) (by decide)]
  decide

/-- Negative control: `{1, 2, 2}` does not precede its proper prefix `{1, 2}`. -/
theorem control_prefix_not_gt :
    ¬ LexLt (toSortedList ({1, 2, 2} : Multiset ℕ)) (toSortedList ({1, 2} : Multiset ℕ)) := by
  rw [toSortedList_eq_of_coe (l := [1, 2, 2]) (by decide) (by decide),
    toSortedList_eq_of_coe (l := [1, 2]) (by decide) (by decide)]
  decide

/-- Positive control: a larger tail element `3 > 2` causes `{1, 2, 2}` to precede `{1, 2, 3}`. -/
theorem control_tail_lt :
    LexLt (toSortedList ({1, 2, 2} : Multiset ℕ)) (toSortedList ({1, 2, 3} : Multiset ℕ)) := by
  rw [toSortedList_eq_of_coe (l := [1, 2, 2]) (by decide) (by decide),
    toSortedList_eq_of_coe (l := [1, 2, 3]) (by decide) (by decide)]
  decide

/-- Negative control: `{1, 2, 3}` does not precede `{1, 2, 2}`. -/
theorem control_tail_not_gt :
    ¬ LexLt (toSortedList ({1, 2, 3} : Multiset ℕ)) (toSortedList ({1, 2, 2} : Multiset ℕ)) := by
  rw [toSortedList_eq_of_coe (l := [1, 2, 3]) (by decide) (by decide),
    toSortedList_eq_of_coe (l := [1, 2, 2]) (by decide) (by decide)]
  decide

/-- Positive delta control on `S = {1, 5, 10}`: with `(T₁, M₁) = ({5}, {3, 3})` and
`(T₂, M₂) = ({5}, {3})`, the surviving base element `10 ∈ S - T₂` above `x* = 3` makes
`S₁ = {1, 3, 3, 10} < {1, 3, 10} = S₂`. -/
theorem control_delta_base_tail_lt :
    let S : Multiset ℕ := {1, 5, 10}
    let T₁ : Multiset ℕ := {5}
    let M₁ : Multiset ℕ := {3, 3}
    let T₂ : Multiset ℕ := {5}
    let M₂ : Multiset ℕ := {3}
    T₁ ≤ S ∧ T₂ ≤ S ∧
      LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) ∧
      ¬ LexLt (toSortedList (S - T₂ + M₂)) (toSortedList (S - T₁ + M₁)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [toSortedList_eq_of_coe (l := [1, 3, 3, 10]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 3, 10]) (by decide) (by decide)]
    decide
  · rw [toSortedList_eq_of_coe (l := [1, 3, 10]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 3, 3, 10]) (by decide) (by decide)]
    decide

/-- Separating delta control on `S = {1, 5, 10}`: keeping `(T₁, M₁) = ({5}, {3, 3})` and `M₂ = {3}`
but consuming `10` via `T₂ = {5, 10}` removes the upper tail in `S - T₂`, flipping the order to
`S₂ = {1, 3} < {1, 3, 3, 10} = S₁`. -/
theorem control_delta_tail_removed_lt :
    let S : Multiset ℕ := {1, 5, 10}
    let T₁ : Multiset ℕ := {5}
    let M₁ : Multiset ℕ := {3, 3}
    let T₂ : Multiset ℕ := {5, 10}
    let M₂ : Multiset ℕ := {3}
    T₁ ≤ S ∧ T₂ ≤ S ∧
      LexLt (toSortedList (S - T₂ + M₂)) (toSortedList (S - T₁ + M₁)) ∧
      ¬ LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [toSortedList_eq_of_coe (l := [1, 3]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 3, 3, 10]) (by decide) (by decide)]
    decide
  · rw [toSortedList_eq_of_coe (l := [1, 3, 3, 10]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 3]) (by decide) (by decide)]
    decide

/-- Equality delta control on `S = {1, 5, 10}`: distinct delta pairs `({1, 5}, {1, 2})` and
`({5}, {2})` satisfy `M₁ + T₂ = M₂ + T₁`, yielding `S₁ = S₂` and neither strict inequality. -/
theorem control_delta_eq :
    let S : Multiset ℕ := {1, 5, 10}
    let T₁ : Multiset ℕ := {1, 5}
    let M₁ : Multiset ℕ := {1, 2}
    let T₂ : Multiset ℕ := {5}
    let M₂ : Multiset ℕ := {2}
    T₁ ≤ S ∧ T₂ ≤ S ∧
      S - T₁ + M₁ = S - T₂ + M₂ ∧
      ¬ LexLt (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) ∧
      ¬ LexLt (toSortedList (S - T₂ + M₂)) (toSortedList (S - T₁ + M₁)) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [toSortedList_eq_of_coe (l := [1, 2, 10]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 2, 10]) (by decide) (by decide)]
    decide
  · rw [toSortedList_eq_of_coe (l := [1, 2, 10]) (by decide) (by decide),
      toSortedList_eq_of_coe (l := [1, 2, 10]) (by decide) (by decide)]
    decide

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta
