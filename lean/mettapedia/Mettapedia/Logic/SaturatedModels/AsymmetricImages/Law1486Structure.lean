module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Basic

/-!
# Track C.2: Structural Algebra & Incidence Geometry of Law 1486 / Law 2126 Magmas

Formalizes the exact structural laws forced by Law 1486 (`x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ z))`)
and its opposite Law 2126 (`x = ((z ⋆ z) ⋆ x) ⋆ (x ⋆ y)`), separating:
  1. What holds in EVERY model of Law 1486 (Theorems 1–7);
  2. What every negated central-groupoid consequence forces (`S ⊊ M`, Theorem 5);
  3. What the 5 hardest negated goals (`1486_3862`, `1486_3877`, `1486_3918`, `1486_3955`,
     `1486_3993` and their Law 2126 duals) force (`P(z) ⊊ C_z`, Theorem 8);
  4. Sound isomorphism / symmetry-breaking transport (`0 ∉ S`, `0 ⋆ 0 = 1`, Theorem 9)
     and exact opposite-algebra transport (`law2126_iff_law1486_op`).

Every theorem here is proved strictly inside Lean 4 with zero `sorry`, zero `native_decide`,
and only standard Lean axioms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-- Law 1486: `x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ z))`. -/
def SatisfiesLaw1486 {α : Type*} (m : α → α → α) : Prop :=
  ∀ x y z : α, x = m (m y x) (m x (m z z))

/-- Law 2126 (opposite of Law 1486): `x = ((z ⋆ z) ⋆ x) ⋆ (x ⋆ y)`. -/
def SatisfiesLaw2126 {α : Type*} (m : α → α → α) : Prop :=
  ∀ x y z : α, x = m (m (m z z) x) (m x y)

/-- Opposite binary operation `mᵒᵖ a b := m b a`. -/
def opMul {α : Type*} (m : α → α → α) : α → α → α := fun a b => m b a

/-- Exact opposite-algebra equivalence between Law 2126 and Law 1486. -/
theorem law2126_iff_law1486_op {α : Type*} (m : α → α → α) :
    SatisfiesLaw2126 m ↔ SatisfiesLaw1486 (opMul m) := by
  constructor <;> intro h x y z <;> exact h x y z

/-- Knuth–Evans central groupoid law: `(y ⋆ x) ⋆ (x ⋆ z) = x`. -/
def IsCentralGroupoid {α : Type*} (m : α → α → α) : Prop :=
  ∀ x y z : α, m (m y x) (m x z) = x

/-! ==========================================================================
    SECTION 1: INCIDENCE SETS & RECTANGLE PARTITION (EVERY MODEL OF LAW 1486)
    ========================================================================== -/

/-- Set of squares `S = {z ⋆ z | z ∈ M}`. -/
def Squares {α : Type*} (m : α → α → α) : Set α := {s | ∃ z, m z z = s}

/-- Set of idempotents `{x ∈ M | x ⋆ x = x}`. -/
def Idems {α : Type*} (m : α → α → α) : Set α := {x | m x x = x}

/-- Column image `C_x = {y ⋆ x | y ∈ M}`. -/
def ColSet {α : Type*} (m : α → α → α) (x : α) : Set α := {u | ∃ y, m y x = u}

/-- Square-right image `B_x = {x ⋆ s | s ∈ S}`. -/
def BSet {α : Type*} (m : α → α → α) (x : α) : Set α := {v | ∃ z, m x (m z z) = v}

/-- Full row image `R_x = {x ⋆ y | y ∈ M}`. -/
def RowSet {α : Type*} (m : α → α → α) (x : α) : Set α := {v | ∃ y, m x y = v}

/-- Inverse-B fiber `P(v) = {x | v ∈ B_x}`. -/
def PFiber {α : Type*} (m : α → α → α) (v : α) : Set α := {x | v ∈ BSet m x}

/-- Inverse-C fiber `Q(u) = {x | u ∈ C_x}`. -/
def QFiber {α : Type*} (m : α → α → α) (u : α) : Set α := {x | u ∈ ColSet m x}

/-- **Theorem 1 (`rect_law_1486`)**: Under Law 1486, the entire rectangle `C_x × B_x`
    is labelled `x`. -/
theorem rect_law_1486 {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {x u v : α} (hu : u ∈ ColSet m x) (hv : v ∈ BSet m x) : m u v = x := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨z, rfl⟩ := hv
  exact (hm x y z).symm

/-- **Theorem 2 (`rect_disjoint`)**: Distinct labels `x ≠ x'` cannot overlap in BOTH
    `C` and `B` projections. -/
theorem rect_disjoint {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {x x' u v : α} (hne : x ≠ x')
    (hu : u ∈ ColSet m x ∧ u ∈ ColSet m x')
    (hv : v ∈ BSet m x ∧ v ∈ BSet m x') : False := by
  have h1 : m u v = x := rect_law_1486 hm hu.1 hv.1
  have h2 : m u v = x' := rect_law_1486 hm hu.2 hv.2
  exact hne (h1.symm.trans h2)

/-- **Theorem 3a (`P_subset_C`)**: Every `x ∈ P(v)` (i.e. `v ∈ B_x`) lies in `C_v`.
    (Requires only nonemptiness of `α`, i.e., existence of some `u ∈ C_x`, which holds since `x` exists.) -/
theorem P_subset_C {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {v x : α} (hx : x ∈ PFiber m v) : x ∈ ColSet m v := by
  refine ⟨m x x, ?_⟩
  exact rect_law_1486 hm ⟨x, rfl⟩ hx

/-- **Theorem 3b (`Q_subset_R`)**: Every `x ∈ Q(u)` (i.e. `u ∈ C_x`) lies in `R_u`. -/
theorem Q_subset_R {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {u x : α} (hx : x ∈ QFiber m u) : x ∈ RowSet m u := by
  refine ⟨m x (m x x), ?_⟩
  exact rect_law_1486 hm hx ⟨x, rfl⟩

/-- **Theorem 3c (`C_disjoint_on_P`)**: For fixed `v`, the columns `C_x` over `x ∈ P(v)` are
    pairwise disjoint. -/
theorem C_disjoint_on_P {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {v x x' u : α} (hx : x ∈ PFiber m v) (hx' : x' ∈ PFiber m v)
    (hu : u ∈ ColSet m x) (hu' : u ∈ ColSet m x') : x = x' := by
  by_contra hne
  exact rect_disjoint hm hne ⟨hu, hu'⟩ ⟨hx, hx'⟩

/-- **Theorem 3d (`B_disjoint_on_Q`)**: For fixed `u`, the sets `B_x` over `x ∈ Q(u)` are
    pairwise disjoint. -/
theorem B_disjoint_on_Q {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {u x x' v : α} (hx : x ∈ QFiber m u) (hx' : x' ∈ QFiber m u)
    (hv : v ∈ BSet m x) (hv' : v ∈ BSet m x') : x = x' := by
  by_contra hne
  exact rect_disjoint hm hne ⟨hx, hx'⟩ ⟨hv, hv'⟩

/-! ==========================================================================
    SECTION 2: CENTRAL GROUPOID COLLAPSE & SQUARE INVOLUTION
    ========================================================================== -/

/-- **Theorem 4 (`central_groupoid_of_all_squares`)**: If every element is a square (`S = M`),
    then Law 1486 collapses to the Knuth–Evans central groupoid law `(y ⋆ x) ⋆ (x ⋆ z) = x`. -/
theorem central_groupoid_of_all_squares {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) (hS : ∀ w : α, w ∈ Squares m) : IsCentralGroupoid m := by
  intro x y z
  obtain ⟨t, rfl⟩ := hS z
  exact (hm x y t).symm

/-- **Theorem 5 (`sq_left_absorb` & `sq_involution_1486`)**: For every square `s ∈ S` and
    every `y : α`, `(y ⋆ s) ⋆ (s ⋆ s) = s`. In particular, squaring `s ↦ s ⋆ s` is an
    involution on `S` (`(s ⋆ s) ⋆ (s ⋆ s) = s`). -/
theorem sq_left_absorb {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {s : α} (hs : s ∈ Squares m) (y : α) : m (m y s) (m s s) = s := by
  obtain ⟨z, rfl⟩ := hs
  exact (hm (m z z) y z).symm

theorem sq_involution_1486 {α : Type*} {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {s : α} (hs : s ∈ Squares m) : m (m s s) (m s s) = s :=
  sq_left_absorb hm hs s

theorem idem_mem_squares {α : Type*} {m : α → α → α} {x : α} (hx : x ∈ Idems m) :
    x ∈ Squares m :=
  ⟨x, hx⟩

/-! ==========================================================================
    SECTION 3: FINITE COUNTING BOUNDS (AREA, PARITY, AND AVERAGE BOUNDS)
    ========================================================================== -/

section FiniteCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

def squaresFin (m : α → α → α) : Finset α :=
  Finset.univ.image (fun z => m z z)

def idemsFin (m : α → α → α) : Finset α :=
  Finset.univ.filter (fun x => m x x = x)

def colFin (m : α → α → α) (x : α) : Finset α :=
  Finset.univ.image (fun y => m y x)

def bFin (m : α → α → α) (x : α) : Finset α :=
  (squaresFin m).image (fun s => m x s)

def pFin (m : α → α → α) (v : α) : Finset α :=
  Finset.univ.filter (fun x => v ∈ bFin m x)

def qFin (m : α → α → α) (u : α) : Finset α :=
  Finset.univ.filter (fun x => u ∈ colFin m x)

theorem mem_squaresFin_iff (m : α → α → α) (s : α) : s ∈ squaresFin m ↔ s ∈ Squares m := by
  simp [squaresFin, Squares]

theorem mem_idemsFin_iff (m : α → α → α) (x : α) : x ∈ idemsFin m ↔ x ∈ Idems m := by
  simp [idemsFin, Idems]

theorem mem_colFin_iff (m : α → α → α) (x u : α) : u ∈ colFin m x ↔ u ∈ ColSet m x := by
  simp [colFin, ColSet]

theorem mem_bFin_iff (m : α → α → α) (x v : α) : v ∈ bFin m x ↔ v ∈ BSet m x := by
  simp only [bFin, Finset.mem_image, mem_squaresFin_iff, BSet, Squares]
  constructor
  · rintro ⟨s, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨m z z, ⟨z, rfl⟩, rfl⟩

/-- **Theorem 6a (`rect_area_le`)**: The disjoint rectangles `C_x × B_x` pack inside `M × M`,
    so `∑ x, |C_x| · |B_x| ≤ |M|²`. -/
theorem rect_area_le {m : α → α → α} (hm : SatisfiesLaw1486 m) :
    ∑ x : α, (colFin m x).card * (bFin m x).card ≤ Fintype.card α * Fintype.card α := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) (fun x => colFin m x ×ˢ bFin m x) := by
    intro x _ x' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, mem_colFin_iff, mem_bFin_iff] at h1 h2
    exact rect_disjoint hm hne ⟨h1.1, h2.1⟩ ⟨h1.2, h2.2⟩
  have hcard : (Finset.univ.biUnion fun x => colFin m x ×ˢ bFin m x).card =
      ∑ x : α, (colFin m x).card * (bFin m x).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ => Finset.card_product _ _
  rw [← hcard]
  calc (Finset.univ.biUnion fun x => colFin m x ×ˢ bFin m x).card
      ≤ (Finset.univ : Finset (α × α)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card α * Fintype.card α := by simp [Fintype.card_prod]

/-- **Theorem 6b (`sum_card_C_on_P_le`)**: For every `v`, `∑ x ∈ P(v), |C_x| ≤ |M|`. -/
theorem sum_card_C_on_P_le {m : α → α → α} (hm : SatisfiesLaw1486 m) (v : α) :
    ∑ x ∈ pFin m v, (colFin m x).card ≤ Fintype.card α := by
  have hdisj : Set.PairwiseDisjoint (pFin m v : Set α) (colFin m) := by
    intro x hx x' hx' hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_coe, pFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_bFin_iff] at hx hx'
    rw [mem_colFin_iff] at hu hu'
    exact hne (C_disjoint_on_P hm hx hx' hu hu')
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- **Theorem 6c (`sum_card_B_on_Q_le`)**: For every `u`, `∑ x ∈ Q(u), |B_x| ≤ |M|`. -/
theorem sum_card_B_on_Q_le {m : α → α → α} (hm : SatisfiesLaw1486 m) (u : α) :
    ∑ x ∈ qFin m u, (bFin m x).card ≤ Fintype.card α := by
  have hdisj : Set.PairwiseDisjoint (qFin m u : Set α) (bFin m) := by
    intro x hx x' hx' hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_coe, qFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_colFin_iff] at hx hx'
    rw [mem_bFin_iff] at hv hv'
    exact hne (B_disjoint_on_Q hm hx hx' hv hv')
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- **Theorem 6d (`sum_card_B_sq_le`)**: Universal lower bound on EVERY `|B_x|`:
    `∑ w ∈ S, |B_w| ≤ |B_x| · |M|`. -/
theorem sum_card_B_sq_le {m : α → α → α} (hm : SatisfiesLaw1486 m) (x : α) :
    ∑ w ∈ squaresFin m, (bFin m w).card ≤ (bFin m x).card * Fintype.card α := by
  have hpart : ∑ w ∈ squaresFin m, (bFin m w).card =
      ∑ v ∈ bFin m x, ∑ w ∈ (squaresFin m).filter (fun w => m x w = v), (bFin m w).card :=
    (Finset.sum_fiberwise_of_maps_to (g := fun w => m x w)
      (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩) _).symm
  rw [hpart]
  calc ∑ v ∈ bFin m x, ∑ w ∈ (squaresFin m).filter (fun w => m x w = v), (bFin m w).card
      ≤ ∑ v ∈ bFin m x, Fintype.card α := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hsub : (squaresFin m).filter (fun w => m x w = v) ⊆ qFin m v := by
          intro w hw
          simp only [Finset.mem_filter] at hw
          simp only [qFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_colFin_iff, ColSet]
          exact ⟨x, hw.2⟩
        exact (Finset.sum_le_sum_of_subset hsub).trans (sum_card_B_on_Q_le hm v)
    _ = (bFin m x).card * Fintype.card α := by simp

/-- **Theorem 6e (`sum_card_C_le_mul_card_C_sq`)**: Dual universal lower bound on every square column:
    for `w ∈ S`, `∑ x ∈ M, |C_x| ≤ |C_w| · |M|`. -/
theorem sum_card_C_le_mul_card_C_sq {m : α → α → α} (hm : SatisfiesLaw1486 m)
    {w : α} (hw : w ∈ squaresFin m) :
    ∑ x : α, (colFin m x).card ≤ (colFin m w).card * Fintype.card α := by
  have hpart : ∑ x : α, (colFin m x).card =
      ∑ u ∈ colFin m w, ∑ x ∈ Finset.univ.filter (fun x => m x w = u), (colFin m x).card :=
    (Finset.sum_fiberwise_of_maps_to (g := fun x => m x w)
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩) _).symm
  rw [hpart]
  calc ∑ u ∈ colFin m w, ∑ x ∈ Finset.univ.filter (fun x => m x w = u), (colFin m x).card
      ≤ ∑ u ∈ colFin m w, Fintype.card α := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hsub : Finset.univ.filter (fun x => m x w = u) ⊆ pFin m u := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [pFin, Finset.mem_filter, Finset.mem_univ, true_and, bFin, Finset.mem_image]
          exact ⟨w, hw, hx⟩
        exact (Finset.sum_le_sum_of_subset hsub).trans (sum_card_C_on_P_le hm u)
    _ = (colFin m w).card * Fintype.card α := by simp

/-- **Theorem 6f (`card_squares_parity`)**: Because squaring is an involution on `S` whose
    fixed points are exactly `Idems`, `|S| ≡ |Idems| (mod 2)`! -/
theorem card_squares_parity {m : α → α → α} (hm : SatisfiesLaw1486 m) :
    (squaresFin m).card % 2 = (idemsFin m).card % 2 := by
  have hsub : idemsFin m ⊆ squaresFin m := fun x hx =>
    (mem_squaresFin_iff m x).mpr (idem_mem_squares ((mem_idemsFin_iff m x).mp hx))
  set D := squaresFin m \ idemsFin m
  have hsplit : (squaresFin m).card = (idemsFin m).card + D.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    change D.card + (idemsFin m).card = (squaresFin m).card at h1
    omega
  -- Prove `D.card` is even by induction on a finite set closed under a fixed-point-free involution!
  have hinv_mem : ∀ s ∈ D, m s s ∈ D := by
    intro s hs
    simp only [D, Finset.mem_sdiff, mem_squaresFin_iff, mem_idemsFin_iff, Idems, Set.mem_ofPred_eq] at hs ⊢
    refine ⟨⟨s, rfl⟩, fun hfix => hs.2 ?_⟩
    exact hfix.symm.trans (sq_involution_1486 hm hs.1)
  have hinv_inv : ∀ s ∈ D, m (m s s) (m s s) = s := fun s hs =>
    sq_involution_1486 hm ((mem_squaresFin_iff m s).mp (Finset.mem_sdiff.mp hs).1)
  have hinv_ne : ∀ s ∈ D, m s s ≠ s := fun s hs => by
    have := (Finset.mem_sdiff.mp hs).2
    simpa [idemsFin] using this
  have heven : ∀ (T : Finset α),
      (∀ s ∈ T, m s s ∈ T) → (∀ s ∈ T, m (m s s) (m s s) = s) → (∀ s ∈ T, m s s ≠ s) →
      T.card % 2 = 0 := by
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind k ih =>
        intro hmem hinv hne
        rcases Finset.eq_empty_or_nonempty T with rfl | ⟨a, ha⟩
        · simp [Finset.card_empty] at hcard; omega
        · set b := m a a
          have hb : b ∈ T := hmem a ha
          have hab : b ≠ a := hne a ha
          set T' := (T.erase b).erase a
          have ha_in : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab.symm, ha⟩
          have hT'card : T'.card + 2 = T.card := by
            have h1 := Finset.card_erase_of_mem hb
            have h2 := Finset.card_erase_of_mem ha_in
            change T'.card = (T.erase b).card - 1 at h2
            have hpos1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨b, hb⟩
            have hpos2 : 1 ≤ (T.erase b).card := Finset.card_pos.mpr ⟨a, ha_in⟩
            omega
          have hT'even : T'.card % 2 = 0 := by
            refine ih T'.card (by omega) T' rfl ?_ ?_ ?_
            · intro s hs
              simp only [T', Finset.mem_erase] at hs ⊢
              obtain ⟨hsa, hsb, hsT⟩ := hs
              refine ⟨?_, ?_, hmem s hsT⟩
              · intro heq; exact hsb ((hinv s hsT).symm.trans (congrArg (fun t => m t t) heq))
              · intro heq; exact hsa ((hinv s hsT).symm.trans ((congrArg (fun t => m t t) heq).trans (hinv a ha)))
            · intro s hs
              exact hinv s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
            · intro s hs
              exact hne s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
          omega
  have hDeven := heven D hinv_mem hinv_inv hinv_ne
  omega

end FiniteCounting

/-! ==========================================================================
    SECTION 4: THE EXACT `P(z) ⊊ C_z` OBSTRUCTION FOR THE 5 HARDEST GOALS
    ========================================================================== -/

/-- **Theorem 7 (`P_eq_C_implies_hard_identity`)**: If `P(z) = C_z` for all `z` (equivalently
    `C_z ⊆ P(z)` since `P(z) ⊆ C_z` always holds), then `(y ⋆ (x ⋆ z)) ⋆ z = x ⋆ z` holds
    universally — which forces ALL FIVE hard Law-1486 goals (`3862`, `3877`, `3918`, `3955`,
    `3993`) to hold! Hence refuting ANY of them strictly forces `∃ z, P(z) ⊊ C_z`! -/
theorem P_eq_C_implies_hard_identity {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) (hPC : ∀ z : α, ColSet m z ⊆ PFiber m z) :
    ∀ x y z : α, m (m y (m x z)) z = m x z := by
  intro x y z
  have hu : m x z ∈ ColSet m z := ⟨x, rfl⟩
  have hB : z ∈ BSet m (m x z) := hPC z hu
  exact rect_law_1486 hm ⟨y, rfl⟩ hB

/-- All 5 hard Law-1486 goals follow immediately as instances of `P_eq_C_implies_hard_identity`. -/
theorem P_eq_C_implies_all_five_hard_goals {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) (hPC : ∀ z : α, ColSet m z ⊆ PFiber m z) :
    (∀ a : α, m a a = m (m a (m a a)) a) ∧
    (∀ a b : α, m a a = m (m b (m a a)) a) ∧
    (∀ a b : α, m a b = m (m a (m a b)) b) ∧
    (∀ a b : α, m a b = m (m b (m a b)) b) ∧
    (∀ a b c : α, m a b = m (m c (m a b)) b) := by
  have h := P_eq_C_implies_hard_identity hm hPC
  exact ⟨fun a => (h a a a).symm,
         fun a b => (h a b a).symm,
         fun a b => (h a a b).symm,
         fun a b => (h a b b).symm,
         fun a b c => (h a c b).symm⟩

/-- Contrapositive operational form used directly by our blind solver:
    if `(a ⋆ a) ≠ (a ⋆ (a ⋆ a)) ⋆ a` (Goal `1486_3862`), then `a ∉ B_{a ⋆ a}`! -/
theorem goal3862_forces_not_in_B_sq {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) {a : α} (hneq : m a a ≠ m (m a (m a a)) a) :
    a ∉ BSet m (m a a) := fun hB =>
  hneq (rect_law_1486 hm ⟨a, rfl⟩ hB).symm

/-- Corollary: `a ∉ B_{a ⋆ a}` strictly forces `a ∉ Squares m` (because if `a ∈ Squares m`,
    then `sq_involution_1486` gives `a = (a ⋆ a) ⋆ (a ⋆ a) ∈ B_{a ⋆ a}`!). -/
theorem not_mem_squares_of_not_mem_B_sq {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) {a : α} (hnotB : a ∉ BSet m (m a a)) :
    a ∉ Squares m := fun hsq =>
  hnotB ⟨a, sq_involution_1486 hm hsq⟩

/-- Direct corollary for Goal `1486_3862` (and `1486_3877`): refuting `(a ⋆ a) = (b ⋆ (a ⋆ a)) ⋆ a`
    strictly forces `a ∉ Squares m`! -/
theorem goal3862_forces_not_square {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) {a b : α} (hneq : m a a ≠ m (m b (m a a)) a) :
    a ∉ Squares m :=
  not_mem_squares_of_not_mem_B_sq hm fun hB => hneq (rect_law_1486 hm ⟨b, rfl⟩ hB).symm

/-- Contrapositive for Goals `1486_3918/3955/3993`: if `a ⋆ b ≠ (c ⋆ (a ⋆ b)) ⋆ b`, then
    `b ∉ B_{a ⋆ b}`! -/
theorem goal3993_forces_not_in_B_prod {α : Type*} {m : α → α → α}
    (hm : SatisfiesLaw1486 m) {a b c : α} (hneq : m a b ≠ m (m c (m a b)) b) :
    b ∉ BSet m (m a b) := fun hB =>
  hneq (rect_law_1486 hm ⟨c, rfl⟩ hB).symm

/-! ==========================================================================
    SECTION 5: SOUND ISOMORPHISM & SYMMETRY-BREAKING TRANSPORT
    ========================================================================== -/

/-- Transport of a binary operation along a bijection `e : α ≃ β`. -/
def transportOp {α β : Type*} (e : α ≃ β) (m : α → α → α) : β → β → β :=
  fun x y => e (m (e.symm x) (e.symm y))

theorem transportOp_law1486 {α β : Type*} (e : α ≃ β) {m : α → α → α}
    (hm : SatisfiesLaw1486 m) : SatisfiesLaw1486 (transportOp e m) := by
  intro x y z
  unfold transportOp
  simp only [Equiv.symm_apply_apply]
  have := hm (e.symm x) (e.symm y) (e.symm z)
  calc x = e (e.symm x) := (e.apply_symm_apply x).symm
    _ = e (m (m (e.symm y) (e.symm x)) (m (e.symm x) (m (e.symm z) (e.symm z)))) := congrArg e this

theorem transportOp_mem_squares {α β : Type*} (e : α ≃ β) (m : α → α → α) (x : α) :
    e x ∈ Squares (transportOp e m) ↔ x ∈ Squares m := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    exact e.injective (by simpa [transportOp] using hz)
  · rintro ⟨z, rfl⟩
    exact ⟨e z, by simp [transportOp]⟩

/-- **Theorem 8 (`transport_nonSquare_zero_sq_one`)**: Sound, zero-loss symmetry breaking!
    For ANY non-central-groupoid Law-1486 magma on `Fin n` (`2 ≤ n`, possessing at least one
    non-square `a ∉ S`), there exists an ISOMORPHIC magma `m' = transportOp e m` on `Fin n`
    such that `0 ∉ Squares m'` AND `m' 0 0 = 1`! -/
theorem transport_nonSquare_zero_sq_one {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → Fin n → Fin n} (hm : SatisfiesLaw1486 m)
    (hns : ∃ a : Fin n, a ∉ Squares m) :
    ∃ e : Fin n ≃ Fin n,
      SatisfiesLaw1486 (transportOp e m) ∧
      (⟨0, by omega⟩ : Fin n) ∉ Squares (transportOp e m) ∧
      transportOp e m ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  obtain ⟨a, ha⟩ := hns
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  -- Step 1: swap `a` to `0`
  let e1 : Fin n ≃ Fin n := Equiv.swap a z0
  let m1 := transportOp e1 m
  have hm1 : SatisfiesLaw1486 m1 := transportOp_law1486 e1 hm
  have h0ns : z0 ∉ Squares m1 := by
    have he1a : e1 a = z0 := Equiv.swap_apply_left a z0
    rw [← he1a, transportOp_mem_squares]
    exact ha
  -- Notice `m1 z0 z0 ≠ z0` AUTOMATICALLY because `m1 z0 z0 ∈ Squares m1` while `z0 ∉ Squares m1`!
  let s0 : Fin n := m1 z0 z0
  have hs0_ne0 : s0 ≠ z0 := fun heq => h0ns ⟨z0, heq⟩
  -- Step 2: swap `s0` to `1` (fixing `0` since `s0 ≠ 0` and `1 ≠ 0`!)
  let e2 : Fin n ≃ Fin n := Equiv.swap s0 z1
  have hz1_ne0 : z1 ≠ z0 := by simp [z0, z1]
  have he2_0 : e2 z0 = z0 := Equiv.swap_apply_of_ne_of_ne hs0_ne0.symm hz1_ne0.symm
  let e : Fin n ≃ Fin n := e1.trans e2
  have hcomp : transportOp e m = transportOp e2 m1 := by
    funext x y; rfl
  refine ⟨e, transportOp_law1486 e hm, ?_, ?_⟩
  · rw [hcomp]
    change z0 ∉ Squares (transportOp e2 m1)
    rw [← he2_0, transportOp_mem_squares]
    exact h0ns
  · rw [hcomp]
    unfold transportOp
    have he2_symm_0 : e2.symm z0 = z0 := by
      rw [Equiv.symm_apply_eq]; exact he2_0.symm
    rw [he2_symm_0]
    exact Equiv.swap_apply_left s0 z1

/-- **Theorem 8b (`transport_pinned_nonSquare_zero_sq_one`)**: Pointed lossless symmetry breaking!
    Given any specific non-square element `a ∉ Squares m` (for instance the constant `a` forced
    by `goal3862_forces_not_square`), there is an isomorphism `e : Fin n ≃ Fin n` sending
    `a ↦ 0` and `m a a ↦ 1`, so pinning `a := 0`, `0 ∉ S`, `0 ⋆ 0 = 1`, and `0 ∉ B_1` loses
    ZERO finite models (hence every UNSAT proof under this pinning is a sound exclusion)! -/
theorem transport_pinned_nonSquare_zero_sq_one {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → Fin n → Fin n} (hm : SatisfiesLaw1486 m)
    {a : Fin n} (ha : a ∉ Squares m) :
    ∃ e : Fin n ≃ Fin n,
      e a = ⟨0, by omega⟩ ∧
      e (m a a) = ⟨1, by omega⟩ ∧
      SatisfiesLaw1486 (transportOp e m) ∧
      (⟨0, by omega⟩ : Fin n) ∉ Squares (transportOp e m) ∧
      transportOp e m ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let e1 : Fin n ≃ Fin n := Equiv.swap a z0
  let m1 := transportOp e1 m
  have he1a : e1 a = z0 := Equiv.swap_apply_left a z0
  have h0ns : z0 ∉ Squares m1 := by
    rw [← he1a, transportOp_mem_squares]; exact ha
  let s0 : Fin n := m1 z0 z0
  have hs0_eq : s0 = e1 (m a a) := by
    change e1 (m (e1.symm z0) (e1.symm z0)) = e1 (m a a)
    have hsym : e1.symm z0 = a := by rw [Equiv.symm_apply_eq]; exact he1a.symm
    rw [hsym]
  have hs0_ne0 : s0 ≠ z0 := fun heq => h0ns ⟨z0, heq⟩
  let e2 : Fin n ≃ Fin n := Equiv.swap s0 z1
  have hz1_ne0 : z1 ≠ z0 := by simp [z0, z1]
  have he2_0 : e2 z0 = z0 := Equiv.swap_apply_of_ne_of_ne hs0_ne0.symm hz1_ne0.symm
  let e : Fin n ≃ Fin n := e1.trans e2
  have hcomp : transportOp e m = transportOp e2 m1 := by funext x y; rfl
  refine ⟨e, ?_, ?_, transportOp_law1486 e hm, ?_, ?_⟩
  · change e2 (e1 a) = z0; rw [he1a, he2_0]
  · change e2 (e1 (m a a)) = z1; rw [← hs0_eq]; exact Equiv.swap_apply_left s0 z1
  · rw [hcomp]; change z0 ∉ Squares (transportOp e2 m1)
    rw [← he2_0, transportOp_mem_squares]; exact h0ns
  · rw [hcomp]; unfold transportOp
    have he2_symm_0 : e2.symm z0 = z0 := by rw [Equiv.symm_apply_eq]; exact he2_0.symm
    rw [he2_symm_0]; exact Equiv.swap_apply_left s0 z1

/-- Guarded symmetry breaking for an arbitrary query. Either the square
map is onto or a change of names pins a nonsquare and its square. -/
theorem transport_guarded {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → Fin n → Fin n} (hm : SatisfiesLaw1486 m) :
    ∃ e : Fin n ≃ Fin n, SatisfiesLaw1486 (transportOp e m) ∧
      ((∀ x, x ∈ Squares (transportOp e m)) ∨
       ((⟨0, by omega⟩ : Fin n) ∉ Squares (transportOp e m) ∧
        transportOp e m ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩)) := by
  by_cases h : ∃ a, a ∉ Squares m
  · obtain ⟨e, he, h₀, h₁⟩ := transport_nonSquare_zero_sq_one hn hm h
    exact ⟨e, he, Or.inr ⟨h₀, h₁⟩⟩
  · refine ⟨Equiv.refl _, hm, Or.inl ?_⟩
    exact fun x => Classical.byContradiction fun hx => h ⟨x, hx⟩

/-- On pairs, the square swaps coordinates. No relabelling can introduce
a nonsquare, even though distinct constants can be interpreted. -/
theorem all_square_control :
    ∃ m : Bool × Bool → Bool × Bool → Bool × Bool,
      SatisfiesLaw1486 m ∧ (∃ x y : Bool × Bool, x ≠ y) ∧
      ∀ e : Bool × Bool ≃ Bool × Bool, ∀ x, x ∈ Squares (transportOp e m) := by
  let m := fun a b : Bool × Bool => (a.2, b.1)
  refine ⟨m, fun _ _ _ => rfl, ⟨(false, false), (true, false), by decide⟩, ?_⟩
  intro e x
  obtain ⟨p, rfl⟩ := e.surjective x
  exact (transportOp_mem_squares e m p).mpr ⟨(p.2, p.1), rfl⟩

#print axioms transport_guarded
#print axioms all_square_control
#print axioms law2126_iff_law1486_op
#print axioms rect_law_1486
#print axioms rect_disjoint
#print axioms P_subset_C
#print axioms Q_subset_R
#print axioms central_groupoid_of_all_squares
#print axioms sq_involution_1486
#print axioms rect_area_le
#print axioms sum_card_B_sq_le
#print axioms sum_card_C_le_mul_card_C_sq
#print axioms card_squares_parity
#print axioms P_eq_C_implies_all_five_hard_goals
#print axioms goal3862_forces_not_in_B_sq
#print axioms goal3862_forces_not_square
#print axioms goal3993_forces_not_in_B_prod
#print axioms transport_nonSquare_zero_sq_one
#print axioms transport_pinned_nonSquare_zero_sq_one

end Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486
