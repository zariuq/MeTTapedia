module

public import Mettapedia.GSLT.Memo.ConditionalInformation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathGrid

/-!
# Keeping enough evidence for a later cell-level observer

The original report remembers only occupied rows and columns. The
additional code must suffice, together with the report, for all future
individual names. An all-occupied report has a largest fibre; for large
squares even this side information saves no whole bit in the worst case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathRefinement

open Mettapedia.GSLT.Memo.ConditionalInformation
open OpenPathGrid
open scoped Classical

variable {n : ℕ} {X Y : Type*} (place : Fin n ≃ X × Y)

abbrev Full := Compatible (encode place) (encode place Set.univ)

def pad (S : Set (Fin n)) :=
  {p | p ∈ S ∨ row place p ∉ row place '' S ∨ col place p ∉ col place '' S}

theorem fills (S : Set (Fin n)) : encode place (pad place S) = encode place Set.univ := by
  rw [OpenPathGrid.exact_iff,projections]
  have sub : S ⊆ pad place S := fun _ h => .inl h
  constructor
  · apply Set.Subset.antisymm (Set.image_mono (Set.subset_univ _))
    rintro _ ⟨p,_,rfl⟩
    by_cases h : row place p ∈ row place '' S
    · exact Set.image_mono sub h
    exact ⟨p,Or.inr (Or.inl h),rfl⟩
  apply Set.Subset.antisymm (Set.image_mono (Set.subset_univ _))
  rintro _ ⟨p,_,rfl⟩
  by_cases h : col place p ∈ col place '' S
  · exact Set.image_mono sub h
  exact ⟨p,Or.inr (Or.inr h),rfl⟩

theorem largest (m : Code X Y) :
    Fintype.card (Compatible (encode place) m) ≤ Fintype.card (Full place) := by
  apply Fintype.card_le_of_injective
    (fun s : Compatible (encode place) m => (⟨pad place s, fills place s⟩ : Full place))
  intro s t e
  have eq : pad place s = pad place t := congrArg Subtype.val e
  have recover {U V : Set (Fin n)} (same : encode place U = encode place V)
      (equal : pad place U = pad place V) : U ⊆ V := by
    obtain ⟨a,b⟩ := (projections place).mp ((OpenPathGrid.exact_iff place).mp same)
    intro p hp
    have mem : p ∈ pad place V := equal ▸ (show p ∈ pad place U from .inl hp)
    rcases mem with pv|nr|nc
    · exact pv
    · exact (nr (a ▸ Set.mem_image_of_mem _ hp)).elim
    exact (nc (b ▸ Set.mem_image_of_mem _ hp)).elim
  have matching := s.property.trans t.property.symm
  exact Subtype.ext (Set.Subset.antisymm (recover matching eq) (recover matching.symm eq.symm))

theorem supplementary (C : Type*) [Fintype C] :
    supplements (encode place) id C ↔ Fintype.card (Full place) ≤ Fintype.card C := by
  rw [reconstruct]
  exact ⟨fun h => h _,fun bound m => (largest place m).trans bound⟩

section Square

variable {d : ℕ} (board : Fin n ≃ Fin d × Fin d)

/-- Boards missing one specified line. -/
noncomputable def absent (axis : Fin n → Fin d) (i : Fin d) :=
  Finset.univ.filter fun S : Set (Fin n) => i ∉ axis '' S

private theorem one_line (axis : Fin n → Fin d) (i : Fin d)
    (many : d ≤ Fintype.card {p // axis p = i}) :
    (absent axis i).card ≤ 2^(n-d) := by
  let encodeAway (S : ↥(absent axis i)) : Set {p // ¬axis p = i} :=
    {p | p.val ∈ S.val}
  have away (S : ↥(absent axis i)) (p) (hp : p ∈ S.val) : axis p ≠ i :=
    fun e => (Finset.mem_filter.mp S.property).2 ⟨p,hp,e⟩
  have inj : Function.Injective encodeAway := by
    intro S T eq
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      exact (Set.ext_iff.mp eq ⟨p,away S p hp⟩).mp hp
    intro hp
    exact (Set.ext_iff.mp eq ⟨p,away T p hp⟩).mpr hp
  have b := Fintype.card_le_of_injective encodeAway inj
  rw [Fintype.card_coe,Fintype.card_set,Fintype.card_subtype_compl,Fintype.card_fin] at b
  exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left many _))

noncomputable def missing (axis : Fin n → Fin d) :=
  Finset.univ.biUnion (absent axis)

private theorem lines (axis : Fin n → Fin d)
    (many : ∀ i, d ≤ Fintype.card {p // axis p = i}) :
    (missing axis).card ≤ d * 2^(n-d) := by
  apply Finset.card_biUnion_le.trans
  have eq := Finset.sum_const_nat (s := Finset.univ (α := Fin d))
    (f := fun _ => 2^(n-d)) (fun _ _ => rfl)
  rw [Finset.card_univ,Fintype.card_fin] at eq
  rw [← eq]
  exact Finset.sum_le_sum fun i _ => one_line axis i (many i)

private theorem missed {axis : Fin n → Fin d} {S : Set (Fin n)}
    (unequal : axis '' S ≠ axis '' Set.univ) : S ∈ missing axis := by
  obtain ⟨i,_,out⟩ :=
    Set.not_subset.mp (show ¬axis '' Set.univ ⊆ axis '' S from fun sub =>
      unequal (Set.Subset.antisymm (Set.image_mono (Set.subset_univ S)) sub))
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,out⟩⟩

private theorem intersection (pos : 0 < d) :
    0 < (missing (row board) ∩ missing (col board)).card := by
  have empty (axis : Fin n → Fin d) : ∅ ∈ missing axis :=
    Finset.mem_biUnion.mpr ⟨⟨0,pos⟩,Finset.mem_univ _,by simp [absent]⟩
  exact Finset.card_pos.mpr ⟨∅,Finset.mem_inter.mpr ⟨empty _,empty _⟩⟩

theorem omitted (pos : 0 < d) :
    2^n - Fintype.card (Full board) < (d+d) * 2^(n-d) := by
  have byRow := lines (row board) fun i => by
    conv_lhs => rw [← Fintype.card_fin d]
    apply Fintype.card_le_of_injective
      (fun j => (⟨board.symm (i,j),by simp [row]⟩ : {p // row board p = i}))
    intro j k eq
    exact (Prod.mk.inj (board.symm.injective (congrArg Subtype.val eq))).2
  have byCol := lines (col board) fun i => by
    conv_lhs => rw [← Fintype.card_fin d]
    apply Fintype.card_le_of_injective
      (fun j => (⟨board.symm (j,i),by simp [col]⟩ : {p // col board p = i}))
    intro j k eq
    exact (Prod.mk.inj (board.symm.injective (congrArg Subtype.val eq))).1
  have cover : 2^n - Fintype.card (Full board) ≤
      (missing (row board) ∪ missing (col board)).card := by
    let P := fun S => encode board S = encode board Set.univ
    have card := Fintype.card_subtype_compl P
    rw [Fintype.card_set,Fintype.card_fin] at card
    rw [← card,Fintype.card_subtype]
    apply Finset.card_le_card
    intro S h
    have bad := (Finset.mem_filter.mp h).2
    rw [show P S ↔ _ from (OpenPathGrid.exact_iff board).trans (projections board)] at bad
    exact Finset.mem_union.mpr ((not_and_or.mp bad).imp missed missed)
  have bothAxes := Finset.card_union_add_card_inter (missing (row board)) (missing (col board))
  have overlap := intersection board pos
  rw [add_mul]
  omega

private theorem powers (large : 4 ≤ d) : 2 * (d+d) ≤ 2^d := by
  induction d,large using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem majority (large : 4 ≤ d) :
    2^n < 2 * Fintype.card (Full board) := by
  have pos : 0 < d := by omega
  have h := omitted board pos
  have size := Fintype.card_congr board
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
  have fits : d ≤ n := by
    rw [size]
    exact Nat.le_mul_of_pos_left d pos
  have bound : 2 * ((d+d) * 2^(n-d)) ≤ 2^n := calc
    _ = (2 * (d+d)) * 2^(n-d) := (Nat.mul_assoc ..).symm
    _ ≤ 2^d * 2^(n-d) := Nat.mul_le_mul_right _ (powers large)
    _ = 2^n := by rw [← pow_add,Nat.add_sub_of_le fits]
  omega

/-- Keeping the projections does not save even one extra whole bit
if the board must later be recoverable on all inputs. -/
theorem whole_bits (large : 4 ≤ d) (b : ℕ) :
    supplements (encode board) id (Fin b → Bool) ↔ n ≤ b := by
  rw [supplementary]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  constructor
  · intro enough
    by_contra! less
    have low := Nat.pow_le_pow_right (n := 2) (by decide)
      (show b+1 ≤ n from less)
    rw [pow_succ] at low
    have high := majority board large
    omega
  intro enough
  have le : Fintype.card (Full board) ≤ Fintype.card (Set (Fin n)) :=
    Fintype.card_subtype_le _
  rw [Fintype.card_set,Fintype.card_fin] at le
  exact le.trans (Nat.pow_le_pow_right (by decide) enough)

end Square

open OpenPathWithdrawal

/-- Only one bit is requested, but the client may choose its typed
substitution after the original requests have disappeared. -/
def answers (C : Type*) :=
  ∃ (extra : Set (Fin n) → C) (ask : Code X Y → C → Action n → Prop),
    ∀ S τ, ask (encode place S) (extra S) τ ↔ testBatch S τ

theorem individual {S T : Set (Fin n)}
    (same : ∀ τ, testBatch S τ ↔ testBatch T τ) : S = T := by
  have eq : Equivalent (grouped id) ∅ S T := by
    intro D sub τ _
    obtain rfl := Set.eq_empty_of_subset_empty sub
    simpa using same τ
  simpa [summary_iff,summary,liveNames] using eq

theorem answers_iff (C : Type*) :
    answers place C ↔ supplements (encode place) id C := by
  constructor
  · rintro ⟨extra,ask,correct⟩
    let decode (m) (c) := {S | encode place S = m ∧ extra S = c}
    refine ⟨extra,fun m c => some (⋃₀ decode m c),fun S => ?_⟩
    have only : decode (encode place S) (extra S) = {S} := by
      ext T
      constructor
      · rintro ⟨r,e⟩
        apply individual
        intro τ
        rw [← correct,← correct,r,e]
      · rintro rfl
        exact ⟨rfl,rfl⟩
    simp [only]
  rintro ⟨extra,decode,correct⟩
  exact ⟨extra,fun m c τ => testBatch ((decode m c).getD ∅) τ,
    fun S τ => by simp [correct]⟩

theorem after_compression {d : ℕ} (board : Fin n ≃ Fin d × Fin d)
    (large : 4 ≤ d) (b : ℕ) :
    answers board (Fin b → Bool) ↔ n ≤ b :=
  (answers_iff ..).trans (whole_bits board large b)

/-- A predeclared test only needs one bit, possibly none.
The proposition does not assert decidability of open conversion. -/
theorem before_compression (τ : Action n) :
    ∃ (extra : Set (Fin n) → Bool) (ask : Code X Y → Bool → Prop),
      ∀ S, ask (encode place S) (extra S) ↔ testBatch S τ :=
  ⟨fun S => decide (testBatch S τ),fun _ b => b = true,fun _ => by simp⟩

def accepted (τ : Action n) := {p | resolved τ p}

theorem answer {S : Set (Fin n)} (τ : Action n) :
    testBatch S τ ↔ S ⊆ accepted τ := by
  rw [testBatch,OpenPathMemory.exact_pool]
  simp [Set.subset_def,accepted,resolved]

def rectangle (U : Set (Fin n)) :=
  {p | row place p ∈ row place '' U ∧ col place p ∈ col place '' U}

theorem fill (U : Set (Fin n)) : encode place (rectangle place U) = encode place U := by
  have sub : U ⊆ rectangle place U := fun _ h =>
    ⟨Set.mem_image_of_mem _ h,Set.mem_image_of_mem _ h⟩
  rw [OpenPathGrid.exact_iff,projections]
  constructor
  · apply Set.Subset.antisymm _ (Set.image_mono sub)
    rintro _ ⟨_,m,rfl⟩
    exact m.1
  apply Set.Subset.antisymm _ (Set.image_mono sub)
  rintro _ ⟨_,m,rfl⟩
  exact m.2

theorem no_extra_iff (τ : Action n) :
    (∃ ask : Code X Y → Prop, ∀ S, ask (encode place S) ↔ testBatch S τ) ↔
      rectangle place (accepted τ) = accepted τ := by
  constructor
  · rintro ⟨ask,ok⟩
    apply Set.Subset.antisymm
    · rw [← answer,← ok,fill,ok,answer]
    exact fun _ h => ⟨Set.mem_image_of_mem _ h,Set.mem_image_of_mem _ h⟩
  intro closed
  refine ⟨fun m => ∃ T, encode place T = m ∧ T ⊆ accepted τ,fun S => ?_⟩
  rw [answer]
  constructor
  · rintro ⟨T,eq,sub⟩ p hp
    obtain ⟨r,c⟩ := (projections place).mp ((OpenPathGrid.exact_iff place).mp eq.symm)
    rw [← closed]
    exact ⟨Set.image_mono sub (r ▸ Set.mem_image_of_mem _ hp),
      Set.image_mono sub (c ▸ Set.mem_image_of_mem _ hp)⟩
  exact fun sub => ⟨S,rfl,sub⟩

/-- Both sides of the rectangle boundary are inhabited by genuine
substitutions, not just by hypothetical truth tables. -/
theorem realizes (U : Set (Fin n)) : ∃ τ : Action n, accepted τ = U := by
  obtain ⟨visit,flags⟩ := OpenPathMemory.realizes_bits fun i => decide (i ∈ U)
  refine ⟨visit,?_⟩
  ext i
  simp [accepted,resolved,flags]

theorem row_free (r : Set X) :
    ∃ (τ : Action n) (ask : Code X Y → Prop),
      accepted τ = row place ⁻¹' r ∧ ∀ S, ask (encode place S) ↔ testBatch S τ := by
  obtain ⟨τ,eq⟩ := realizes (row place ⁻¹' r)
  have closed : rectangle place (accepted τ) = accepted τ := by
    rw [eq]
    apply Set.Subset.antisymm
    · rintro p ⟨⟨q,hq,e⟩,_⟩
      change row place p ∈ r
      rw [← e]
      exact hq
    exact fun _ h => ⟨Set.mem_image_of_mem _ h,Set.mem_image_of_mem _ h⟩
  obtain ⟨ask,ok⟩ := (no_extra_iff place τ).mpr closed
  exact ⟨τ,ask,eq,ok⟩

theorem diagonal_cost {d : ℕ} (board : Fin n ≃ Fin d × Fin d) (two : 2 ≤ d) :
    ∃ τ : Action n, accepted τ = {p | row board p = col board p} ∧
      ¬∃ ask : Code (Fin d) (Fin d) → Prop, ∀ S, ask (encode board S) ↔ testBatch S τ := by
  obtain ⟨τ,eq⟩ := realizes {p | row board p = col board p}
  refine ⟨τ,eq,?_⟩
  rw [no_extra_iff,eq]
  intro closed
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have off : board.symm (a,b) ∈ rectangle board {p | row board p = col board p} :=
    ⟨⟨board.symm (a,a),by simp [row,col],by simp [row]⟩,
      ⟨board.symm (b,b),by simp [row,col],by simp [col]⟩⟩
  rw [closed] at off
  have impossible : a = b := by simpa [row,col] using off
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val impossible)

end Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathRefinement
