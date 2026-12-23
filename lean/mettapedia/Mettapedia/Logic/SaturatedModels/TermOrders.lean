module

public import Mettapedia.Logic.SaturatedModels.OrderedTRSModel
public import Mettapedia.Logic.LP.Matching
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Admissible KBO and LPO Term Orders with Sound Order Closures

Provides complete, sorry-free formalizations of both:
1. **Knuth–Bendix Order (KBO)** (`KBOSpec`, `kboGroundGt`, `kboGt`, `KBOSpec.toTotalGroundOrder`),
2. **Lexicographic Path Order (LPO)** (`LPOSpec`, `lpoGroundGt`, `lpoGt`, `LPOSpec.toTotalGroundOrder`),
together with a unified `ReductionOrder σ` interface and **sound order closures** for BOTH
KBO (`KBOClosure`) and LPO (`LPOClosure`) over symbolic equality and strict-inequality
constraints `(eqC, gtC)`.

In particular, `LPOClosure` directly resolves the LPO order-closure obligation left open in
Sternagel & Winkler (CADE-27, §6) and enables history-free certification of duplicating LPO
saturations (such as `118_274` from Janota–Rawson–Schulz PAAR 2026) alongside KBO systems.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.TermOrders

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Common helpers: symbols, heads, finite lexicographic order, and accessibility -/

/-- Ranked signature symbols (constants and function symbols). -/
abbrev SymId (σ : LPSignature.{u, u, v, u}) : Type u :=
  σ.constants ⊕ σ.functionSymbols

/-- Head symbol of a ground term. -/
def groundHead : GroundTerm σ → SymId σ
  | .const c => .inl c
  | .app f _ => .inr f

/-- Strict left-to-right lexicographic comparison on `Fin n → α`. -/
def FinLex {α : Type*} (gt : α → α → Prop) {n : ℕ} (a b : Fin n → α) : Prop :=
  ∃ i : Fin n, (∀ k : Fin n, k < i → a k = b k) ∧ gt (a i) (b i)

theorem FinLex.irrefl {α : Type*} {gt : α → α → Prop} (hirr : ∀ x, ¬ gt x x)
    {n : ℕ} (a : Fin n → α) : ¬ FinLex gt a a := by
  rintro ⟨i, _, hi⟩
  exact hirr (a i) hi

theorem FinLex.trans {α : Type*} {gt : α → α → Prop}
    (htr : ∀ {x y z}, gt x y → gt y z → gt x z)
    {n : ℕ} {a b c : Fin n → α} (hab : FinLex gt a b) (hbc : FinLex gt b c) :
    FinLex gt a c := by
  obtain ⟨i, hi_eq, hi_gt⟩ := hab
  obtain ⟨j, hj_eq, hj_gt⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
    rw [← hj_eq i hij]; exact hi_gt
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), htr hi_gt hj_gt⟩
  · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]; exact hj_gt

theorem FinLex.trich {α : Type*} {gt : α → α → Prop}
    (htrich : ∀ x y, x = y ∨ gt x y ∨ gt y x)
    {n : ℕ} (a b : Fin n → α) :
    a = b ∨ FinLex gt a b ∨ FinLex gt b a := by
  induction n with
  | zero =>
      left; funext i; exact Fin.elim0 i
  | succ k ih =>
      rcases htrich (a 0) (b 0) with h0 | h0 | h0
      · rcases ih (fun j => a j.succ) (fun j => b j.succ) with htail | ⟨i, heq, hgt⟩ | ⟨i, heq, hgt⟩
        · left
          funext idx
          refine Fin.cases h0 (fun j => congrFun htail j) idx
        · right; left
          refine ⟨i.succ, fun m hm => ?_, hgt⟩
          refine Fin.cases (fun _ => h0) (fun j hj => heq j (Fin.succ_lt_succ_iff.mp hj)) m hm
        · right; right
          refine ⟨i.succ, fun m hm => ?_, hgt⟩
          refine Fin.cases (fun _ => h0.symm) (fun j hj => heq j (Fin.succ_lt_succ_iff.mp hj)) m hm
      · right; left
        exact ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), h0⟩
      · right; right
        exact ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), h0⟩

theorem FinLex.update {α : Type*} {gt : α → α → Prop} {n : ℕ}
    (args : Fin n → α) (pos : Fin n) {v : α} (hgt : gt v (args pos)) :
    FinLex gt (Function.update args pos v) args := by
  refine ⟨pos, fun k hk => ?_, ?_⟩
  · simp [Function.update_of_ne (ne_of_lt hk)]
  · simpa [Function.update_self] using hgt

/-- Accessibility induction along `FinLex` for tuples whose entries are all `Acc r`. -/
theorem finLex_acc_induction {α : Type*} {r : α → α → Prop} :
    ∀ {n : ℕ} (P : (Fin n → α) → Prop),
      (∀ a : Fin n → α, (∀ i, Acc r (a i)) →
        (∀ b : Fin n → α, (∀ i, Acc r (b i)) → FinLex (fun x y => r y x) a b → P b) → P a) →
      ∀ a : Fin n → α, (∀ i, Acc r (a i)) → P a
  | 0, P, hstep, a, ha =>
      hstep a ha fun _ _ ⟨i, _, _⟩ => Fin.elim0 i
  | k + 1, P, hstep, a, ha => by
      have h0 : Acc r (a 0) := ha 0
      suffices hmain : ∀ (x : α), Acc r x →
          ∀ (tl : Fin k → α), (∀ j, Acc r (tl j)) → P (Fin.cons x tl) by
        have heq : Fin.cons (a 0) (fun j => a j.succ) = a := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq]
        exact hmain (a 0) h0 (fun j => a j.succ) (fun j => ha j.succ)
      intro x hx
      induction hx with
      | intro x _ ih_x =>
          intro tl htl
          refine finLex_acc_induction (n := k) (r := r) (fun t => P (Fin.cons x t)) ?_ tl htl
          intro t ht ih_t
          refine hstep (Fin.cons x t) (fun i => Fin.cases (Acc.intro x ‹_›) ht i) ?_
          intro b hb hlex
          have hb_eq : Fin.cons (b 0) (fun j => b j.succ) = b := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [← hb_eq]
          obtain ⟨idx, hpre, hgt⟩ := hlex
          refine Fin.cases ?_ ?_ idx hpre hgt
          · intro _ h0gt
            exact ih_x (b 0) h0gt (fun j => b j.succ) (fun j => hb j.succ)
          · intro j hj_pre hj_gt
            have hb0 : x = b 0 := hj_pre 0 (Fin.succ_pos j)
            rw [← hb0]
            refine ih_t (fun m => b m.succ) (fun m => hb m.succ) ⟨j, ?_, hj_gt⟩
            intro m hm
            exact hj_pre m.succ (Fin.succ_lt_succ_iff.mpr hm)

private theorem groundTermSize_arg_lt (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (i : Fin (σ.functionArity f)) :
    groundTermSize (args i) < groundTermSize (.app f args) := by
  have hm := Finset.single_le_sum (f := fun k => groundTermSize (args k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [groundTermSize]; omega

private theorem termSize_arg_lt (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → Term σ) (i : Fin (σ.functionArity f)) :
    (args i).size < (Term.app f args).size := by
  have hm := Finset.single_le_sum (f := fun k => (args k).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Term.size]; omega

/-- Variable occurrence count in a term (used for KBO variable condition). -/
def varCount [DecidableEq σ.vars] (x : σ.vars) : Term σ → ℕ
  | .var y => if y = x then 1 else 0
  | .const _ => 0
  | .app _ ts => ∑ i, varCount x (ts i)

/-- Structural occurrence predicate for a variable inside a term. -/
def varOccurs (x : σ.vars) : Term σ → Prop
  | .var y => y = x
  | .const _ => False
  | .app _ ts => ∃ i, varOccurs x (ts i)

theorem varCount_pos_iff_varOccurs [DecidableEq σ.vars] (x : σ.vars) (t : Term σ) :
    0 < varCount x t ↔ varOccurs x t := by
  induction t with
  | var y =>
      simp only [varCount, varOccurs]
      split_ifs with h <;> simp [h]
  | const _ => simp [varCount, varOccurs]
  | app f ts ih =>
      simp only [varCount, varOccurs, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨i, _, hi⟩; exact ⟨i, (ih i).mp hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, (ih i).mpr hi⟩

/-- Helper: finite set of variables appearing in a term. -/
def termVarFinset [DecidableEq σ.vars] : Term σ → Finset σ.vars
  | .var x => {x}
  | .const _ => ∅
  | .app _ ts => Finset.univ.biUnion fun i => termVarFinset (ts i)

theorem varOccurs_mem_termVarFinset [DecidableEq σ.vars] {x : σ.vars} {t : Term σ}
    (h : varOccurs x t) : x ∈ termVarFinset t := by
  induction t with
  | var y => simp [varOccurs] at h; subst h; simp [termVarFinset]
  | const _ => cases h
  | app f ts ih =>
      obtain ⟨i, hi⟩ := h
      simp only [termVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, ih i hi⟩

/-! ## Part 1: Admissible Knuth–Bendix Order (KBO) -/

/-- Specification of an admissible Knuth–Bendix Order with total injective precedence `prec`. -/
structure KBOSpec (σ : LPSignature.{u, u, v, u}) where
  w0 : ℕ
  hw0 : 0 < w0
  symWeight : SymId σ → ℕ
  prec : SymId σ → ℕ
  prec_inj : Function.Injective prec
  const_weight : ∀ c : σ.constants, w0 ≤ symWeight (.inl c)
  nullary_weight : ∀ f : σ.functionSymbols, σ.functionArity f = 0 → w0 ≤ symWeight (.inr f)
  unary_zero_max : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → symWeight (.inr f) = 0 →
    ∀ s : SymId σ, s ≠ .inr f → prec s < prec (.inr f)

/-- Ground term weight under a KBO specification. -/
def KBOSpec.groundWeight (spec : KBOSpec σ) : GroundTerm σ → ℕ
  | .const c => spec.symWeight (.inl c)
  | .app f args => spec.symWeight (.inr f) + ∑ i, spec.groundWeight (args i)

/-- Every ground term has weight at least `spec.w0`. -/
theorem KBOSpec.w0_le_groundWeight (spec : KBOSpec σ) (t : GroundTerm σ) :
    spec.w0 ≤ spec.groundWeight t := by
  induction t with
  | const c => exact spec.const_weight c
  | app f args ih =>
      simp only [KBOSpec.groundWeight]
      by_cases har : σ.functionArity f = 0
      · have h0 := spec.nullary_weight f har
        omega
      · let i0 : Fin (σ.functionArity f) := ⟨0, Nat.pos_of_ne_zero har⟩
        have hmem : spec.groundWeight (args i0) ≤ ∑ i, spec.groundWeight (args i) :=
          Finset.single_le_sum (f := fun i => spec.groundWeight (args i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        have hi0 := ih i0
        omega

/-- Open term weight under a KBO specification (each variable contributes `w0`). -/
def KBOSpec.termWeight (spec : KBOSpec σ) : Term σ → ℕ
  | .var _ => spec.w0
  | .const c => spec.symWeight (.inl c)
  | .app f ts => spec.symWeight (.inr f) + ∑ i, spec.termWeight (ts i)

theorem KBOSpec.w0_le_termWeight (spec : KBOSpec σ) (t : Term σ) :
    spec.w0 ≤ spec.termWeight t := by
  induction t with
  | var _ => exact le_rfl
  | const c => exact spec.const_weight c
  | app f ts ih =>
      simp only [KBOSpec.termWeight]
      by_cases har : σ.functionArity f = 0
      · have h0 := spec.nullary_weight f har; omega
      · let i0 : Fin (σ.functionArity f) := ⟨0, Nat.pos_of_ne_zero har⟩
        have hmem : spec.termWeight (ts i0) ≤ ∑ i, spec.termWeight (ts i) :=
          Finset.single_le_sum (f := fun i => spec.termWeight (ts i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        have hi0 := ih i0
        omega

/-- Exact ground-weight expansion under a grounding substitution `γ`. -/
theorem KBOSpec.groundWeight_groundTerm [DecidableEq σ.vars] (spec : KBOSpec σ)
    (γ : Grounding σ) (t : Term σ) :
    ∀ (vs : Finset σ.vars), (∀ x, varOccurs x t → x ∈ vs) →
      spec.groundWeight (γ.groundTerm t) + ∑ x ∈ vs, varCount x t * spec.w0 =
      spec.termWeight t + ∑ x ∈ vs, varCount x t * spec.groundWeight (γ x) := by
  induction t with
  | var y =>
      intro vs hvs
      have hy : y ∈ vs := hvs y rfl
      have hL : ∑ x ∈ vs, varCount x (.var y) * spec.w0 = spec.w0 := by
        rw [Finset.sum_eq_single y]
        · simp [varCount]
        · intro x _ hxy; simp [varCount, Ne.symm hxy]
        · intro h; exact absurd hy h
      have hR : ∑ x ∈ vs, varCount x (.var y) * spec.groundWeight (γ x) = spec.groundWeight (γ y) := by
        rw [Finset.sum_eq_single y]
        · simp [varCount]
        · intro x _ hxy; simp [varCount, Ne.symm hxy]
        · intro h; exact absurd hy h
      simp only [Grounding.groundTerm, KBOSpec.termWeight, hL, hR]
      omega
  | const c =>
      intro vs _
      simp [Grounding.groundTerm, KBOSpec.groundWeight, KBOSpec.termWeight, varCount]
  | app f ts ih =>
      intro vs hvs
      simp only [Grounding.groundTerm, KBOSpec.groundWeight, KBOSpec.termWeight, varCount]
      have hsum :
          ∑ i : Fin (σ.functionArity f),
            (spec.groundWeight (γ.groundTerm (ts i)) + ∑ x ∈ vs, varCount x (ts i) * spec.w0) =
          ∑ i : Fin (σ.functionArity f),
            (spec.termWeight (ts i) + ∑ x ∈ vs, varCount x (ts i) * spec.groundWeight (γ x)) := by
        refine Finset.sum_congr rfl fun i _ => ih i vs fun x hx => hvs x ⟨i, hx⟩
      simp only [Finset.sum_add_distrib] at hsum
      have hswap1 :
          ∑ x ∈ vs, (∑ i, varCount x (ts i)) * spec.w0 =
          ∑ i, ∑ x ∈ vs, varCount x (ts i) * spec.w0 := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      have hswap2 :
          ∑ x ∈ vs, (∑ i, varCount x (ts i)) * spec.groundWeight (γ x) =
          ∑ i, ∑ x ∈ vs, varCount x (ts i) * spec.groundWeight (γ x) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hswap1, hswap2]
      omega

/-- Strict ground KBO `s >_KBO t`, defined by structural recursion on `s`. -/
def kboGroundGt (spec : KBOSpec σ) : GroundTerm σ → GroundTerm σ → Prop
  | .const c, t =>
      spec.groundWeight t < spec.groundWeight (.const c) ∨
      (spec.groundWeight t = spec.groundWeight (.const c) ∧
        spec.prec (groundHead t) < spec.prec (.inl c))
  | .app f ss, .const d =>
      spec.groundWeight (.const d) < spec.groundWeight (.app f ss) ∨
      (spec.groundWeight (.const d) = spec.groundWeight (.app f ss) ∧
        spec.prec (.inl d) < spec.prec (.inr f))
  | .app f ss, .app g ts =>
      spec.groundWeight (.app g ts) < spec.groundWeight (.app f ss) ∨
      (spec.groundWeight (.app g ts) = spec.groundWeight (.app f ss) ∧
        (spec.prec (.inr g) < spec.prec (.inr f) ∨
          ∃ h : f = g, ∃ i : Fin (σ.functionArity f),
            (∀ k : Fin (σ.functionArity f), k < i → ss k = (h ▸ ts) k) ∧
            kboGroundGt spec (ss i) ((h ▸ ts) i)))
termination_by s _ => groundTermSize s
decreasing_by
  exact groundTermSize_arg_lt f ss i

theorem kboGroundGt_irrefl (spec : KBOSpec σ) (s : GroundTerm σ) :
    ¬ kboGroundGt spec s s := by
  induction s with
  | const c =>
      unfold kboGroundGt; simp [groundHead]
  | app f ss ih =>
      unfold kboGroundGt
      rintro (hlt | ⟨_, hprec | ⟨_, i, _, hi⟩⟩)
      · exact Nat.lt_irrefl _ hlt
      · exact Nat.lt_irrefl _ hprec
      · exact ih i hi

theorem kboGroundGt_trans (spec : KBOSpec σ) {a b c : GroundTerm σ}
    (hab : kboGroundGt spec a b) (hbc : kboGroundGt spec b c) :
    kboGroundGt spec a c := by
  induction a generalizing b c with
  | const ca =>
      unfold kboGroundGt at hab ⊢
      rcases hab with hw1 | ⟨hw1, hp1⟩
      · cases b with
        | const cb =>
            unfold kboGroundGt at hbc
            rcases hbc with hw2 | ⟨hw2, _⟩
            · exact Or.inl (lt_trans hw2 hw1)
            · exact Or.inl (hw2 ▸ hw1)
        | app fb ssb =>
            cases c with
            | const cc =>
                unfold kboGroundGt at hbc
                rcases hbc with hw2 | ⟨hw2, _⟩
                · exact Or.inl (lt_trans hw2 hw1)
                · exact Or.inl (hw2 ▸ hw1)
            | app fc ssc =>
                unfold kboGroundGt at hbc
                rcases hbc with hw2 | ⟨hw2, _⟩
                · exact Or.inl (lt_trans hw2 hw1)
                · exact Or.inl (hw2 ▸ hw1)
      · cases b with
        | const cb =>
            unfold kboGroundGt at hbc
            rcases hbc with hw2 | ⟨hw2, hp2⟩
            · exact Or.inl (hw1 ▸ hw2)
            · exact Or.inr ⟨hw2.trans hw1, lt_trans hp2 hp1⟩
        | app fb ssb =>
            cases c with
            | const cc =>
                unfold kboGroundGt at hbc
                rcases hbc with hw2 | ⟨hw2, hp2⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, lt_trans hp2 hp1⟩
            | app fc ssc =>
                unfold kboGroundGt at hbc
                rcases hbc with hw2 | ⟨hw2, hp2 | ⟨rfl, _⟩⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, lt_trans hp2 hp1⟩
                · exact Or.inr ⟨hw2.trans hw1, hp1⟩
  | app fa ssa ih =>
      cases b with
      | const cb =>
          unfold kboGroundGt at hab hbc
          rcases hab with hw1 | ⟨hw1, hp1⟩
          · rcases hbc with hw2 | ⟨hw2, _⟩
            · cases c <;> unfold kboGroundGt <;> exact Or.inl (lt_trans hw2 hw1)
            · cases c <;> unfold kboGroundGt <;> exact Or.inl (hw2 ▸ hw1)
          · rcases hbc with hw2 | ⟨hw2, hp2⟩
            · cases c <;> unfold kboGroundGt <;> exact Or.inl (hw1 ▸ hw2)
            · cases c with
              | const cc => unfold kboGroundGt; exact Or.inr ⟨hw2.trans hw1, lt_trans hp2 hp1⟩
              | app fc ssc => unfold kboGroundGt; exact Or.inr ⟨hw2.trans hw1, Or.inl (lt_trans hp2 hp1)⟩
      | app fb ssb =>
          unfold kboGroundGt at hab
          cases c with
          | const cc =>
              unfold kboGroundGt at hbc ⊢
              rcases hab with hw1 | ⟨hw1, hp1 | ⟨rfl, _⟩⟩
              · rcases hbc with hw2 | ⟨hw2, _⟩
                · exact Or.inl (lt_trans hw2 hw1)
                · exact Or.inl (hw2 ▸ hw1)
              · rcases hbc with hw2 | ⟨hw2, hp2⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, lt_trans hp2 hp1⟩
              · rcases hbc with hw2 | ⟨hw2, hp2⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, hp2⟩
          | app fc ssc =>
              unfold kboGroundGt at hbc ⊢
              rcases hab with hw1 | ⟨hw1, hp1 | ⟨rfl, hlex1⟩⟩
              · rcases hbc with hw2 | ⟨hw2, _⟩
                · exact Or.inl (lt_trans hw2 hw1)
                · exact Or.inl (hw2 ▸ hw1)
              · rcases hbc with hw2 | ⟨hw2, hp2 | ⟨rfl, _⟩⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, Or.inl (lt_trans hp2 hp1)⟩
                · exact Or.inr ⟨hw2.trans hw1, Or.inl hp1⟩
              · rcases hbc with hw2 | ⟨hw2, hp2 | ⟨rfl, hlex2⟩⟩
                · exact Or.inl (hw1 ▸ hw2)
                · exact Or.inr ⟨hw2.trans hw1, Or.inl hp2⟩
                · refine Or.inr ⟨hw2.trans hw1, Or.inr ⟨rfl, ?_⟩⟩
                  obtain ⟨i, hi_eq, hi_gt⟩ := hlex1
                  obtain ⟨j, hj_eq, hj_gt⟩ := hlex2
                  rcases lt_trichotomy i j with hij | rfl | hji
                  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
                    rw [← hj_eq i hij]; exact hi_gt
                  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), ih i hi_gt hj_gt⟩
                  · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
                    rw [hi_eq j hji]; exact hj_gt

theorem kboGroundGt_trich (spec : KBOSpec σ) (a b : GroundTerm σ) :
    a = b ∨ kboGroundGt spec a b ∨ kboGroundGt spec b a := by
  induction a generalizing b with
  | const ca =>
      cases b with
      | const cb =>
          rcases lt_trichotomy (spec.groundWeight (.const cb)) (spec.groundWeight (.const ca)) with hw | hw | hw
          · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inl hw))
          · rcases lt_trichotomy (spec.prec (.inl cb)) (spec.prec (.inl ca)) with hp | hp | hp
            · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inr ⟨hw, hp⟩))
            · exact Or.inl (congrArg GroundTerm.const (Sum.inl.inj (spec.prec_inj hp)).symm)
            · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inr ⟨hw.symm, hp⟩))
          · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inl hw))
      | app fb ssb =>
          rcases lt_trichotomy (spec.groundWeight (.app fb ssb)) (spec.groundWeight (.const ca)) with hw | hw | hw
          · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inl hw))
          · rcases lt_trichotomy (spec.prec (.inr fb)) (spec.prec (.inl ca)) with hp | hp | hp
            · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inr ⟨hw, hp⟩))
            · exact absurd (spec.prec_inj hp) (by intro h; cases h)
            · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inr ⟨hw.symm, hp⟩))
          · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inl hw))
  | app fa ssa ih =>
      cases b with
      | const cb =>
          rcases lt_trichotomy (spec.groundWeight (.const cb)) (spec.groundWeight (.app fa ssa)) with hw | hw | hw
          · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inl hw))
          · rcases lt_trichotomy (spec.prec (.inl cb)) (spec.prec (.inr fa)) with hp | hp | hp
            · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inr ⟨hw, hp⟩))
            · exact absurd (spec.prec_inj hp) (by intro h; cases h)
            · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inr ⟨hw.symm, hp⟩))
          · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inl hw))
      | app fb ssb =>
          rcases lt_trichotomy (spec.groundWeight (.app fb ssb)) (spec.groundWeight (.app fa ssa)) with hw | hw | hw
          · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inl hw))
          · rcases lt_trichotomy (spec.prec (.inr fb)) (spec.prec (.inr fa)) with hp | hp | hp
            · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inr ⟨hw, Or.inl hp⟩))
            · have hf : fb = fa := Sum.inr.inj (spec.prec_inj hp)
              subst hf
              have hfin : ssa = ssb ∨ FinLex (kboGroundGt spec) ssa ssb ∨ FinLex (kboGroundGt spec) ssb ssa := by
                suffices ∀ (k : ℕ) (hk : k ≤ σ.functionArity fb),
                    (∀ i : Fin (σ.functionArity fb), i.val < k → ssa i = ssb i) ∨
                    FinLex (kboGroundGt spec) ssa ssb ∨
                    FinLex (kboGroundGt spec) ssb ssa by
                  rcases this (σ.functionArity fb) le_rfl with hall | h1 | h2
                  · exact Or.inl (funext fun i => hall i i.isLt)
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr h2)
                intro k
                induction k with
                | zero => intro _; exact Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
                | succ m ihm =>
                    intro hle
                    rcases ihm (Nat.le_of_succ_le hle) with hpre | h1 | h2
                    · let idx : Fin (σ.functionArity fb) := ⟨m, hle⟩
                      rcases ih idx (ssb idx) with heq | hgt | hlt
                      · left
                        intro i hi
                        by_cases hltm : i.val < m
                        · exact hpre i hltm
                        · have hmi : i = idx := Fin.ext (by dsimp [idx]; omega)
                          rw [hmi]; exact heq
                      · exact Or.inr (Or.inl ⟨idx, fun j hj => hpre j hj, hgt⟩)
                      · exact Or.inr (Or.inr ⟨idx, fun j hj => (hpre j hj).symm, hlt⟩)
                    · exact Or.inr (Or.inl h1)
                    · exact Or.inr (Or.inr h2)
              rcases hfin with rfl | h1 | h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (by unfold kboGroundGt; exact Or.inr ⟨hw, Or.inr ⟨rfl, h1⟩⟩))
              · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inr ⟨hw.symm, Or.inr ⟨rfl, h2⟩⟩))
            · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inr ⟨hw.symm, Or.inl hp⟩))
          · exact Or.inr (Or.inr (by unfold kboGroundGt; exact Or.inl hw))

theorem kboGroundGt_weight_le (spec : KBOSpec σ) {s t : GroundTerm σ}
    (h : kboGroundGt spec s t) : spec.groundWeight t ≤ spec.groundWeight s := by
  cases s <;> cases t <;> unfold kboGroundGt at h <;> (rcases h with hw | ⟨hw, _⟩ <;> omega)

theorem kboGroundGt_app_update (spec : KBOSpec σ) (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (pos : Fin (σ.functionArity f))
    {u v : GroundTerm σ} (huv : kboGroundGt spec v u) (hpos : args pos = u) :
    kboGroundGt spec (.app f (Function.update args pos v)) (.app f args) := by
  subst hpos
  have hsum_diff :
      ∑ i, spec.groundWeight (Function.update args pos v i) + spec.groundWeight (args pos) =
      ∑ i, spec.groundWeight (args i) + spec.groundWeight v := by
    have h1 := Finset.add_sum_erase (s := Finset.univ)
      (f := fun i => spec.groundWeight (Function.update args pos v i)) (Finset.mem_univ pos)
    have h2 := Finset.add_sum_erase (s := Finset.univ)
      (f := fun i => spec.groundWeight (args i)) (Finset.mem_univ pos)
    have herase :
        ∑ i ∈ Finset.univ.erase pos, spec.groundWeight (Function.update args pos v i) =
        ∑ i ∈ Finset.univ.erase pos, spec.groundWeight (args i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self] at h1
    omega
  have hle := kboGroundGt_weight_le spec huv
  unfold kboGroundGt
  by_cases hlt : spec.groundWeight (args pos) < spec.groundWeight v
  · left; simp only [KBOSpec.groundWeight]; omega
  · have heq : spec.groundWeight (args pos) = spec.groundWeight v := by omega
    right
    refine ⟨by simp only [KBOSpec.groundWeight]; omega, Or.inr ⟨rfl, FinLex.update args pos huv⟩⟩

theorem kboGroundGt_ctx_mono (spec : KBOSpec σ) (c : GroundCtx σ) {u v : GroundTerm σ}
    (h : kboGroundGt spec v u) :
    kboGroundGt spec (c.fill v) (c.fill u) := by
  induction c with
  | hole => exact h
  | app f args pos inner ih =>
      simp only [GroundCtx.fill]
      have hupd : Function.update (Function.update args pos (inner.fill u)) pos (inner.fill v) =
          Function.update args pos (inner.fill v) := by
        funext i
        by_cases hi : i = pos
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [← hupd]
      exact kboGroundGt_app_update spec f (Function.update args pos (inner.fill u)) pos ih
        (Function.update_self pos (inner.fill u) args)

/-- Strict subterm property of admissible KBO on ground terms! -/
theorem kboGroundGt_subterm (spec : KBOSpec σ) (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (pos : Fin (σ.functionArity f)) :
    kboGroundGt spec (.app f args) (args pos) := by
  suffices hmain : ∀ N : ℕ, ∀ (f : σ.functionSymbols)
      (args : Fin (σ.functionArity f) → GroundTerm σ) (pos : Fin (σ.functionArity f)),
      groundTermSize (.app f args) ≤ N → kboGroundGt spec (.app f args) (args pos) by
    exact hmain _ f args pos le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro f args pos hN
      have hmem : spec.groundWeight (args pos) ≤ ∑ i, spec.groundWeight (args i) :=
        Finset.single_le_sum (f := fun i => spec.groundWeight (args i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ pos)
      by_cases hstrict : spec.groundWeight (args pos) < spec.groundWeight (.app f args)
      · cases hchild : args pos <;> unfold kboGroundGt <;> exact Or.inl (hchild ▸ hstrict)
      · have hweq : spec.groundWeight (args pos) = spec.groundWeight (.app f args) := by
          simp only [KBOSpec.groundWeight] at hstrict ⊢; omega
        have hfw0 : spec.symWeight (.inr f) = 0 := by
          simp only [KBOSpec.groundWeight] at hweq; omega
        have har1 : σ.functionArity f = 1 := by
          by_contra hne
          have hge2 : 2 ≤ σ.functionArity f := by
            have hpos : 0 < σ.functionArity f := Fin.pos pos; omega
          let other : Fin (σ.functionArity f) :=
            if pos.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hne_idx : other ≠ pos := by
            intro heq; dsimp [other] at heq
            split_ifs at heq with h0
            · have hv := congrArg Fin.val heq; dsimp at hv; omega
            · have hv := congrArg Fin.val heq; dsimp at hv; omega
          have hpair : spec.groundWeight (args pos) + spec.groundWeight (args other) ≤
              ∑ i, spec.groundWeight (args i) := by
            have hsub : ({pos, other} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun i => spec.groundWeight (args i)) hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hne_idx)] at hsum_le
            exact hsum_le
          have hw0 := spec.w0_le_groundWeight (args other)
          have hw0pos := spec.hw0
          simp only [KBOSpec.groundWeight] at hweq
          omega
        cases hchild : args pos with
        | const c =>
            unfold kboGroundGt
            exact Or.inr ⟨hchild ▸ hweq, spec.unary_zero_max f har1 hfw0 (.inl c) (by intro h; cases h)⟩
        | app g gargs =>
            have hsub_lt : groundTermSize (.app g gargs) < N := by
              have h1 := groundTermSize_arg_lt f args pos
              rw [hchild] at h1; omega
            unfold kboGroundGt
            refine Or.inr ⟨hchild ▸ hweq, ?_⟩
            by_cases hfg : g = f
            · subst hfg
              right
              refine ⟨rfl, pos, fun k hk => ?_, ?_⟩
              · omega
              · rw [hchild]
                exact ih (groundTermSize (.app g gargs)) hsub_lt g gargs pos le_rfl
            · left
              exact spec.unary_zero_max f har1 hfw0 (.inr g) (fun h => hfg (Sum.inr.inj h))

/-- **Well-foundedness of admissible ground KBO** via 3-level `(weight, head prec, structure)` induction. -/
theorem kboGroundGt_wf (spec : KBOSpec σ) :
    WellFounded (fun v u => kboGroundGt spec u v) := by
  let lt := fun v u => kboGroundGt spec u v
  suffices hW : ∀ W : ℕ, ∀ u : GroundTerm σ, spec.groundWeight u = W → Acc lt u by
    exact ⟨fun u => hW (spec.groundWeight u) u rfl⟩
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ihW =>
      suffices hP : ∀ P : ℕ, ∀ u : GroundTerm σ,
          spec.groundWeight u = W → spec.prec (groundHead u) = P → Acc lt u by
        intro u hu; exact hP (spec.prec (groundHead u)) u hu rfl
      intro P
      induction P using Nat.strong_induction_on with
      | ind P ihP =>
          intro u huW huP
          cases u with
          | const c =>
              refine Acc.intro (GroundTerm.const c) fun v hv => ?_
              unfold lt kboGroundGt at hv
              rcases hv with hltW | ⟨heqW, hltP⟩
              · exact ihW (spec.groundWeight v) (huW ▸ hltW) v rfl
              · exact ihP (spec.prec (groundHead v)) (huP ▸ hltP) v (heqW.trans huW) rfl
          | app f args =>
              by_cases hun0 : σ.functionArity f = 1 ∧ spec.symWeight (.inr f) = 0
              · suffices hstruct : ∀ (t : GroundTerm σ),
                    spec.groundWeight t = W → spec.prec (groundHead t) = P → Acc lt t by
                  exact hstruct (.app f args) huW huP
                intro t
                induction t with
                | const c =>
                    intro hcW hcP
                    refine Acc.intro (GroundTerm.const c) fun v hv => ?_
                    unfold lt kboGroundGt at hv
                    rcases hv with hltW | ⟨heqW, hltP⟩
                    · exact ihW (spec.groundWeight v) (hcW ▸ hltW) v rfl
                    · exact ihP (spec.prec (groundHead v)) (hcP ▸ hltP) v (heqW.trans hcW) rfl
                | app g gargs ihg =>
                    intro hgW hgP
                    have hg_eq : g = f := Sum.inr.inj (spec.prec_inj (hgP.trans huP.symm))
                    subst hg_eq
                    refine Acc.intro (GroundTerm.app g gargs) fun v hv => ?_
                    cases v with
                    | const d =>
                        unfold lt kboGroundGt at hv
                        rcases hv with hltW | ⟨heqW, hltP⟩
                        · exact ihW (spec.groundWeight (.const d)) (hgW ▸ hltW) (.const d) rfl
                        · exact ihP (spec.prec (.inl d)) (hgP ▸ hltP) (.const d) (heqW.trans hgW) rfl
                    | app g' gargs' =>
                        unfold lt kboGroundGt at hv
                        rcases hv with hltW | ⟨heqW, hltP | ⟨rfl, idx, _, hgt_idx⟩⟩
                        · exact ihW (spec.groundWeight (.app g' gargs')) (hgW ▸ hltW) (.app g' gargs') rfl
                        · exact ihP (spec.prec (.inr g')) (hgP ▸ hltP) (.app g' gargs') (heqW.trans hgW) rfl
                        · have hchildW : spec.groundWeight (gargs idx) = W := by
                            have hsum : ∑ i, spec.groundWeight (gargs i) = spec.groundWeight (gargs idx) := by
                              rw [Finset.sum_eq_single idx]
                              · intro j _ hne; exact absurd (Fin.ext (by omega)) hne
                              · intro h; exact absurd (Finset.mem_univ idx) h
                            simp only [KBOSpec.groundWeight, hun0.2, zero_add, hsum] at hgW
                            exact hgW
                          have hacc_child : Acc lt (gargs idx) := by
                            by_cases hp : spec.prec (groundHead (gargs idx)) = P
                            · exact ihg idx hchildW hp
                            · have hne_sym : groundHead (gargs idx) ≠ .inr g := by
                                intro heq; apply hp; rw [heq]; exact hgP
                              have hlt_sym : spec.prec (groundHead (gargs idx)) < P := by
                                rw [← hgP]; exact spec.unary_zero_max g hun0.1 hun0.2 _ hne_sym
                              exact ihP (spec.prec (groundHead (gargs idx))) hlt_sym (gargs idx) hchildW rfl
                          have hwrap : ∀ (c : GroundTerm σ), Acc lt c → spec.groundWeight c = W →
                              Acc lt (.app g (fun _ => c)) := by
                            intro c hc
                            induction hc with
                            | intro c _ ihc =>
                                intro hcW
                                have hwapp : spec.groundWeight (.app g (fun _ => c)) = W := by
                                  have hsum : ∑ _i : Fin (σ.functionArity g), spec.groundWeight c =
                                      spec.groundWeight c := by
                                    simp [Finset.sum_const, hun0.1]
                                  rw [KBOSpec.groundWeight, hun0.2, zero_add, hsum, hcW]
                                refine Acc.intro (GroundTerm.app g (fun _ => c)) fun w hw => ?_
                                cases w with
                                | const d =>
                                    unfold lt kboGroundGt at hw
                                    rcases hw with hltW2 | ⟨heqW2, hltP2⟩
                                    · exact ihW (spec.groundWeight (.const d)) (hwapp ▸ hltW2) (.const d) rfl
                                    · exact ihP (spec.prec (.inl d)) (hgP ▸ hltP2) (.const d) (heqW2.trans hwapp) rfl
                                | app g'' wargs =>
                                    unfold lt kboGroundGt at hw
                                    rcases hw with hltW2 | ⟨heqW2, hltP2 | ⟨rfl, j, _, hjgt⟩⟩
                                    · exact ihW (spec.groundWeight (.app g'' wargs)) (hwapp ▸ hltW2) (.app g'' wargs) rfl
                                    · exact ihP (spec.prec (.inr g'')) (hgP ▸ hltP2) (.app g'' wargs) (heqW2.trans hwapp) rfl
                                    · have hwargs_eq : wargs = fun _ => wargs j := by
                                        funext m; congr 1; exact Fin.ext (by omega)
                                      rw [hwargs_eq]
                                      have hwjW : spec.groundWeight (wargs j) = W := by
                                        have hsum2 : ∑ i : Fin (σ.functionArity g), spec.groundWeight (wargs i) =
                                            spec.groundWeight (wargs j) := by
                                          rw [Finset.sum_eq_single j]
                                          · intro m _ hne; exact absurd (Fin.ext (by omega)) hne
                                          · intro h; exact absurd (Finset.mem_univ j) h
                                        have heqW2' := heqW2.trans hwapp
                                        simp only [KBOSpec.groundWeight, hun0.2, zero_add, hsum2] at heqW2'
                                        exact heqW2'
                                      exact ihc (wargs j) hjgt hwjW
                          have hgargs'_eq : gargs' = fun _ => gargs' idx := by
                            funext m; congr 1; exact Fin.ext (by omega)
                          rw [hgargs'_eq]
                          have hchild'W : spec.groundWeight (gargs' idx) = W := by
                            have hsum : ∑ i, spec.groundWeight (gargs' i) = spec.groundWeight (gargs' idx) := by
                              rw [Finset.sum_eq_single idx]
                              · intro m _ hne; exact absurd (Fin.ext (by omega)) hne
                              · intro h; exact absurd (Finset.mem_univ idx) h
                            have heqW' := heqW.trans hgW
                            simp only [KBOSpec.groundWeight, hun0.2, zero_add, hsum] at heqW'
                            exact heqW'
                          exact hwrap (gargs' idx) (hacc_child.inv hgt_idx) hchild'W
              · have hchild_lt : ∀ (as : Fin (σ.functionArity f) → GroundTerm σ),
                    spec.groundWeight (.app f as) = W →
                    ∀ i, spec.groundWeight (as i) < W := by
                  intro as hasW i
                  simp only [KBOSpec.groundWeight] at hasW
                  by_cases hfw : 0 < spec.symWeight (.inr f)
                  · have hmem : spec.groundWeight (as i) ≤ ∑ k, spec.groundWeight (as k) :=
                      Finset.single_le_sum (f := fun k => spec.groundWeight (as k))
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    omega
                  · have hfw0 : spec.symWeight (.inr f) = 0 := by omega
                    have har_ne1 : σ.functionArity f ≠ 1 := fun h1 => hun0 ⟨h1, hfw0⟩
                    have hge2 : 2 ≤ σ.functionArity f := by
                      have hpos : 0 < σ.functionArity f := Fin.pos i; omega
                    let other : Fin (σ.functionArity f) :=
                      if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                    have hne_idx : other ≠ i := by
                      intro heq; dsimp [other] at heq
                      split_ifs at heq with h0
                      · have hv := congrArg Fin.val heq; dsimp at hv; omega
                      · have hv := congrArg Fin.val heq; dsimp at hv; omega
                    have hpair : spec.groundWeight (as i) + spec.groundWeight (as other) ≤
                        ∑ k, spec.groundWeight (as k) := by
                      have hsub : ({i, other} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
                      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
                        (f := fun k => spec.groundWeight (as k)) hsub (fun _ _ _ => Nat.zero_le _)
                      rw [Finset.sum_pair (Ne.symm hne_idx)] at hsum_le
                      exact hsum_le
                    have hw0 := spec.w0_le_groundWeight (as other)
                    have hw0pos := spec.hw0
                    omega
                refine finLex_acc_induction (r := lt)
                  (fun as => spec.groundWeight (.app f as) = W → Acc lt (.app f as)) ?_
                  args (fun i => ihW _ (hchild_lt args huW i) _ rfl) huW
                intro as _ ihas hasW
                refine Acc.intro (GroundTerm.app f as) fun v hv => ?_
                cases v with
                | const d =>
                    unfold lt kboGroundGt at hv
                    rcases hv with hltW | ⟨heqW, hltP⟩
                    · exact ihW (spec.groundWeight (.const d)) (hasW ▸ hltW) (.const d) rfl
                    · exact ihP (spec.prec (.inl d)) (huP ▸ hltP) (.const d) (heqW.trans hasW) rfl
                | app f' as' =>
                    unfold lt kboGroundGt at hv
                    rcases hv with hltW | ⟨heqW, hltP | ⟨rfl, hfl⟩⟩
                    · exact ihW (spec.groundWeight (.app f' as')) (hasW ▸ hltW) (.app f' as') rfl
                    · exact ihP (spec.prec (.inr f')) (huP ▸ hltP) (.app f' as') (heqW.trans hasW) rfl
                    · have has'W : spec.groundWeight (.app f as') = W := heqW.trans hasW
                      exact ihas as' (fun i => ihW _ (hchild_lt as' has'W i) _ rfl) hfl has'W

/-- Admissible KBO induces a `TotalGroundOrder σ` directly usable in `OrderedTRSModel`. -/
def KBOSpec.toTotalGroundOrder (spec : KBOSpec σ) : TotalGroundOrder σ where
  lt u v := kboGroundGt spec v u
  wf := kboGroundGt_wf spec
  irrefl := kboGroundGt_irrefl spec
  trans h1 h2 := kboGroundGt_trans spec h2 h1
  trich a b := by
    rcases kboGroundGt_trich spec a b with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  ctx_mono c _ _ h := kboGroundGt_ctx_mono spec c h

/-- Open-term KBO `kboGt spec s t`. -/
def kboGt [DecidableEq σ.vars] (spec : KBOSpec σ) : Term σ → Term σ → Prop
  | .var _, _ => False
  | .const _, .var _ => False
  | .const c, .const d =>
      spec.termWeight (.const d) < spec.termWeight (.const c) ∨
      (spec.termWeight (.const d) = spec.termWeight (.const c) ∧
        spec.prec (.inl d) < spec.prec (.inl c))
  | .const c, .app g ts =>
      (∀ x : σ.vars, varCount x (.app g ts) = 0) ∧
      (spec.termWeight (.app g ts) < spec.termWeight (.const c) ∨
        (spec.termWeight (.app g ts) = spec.termWeight (.const c) ∧
          spec.prec (.inr g) < spec.prec (.inl c)))
  | .app f ss, .var y =>
      (∀ x : σ.vars, varCount x (.var y) ≤ varCount x (.app f ss)) ∧
      (spec.termWeight (.var y) < spec.termWeight (.app f ss) ∨
        (spec.termWeight (.var y) = spec.termWeight (.app f ss) ∧
          σ.functionArity f = 1 ∧ spec.symWeight (.inr f) = 0 ∧ varOccurs y (.app f ss)))
  | .app f ss, .const d =>
      spec.termWeight (.const d) < spec.termWeight (.app f ss) ∨
      (spec.termWeight (.const d) = spec.termWeight (.app f ss) ∧
        spec.prec (.inl d) < spec.prec (.inr f))
  | .app f ss, .app g ts =>
      (∀ x : σ.vars, varCount x (.app g ts) ≤ varCount x (.app f ss)) ∧
      (spec.termWeight (.app g ts) < spec.termWeight (.app f ss) ∨
        (spec.termWeight (.app g ts) = spec.termWeight (.app f ss) ∧
          (spec.prec (.inr g) < spec.prec (.inr f) ∨
            ∃ h : f = g, ∃ i : Fin (σ.functionArity f),
              (∀ k : Fin (σ.functionArity f), k < i → ss k = (h ▸ ts) k) ∧
              kboGt spec (ss i) ((h ▸ ts) i))))
termination_by s _ => s.size
decreasing_by
  exact termSize_arg_lt f ss i

/-- Helper: weight inequality transferred from open terms to groundings under variable domination. -/
private theorem kbo_ground_weight_compare [DecidableEq σ.vars] (spec : KBOSpec σ)
    (γ : Grounding σ) {s t : Term σ}
    (hvc : ∀ x : σ.vars, varCount x t ≤ varCount x s) :
    spec.groundWeight (γ.groundTerm t) + spec.termWeight s ≤
    spec.groundWeight (γ.groundTerm s) + spec.termWeight t := by
  let vs := termVarFinset s ∪ termVarFinset t
  have hws := spec.groundWeight_groundTerm γ s vs
    (fun _ hx => Finset.mem_union_left _ (varOccurs_mem_termVarFinset hx))
  have hwt := spec.groundWeight_groundTerm γ t vs
    (fun _ hx => Finset.mem_union_right _ (varOccurs_mem_termVarFinset hx))
  have hdiff :
      ∑ x ∈ vs, varCount x t * spec.groundWeight (γ x) + ∑ x ∈ vs, varCount x s * spec.w0 ≤
      ∑ x ∈ vs, varCount x s * spec.groundWeight (γ x) + ∑ x ∈ vs, varCount x t * spec.w0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcx := hvc x
    have hgw := spec.w0_le_groundWeight (γ x)
    nlinarith
  omega

/-- **Ground substitution stability of open KBO**: `kboGt spec s t → kboGroundGt spec (γ s) (γ t)`. -/
theorem kboGt_ground_subst [DecidableEq σ.vars] (spec : KBOSpec σ)
    {s t : Term σ} (h : kboGt spec s t) (γ : Grounding σ) :
    kboGroundGt spec (γ.groundTerm s) (γ.groundTerm t) := by
  induction s generalizing t with
  | var _ => unfold kboGt at h; exact False.elim h
  | const c =>
      cases t with
      | var _ => unfold kboGt at h; exact False.elim h
      | const d =>
          unfold kboGt at h
          unfold kboGroundGt
          simpa [Grounding.groundTerm, KBOSpec.groundWeight, KBOSpec.termWeight, groundHead] using h
      | app g ts =>
          unfold kboGt at h
          obtain ⟨hvc0, hw⟩ := h
          have hvc : ∀ x, varCount x (.app g ts) ≤ varCount x (.const c) := fun x => by
            have := hvc0 x; simp [varCount] at this ⊢; omega
          have hcmp := kbo_ground_weight_compare spec γ hvc
          simp only [Grounding.groundTerm] at hcmp ⊢
          unfold kboGroundGt
          rcases hw with hlt | ⟨heq, hprec⟩
          · exact Or.inl (by omega)
          · by_cases hglt : spec.groundWeight (.app g (fun i => γ.groundTerm (ts i))) <
                spec.groundWeight (.const c)
            · exact Or.inl hglt
            · exact Or.inr ⟨by omega, hprec⟩
  | app f ss ih =>
      cases t with
      | var y =>
          unfold kboGt at h
          obtain ⟨hvc, hw⟩ := h
          have hcmp := kbo_ground_weight_compare spec γ hvc
          simp only [Grounding.groundTerm] at hcmp ⊢
          rcases hw with hlt | ⟨heq, _, _, ⟨i, hi⟩⟩
          · cases hgy : γ y <;> unfold kboGroundGt <;> exact Or.inl (by rw [← hgy]; omega)
          · have hsub_le : ∀ u : Term σ, varOccurs y u →
                γ.groundTerm u = γ y ∨ kboGroundGt spec (γ.groundTerm u) (γ y) := by
              intro u hu
              induction u with
              | var z => simp [varOccurs] at hu; subst hu; exact Or.inl rfl
              | const _ => cases hu
              | app g gs ihg =>
                  obtain ⟨j, hj⟩ := hu
                  rcases ihg j hj with heq' | hgt'
                  · right; rw [← heq']; exact kboGroundGt_subterm spec g (fun k => γ.groundTerm (gs k)) j
                  · right; exact kboGroundGt_trans spec
                      (kboGroundGt_subterm spec g (fun k => γ.groundTerm (gs k)) j) hgt'
            rcases hsub_le (ss i) hi with heq' | hgt'
            · rw [← heq']; exact kboGroundGt_subterm spec f (fun k => γ.groundTerm (ss k)) i
            · exact kboGroundGt_trans spec (kboGroundGt_subterm spec f (fun k => γ.groundTerm (ss k)) i) hgt'
      | const d =>
          unfold kboGt at h
          have hvc : ∀ x, varCount x (.const d) ≤ varCount x (.app f ss) := fun _ => Nat.zero_le _
          have hcmp := kbo_ground_weight_compare spec γ hvc
          simp only [Grounding.groundTerm] at hcmp ⊢
          unfold kboGroundGt
          rcases h with hlt | ⟨heq, hprec⟩
          · exact Or.inl (by omega)
          · by_cases hglt : spec.groundWeight (.const d) <
                spec.groundWeight (.app f (fun i => γ.groundTerm (ss i)))
            · exact Or.inl hglt
            · exact Or.inr ⟨by omega, hprec⟩
      | app g ts =>
          unfold kboGt at h
          obtain ⟨hvc, hw⟩ := h
          have hcmp := kbo_ground_weight_compare spec γ hvc
          simp only [Grounding.groundTerm] at hcmp ⊢
          unfold kboGroundGt
          rcases hw with hlt | ⟨heq, hcase⟩
          · exact Or.inl (by omega)
          · by_cases hglt : spec.groundWeight (.app g (fun i => γ.groundTerm (ts i))) <
                spec.groundWeight (.app f (fun i => γ.groundTerm (ss i)))
            · exact Or.inl hglt
            · have hgeq : spec.groundWeight (.app g (fun i => γ.groundTerm (ts i))) =
                  spec.groundWeight (.app f (fun i => γ.groundTerm (ss i))) := by omega
              rcases hcase with hprec | ⟨rfl, i, hi_eq, hi_gt⟩
              · exact Or.inr ⟨hgeq, Or.inl hprec⟩
              · refine Or.inr ⟨hgeq, Or.inr ⟨rfl, i, fun k hk => ?_, ih i hi_gt⟩⟩
                simp only [hi_eq k hk]

/-! ## Part 2: Admissible Lexicographic Path Order (LPO) -/

/-- Specification of an admissible Lexicographic Path Order with total injective precedence. -/
structure LPOSpec (σ : LPSignature.{u, u, v, u}) where
  prec : SymId σ → ℕ
  prec_inj : Function.Injective prec

/-- Strict ground LPO `s >_LPO t` (Dershowitz 1982). -/
def lpoGroundGt (spec : LPOSpec σ) : GroundTerm σ → GroundTerm σ → Prop
  | .const c, .const d => spec.prec (.inl d) < spec.prec (.inl c)
  | .const c, .app g ts =>
      spec.prec (.inr g) < spec.prec (.inl c) ∧ ∀ j, lpoGroundGt spec (.const c) (ts j)
  | .app f ss, .const d =>
      (∃ i, ss i = .const d ∨ lpoGroundGt spec (ss i) (.const d)) ∨
      spec.prec (.inl d) < spec.prec (.inr f)
  | .app f ss, .app g ts =>
      (∃ i, ss i = .app g ts ∨ lpoGroundGt spec (ss i) (.app g ts)) ∨
      (spec.prec (.inr g) < spec.prec (.inr f) ∧ ∀ j, lpoGroundGt spec (.app f ss) (ts j)) ∨
      (∃ h : f = g,
        (∃ i : Fin (σ.functionArity f),
          (∀ k : Fin (σ.functionArity f), k < i → ss k = (h ▸ ts) k) ∧
          lpoGroundGt spec (ss i) ((h ▸ ts) i)) ∧
        ∀ j, lpoGroundGt spec (.app f ss) (ts j))
termination_by s t => (groundTermSize s, groundTermSize t)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (groundTermSize_arg_lt _ _ _)
    | exact Prod.Lex.left _ _ (groundTermSize_arg_lt _ _ _)

theorem lpoGroundGt_subterm (spec : LPOSpec σ) (f : σ.functionSymbols)
    (ss : Fin (σ.functionArity f) → GroundTerm σ) (i : Fin (σ.functionArity f)) :
    lpoGroundGt spec (.app f ss) (ss i) := by
  cases hs : ss i with
  | const d => unfold lpoGroundGt; exact Or.inl ⟨i, Or.inl hs⟩
  | app g ts => unfold lpoGroundGt; exact Or.inl ⟨i, Or.inl hs⟩

/-- Unified transitivity for ground LPO by induction on `size a + size b + size c`. -/
theorem lpoGroundGt_trans (spec : LPOSpec σ) {a b c : GroundTerm σ}
    (hab : lpoGroundGt spec a b) (hbc : lpoGroundGt spec b c) :
    lpoGroundGt spec a c := by
  suffices hmain : ∀ N : ℕ, ∀ a b c : GroundTerm σ,
      groundTermSize a + groundTermSize b + groundTermSize c ≤ N →
      lpoGroundGt spec a b → lpoGroundGt spec b c → lpoGroundGt spec a c by
    exact hmain _ a b c le_rfl hab hbc
  intro N
  induction N with
  | zero =>
      intro a _ _ hN _ _
      have := groundTermSize_pos a; omega
  | succ n ih =>
      intro a b c hN hab hbc
      have h_all_c : ∀ {gc : σ.functionSymbols} {cs : Fin (σ.functionArity gc) → GroundTerm σ},
          c = .app gc cs → (∀ j, lpoGroundGt spec b (cs j)) → ∀ j, lpoGroundGt spec a (cs j) := by
        intro gc cs hceq hbcs j
        subst hceq
        have hlt := groundTermSize_arg_lt gc cs j
        exact ih a b (cs j) (by omega) hab (hbcs j)
      cases a with
      | const ca =>
          cases b with
          | const cb =>
              unfold lpoGroundGt at hab
              cases c with
              | const cc =>
                  unfold lpoGroundGt at hbc ⊢; exact lt_trans hbc hab
              | app gc cs =>
                  unfold lpoGroundGt at hbc ⊢
                  exact ⟨lt_trans hbc.1 hab, fun j => h_all_c rfl hbc.2 j⟩
          | app fb bs =>
              unfold lpoGroundGt at hab
              cases c with
              | const cc =>
                  unfold lpoGroundGt at hbc
                  rcases hbc with ⟨j, heqj | hgt⟩ | hp
                  · rw [← heqj]; exact hab.2 j
                  · have hlt := groundTermSize_arg_lt fb bs j
                    exact ih (.const ca) (bs j) (.const cc) (by omega) (hab.2 j) hgt
                  · unfold lpoGroundGt; exact lt_trans hp hab.1
              | app gc cs =>
                  unfold lpoGroundGt at hbc
                  rcases hbc with ⟨j, heqj | hgt⟩ | ⟨hp, hall⟩ | ⟨rfl, _, hall⟩
                  · rw [← heqj]; exact hab.2 j
                  · have hlt := groundTermSize_arg_lt fb bs j
                    exact ih (.const ca) (bs j) (.app gc cs) (by omega) (hab.2 j) hgt
                  · unfold lpoGroundGt; exact ⟨lt_trans hp hab.1, fun j => h_all_c rfl hall j⟩
                  · unfold lpoGroundGt; exact ⟨hab.1, fun j => h_all_c rfl hall j⟩
      | app fa as =>
          have hsub_lift : ∀ i, (as i = b ∨ lpoGroundGt spec (as i) b) → lpoGroundGt spec (.app fa as) c := by
            intro i hi
            have hlt := groundTermSize_arg_lt fa as i
            have hgt : lpoGroundGt spec (as i) c := by
              rcases hi with rfl | hgt1
              · exact hbc
              · exact ih (as i) b c (by omega) hgt1 hbc
            cases c <;> unfold lpoGroundGt <;> exact Or.inl ⟨i, Or.inr hgt⟩
          cases b with
          | const cb =>
              unfold lpoGroundGt at hab
              rcases hab with ⟨i, hi⟩ | hp1
              · exact hsub_lift i hi
              · cases c with
                | const cc =>
                    unfold lpoGroundGt at hbc ⊢; exact Or.inr (lt_trans hbc hp1)
                | app gc cs =>
                    unfold lpoGroundGt at hbc ⊢
                    exact Or.inr (Or.inl ⟨lt_trans hbc.1 hp1, fun j => h_all_c rfl hbc.2 j⟩)
          | app fb bs =>
              unfold lpoGroundGt at hab
              rcases hab with ⟨i, hi⟩ | ⟨hp1, hall1⟩ | ⟨rfl, hlex1, hall1⟩
              · exact hsub_lift i hi
              · cases c with
                | const cc =>
                    unfold lpoGroundGt at hbc
                    rcases hbc with ⟨j, heqj | hgt⟩ | hp2
                    · rw [← heqj]; exact hall1 j
                    · have hlt := groundTermSize_arg_lt fb bs j
                      exact ih (.app fa as) (bs j) (.const cc) (by omega) (hall1 j) hgt
                    · unfold lpoGroundGt; exact Or.inr (lt_trans hp2 hp1)
                | app gc cs =>
                    unfold lpoGroundGt at hbc
                    rcases hbc with ⟨j, heqj | hgt⟩ | ⟨hp2, hall2⟩ | ⟨rfl, _, hall2⟩
                    · rw [← heqj]; exact hall1 j
                    · have hlt := groundTermSize_arg_lt fb bs j
                      exact ih (.app fa as) (bs j) (.app gc cs) (by omega) (hall1 j) hgt
                    · unfold lpoGroundGt; exact Or.inr (Or.inl ⟨lt_trans hp2 hp1, fun j => h_all_c rfl hall2 j⟩)
                    · unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hp1, fun j => h_all_c rfl hall2 j⟩)
              · cases c with
                | const cc =>
                    unfold lpoGroundGt at hbc
                    rcases hbc with ⟨j, heqj | hgt⟩ | hp2
                    · rw [← heqj]; exact hall1 j
                    · have hlt := groundTermSize_arg_lt fa bs j
                      exact ih (.app fa as) (bs j) (.const cc) (by omega) (hall1 j) hgt
                    · unfold lpoGroundGt; exact Or.inr hp2
                | app gc cs =>
                    unfold lpoGroundGt at hbc
                    rcases hbc with ⟨j, heqj | hgt⟩ | ⟨hp2, hall2⟩ | ⟨rfl, hlex2, hall2⟩
                    · rw [← heqj]; exact hall1 j
                    · have hlt := groundTermSize_arg_lt fa bs j
                      exact ih (.app fa as) (bs j) (.app gc cs) (by omega) (hall1 j) hgt
                    · unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hp2, fun j => h_all_c rfl hall2 j⟩)
                    · unfold lpoGroundGt
                      refine Or.inr (Or.inr ⟨rfl, ?_, fun j => h_all_c rfl hall2 j⟩)
                      obtain ⟨i, hi_eq, hi_gt⟩ := hlex1
                      obtain ⟨j, hj_eq, hj_gt⟩ := hlex2
                      rcases lt_trichotomy i j with hij | rfl | hji
                      · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
                        rw [← hj_eq i hij]; exact hi_gt
                      · have hlta := groundTermSize_arg_lt fa as i
                        have hltb := groundTermSize_arg_lt fa bs i
                        have hltc := groundTermSize_arg_lt fa cs i
                        exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk),
                          ih (as i) (bs i) (cs i) (by omega) hi_gt hj_gt⟩
                      · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
                        rw [hi_eq j hji]; exact hj_gt

theorem lpoGroundGt_irrefl (spec : LPOSpec σ) (s : GroundTerm σ) :
    ¬ lpoGroundGt spec s s := by
  induction s with
  | const c => unfold lpoGroundGt; exact Nat.lt_irrefl _
  | app f ss ih =>
      unfold lpoGroundGt
      rintro (⟨i, hsub | hgt⟩ | ⟨hp, _⟩ | ⟨_, ⟨i, _, hi⟩, _⟩)
      · have hlt := groundTermSize_arg_lt f ss i
        rw [hsub] at hlt; exact Nat.lt_irrefl _ hlt
      · exact ih i (lpoGroundGt_trans spec hgt (lpoGroundGt_subterm spec f ss i))
      · exact Nat.lt_irrefl _ hp
      · exact ih i hi

theorem lpoGroundGt_app_update (spec : LPOSpec σ) (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (pos : Fin (σ.functionArity f))
    {u v : GroundTerm σ} (huv : lpoGroundGt spec v u) (hpos : args pos = u) :
    lpoGroundGt spec (.app f (Function.update args pos v)) (.app f args) := by
  subst hpos
  unfold lpoGroundGt
  refine Or.inr (Or.inr ⟨rfl, FinLex.update args pos huv, fun j => ?_⟩)
  by_cases hj : j = pos
  · subst hj
    have hsub := lpoGroundGt_subterm spec f (Function.update args j v) j
    simp only [Function.update_self] at hsub
    exact lpoGroundGt_trans spec hsub huv
  · have hsub := lpoGroundGt_subterm spec f (Function.update args pos v) j
    simpa [Function.update_of_ne hj] using hsub

theorem lpoGroundGt_ctx_mono (spec : LPOSpec σ) (c : GroundCtx σ) {u v : GroundTerm σ}
    (h : lpoGroundGt spec v u) :
    lpoGroundGt spec (c.fill v) (c.fill u) := by
  induction c with
  | hole => exact h
  | app f args pos inner ih =>
      simp only [GroundCtx.fill]
      have hupd : Function.update (Function.update args pos (inner.fill u)) pos (inner.fill v) =
          Function.update args pos (inner.fill v) := by
        funext i
        by_cases hi : i = pos
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [← hupd]
      exact lpoGroundGt_app_update spec f (Function.update args pos (inner.fill u)) pos ih
        (Function.update_self pos (inner.fill u) args)

/-- Ground totality (trichotomy) of LPO under injective precedence. -/
theorem lpoGroundGt_trich (spec : LPOSpec σ) (a b : GroundTerm σ) :
    a = b ∨ lpoGroundGt spec a b ∨ lpoGroundGt spec b a := by
  suffices hmain : ∀ N : ℕ, ∀ a b : GroundTerm σ,
      groundTermSize a + groundTermSize b ≤ N →
      a = b ∨ lpoGroundGt spec a b ∨ lpoGroundGt spec b a by
    exact hmain _ a b le_rfl
  intro N
  induction N with
  | zero => intro a _ hN; have := groundTermSize_pos a; omega
  | succ n ih =>
      intro a b hN
      cases a with
      | const ca =>
          cases b with
          | const cb =>
              rcases lt_trichotomy (spec.prec (.inl cb)) (spec.prec (.inl ca)) with h | h | h
              · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact h))
              · exact Or.inl (congrArg GroundTerm.const (Sum.inl.inj (spec.prec_inj h)).symm)
              · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact h))
          | app fb bs =>
              by_cases hex : ∃ j, bs j = .const ca ∨ lpoGroundGt spec (bs j) (.const ca)
              · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact Or.inl hex))
              · have hall : ∀ j, lpoGroundGt spec (.const ca) (bs j) := fun j => by
                  have hlt := groundTermSize_arg_lt fb bs j
                  rcases ih (.const ca) (bs j) (by omega) with h1 | h2 | h3
                  · exact False.elim (hex ⟨j, Or.inl h1.symm⟩)
                  · exact h2
                  · exact False.elim (hex ⟨j, Or.inr h3⟩)
                rcases lt_trichotomy (spec.prec (.inr fb)) (spec.prec (.inl ca)) with hp | hp | hp
                · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact ⟨hp, hall⟩))
                · exact absurd (spec.prec_inj hp) (by intro h; cases h)
                · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact Or.inr hp))
      | app fa as =>
          cases b with
          | const cb =>
              by_cases hex : ∃ i, as i = .const cb ∨ lpoGroundGt spec (as i) (.const cb)
              · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact Or.inl hex))
              · have hall : ∀ i, lpoGroundGt spec (.const cb) (as i) := fun i => by
                  have hlt := groundTermSize_arg_lt fa as i
                  rcases ih (.const cb) (as i) (by omega) with h1 | h2 | h3
                  · exact False.elim (hex ⟨i, Or.inl h1.symm⟩)
                  · exact h2
                  · exact False.elim (hex ⟨i, Or.inr h3⟩)
                rcases lt_trichotomy (spec.prec (.inl cb)) (spec.prec (.inr fa)) with hp | hp | hp
                · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact Or.inr hp))
                · exact absurd (spec.prec_inj hp) (by intro h; cases h)
                · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact ⟨hp, hall⟩))
          | app fb bs =>
              by_cases hexA : ∃ i, as i = .app fb bs ∨ lpoGroundGt spec (as i) (.app fb bs)
              · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact Or.inl hexA))
              · by_cases hexB : ∃ j, bs j = .app fa as ∨ lpoGroundGt spec (bs j) (.app fa as)
                · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact Or.inl hexB))
                · have hallA : ∀ j, lpoGroundGt spec (.app fa as) (bs j) := fun j => by
                    have hlt := groundTermSize_arg_lt fb bs j
                    rcases ih (.app fa as) (bs j) (by omega) with h1 | h2 | h3
                    · exact False.elim (hexB ⟨j, Or.inl h1.symm⟩)
                    · exact h2
                    · exact False.elim (hexB ⟨j, Or.inr h3⟩)
                  have hallB : ∀ i, lpoGroundGt spec (.app fb bs) (as i) := fun i => by
                    have hlt := groundTermSize_arg_lt fa as i
                    rcases ih (.app fb bs) (as i) (by omega) with h1 | h2 | h3
                    · exact False.elim (hexA ⟨i, Or.inl h1.symm⟩)
                    · exact h2
                    · exact False.elim (hexA ⟨i, Or.inr h3⟩)
                  rcases lt_trichotomy (spec.prec (.inr fb)) (spec.prec (.inr fa)) with hp | hp | hp
                  · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hp, hallA⟩)))
                  · have hfeq : fb = fa := Sum.inr.inj (spec.prec_inj hp)
                    subst hfeq
                    have hfin : as = bs ∨ FinLex (lpoGroundGt spec) as bs ∨ FinLex (lpoGroundGt spec) bs as := by
                      suffices ∀ (k : ℕ) (hk : k ≤ σ.functionArity fb),
                          (∀ i : Fin (σ.functionArity fb), i.val < k → as i = bs i) ∨
                          FinLex (lpoGroundGt spec) as bs ∨
                          FinLex (lpoGroundGt spec) bs as by
                        rcases this (σ.functionArity fb) le_rfl with hall | h1 | h2
                        · exact Or.inl (funext fun i => hall i i.isLt)
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inr h2)
                      intro k
                      induction k with
                      | zero => intro _; exact Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
                      | succ m ihm =>
                          intro hle
                          rcases ihm (Nat.le_of_succ_le hle) with hpre | h1 | h2
                          · let idx : Fin (σ.functionArity fb) := ⟨m, hle⟩
                            have hlt1 := groundTermSize_arg_lt fb as idx
                            have hlt2 := groundTermSize_arg_lt fb bs idx
                            rcases ih (as idx) (bs idx) (by omega) with heq | hgt | hlt
                            · left
                              intro i hi
                              by_cases hltm : i.val < m
                              · exact hpre i hltm
                              · have hmi : i = idx := Fin.ext (by dsimp [idx]; omega)
                                rw [hmi]; exact heq
                            · exact Or.inr (Or.inl ⟨idx, fun j hj => hpre j hj, hgt⟩)
                            · exact Or.inr (Or.inr ⟨idx, fun j hj => (hpre j hj).symm, hlt⟩)
                          · exact Or.inr (Or.inl h1)
                          · exact Or.inr (Or.inr h2)
                    rcases hfin with rfl | h1 | h2
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl (by unfold lpoGroundGt; exact Or.inr (Or.inr ⟨rfl, h1, hallA⟩)))
                    · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact Or.inr (Or.inr ⟨rfl, h2, hallB⟩)))
                  · exact Or.inr (Or.inr (by unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hp, hallB⟩)))

/-- **Well-foundedness of admissible ground LPO** via Dershowitz/Buchholz accessibility induction. -/
theorem lpoGroundGt_wf (spec : LPOSpec σ) :
    WellFounded (fun v u => lpoGroundGt spec u v) := by
  let lt := fun v u => lpoGroundGt spec u v
  have hbuild : ∀ P : ℕ, ∀ s : GroundTerm σ,
      spec.prec (groundHead s) = P →
      (∀ (f : σ.functionSymbols) (as : Fin (σ.functionArity f) → GroundTerm σ),
        s = .app f as → ∀ i, Acc lt (as i)) →
      Acc lt s := by
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ihP =>
        intro s hsP hargs
        cases s with
        | const c =>
            refine Acc.intro (GroundTerm.const c) fun t ht => ?_
            induction t with
            | const d =>
                unfold lt lpoGroundGt at ht
                exact ihP (spec.prec (.inl d)) (hsP ▸ ht) (.const d) rfl (fun _ _ h => by cases h)
            | app g ts ihg =>
                unfold lt lpoGroundGt at ht
                exact ihP (spec.prec (.inr g)) (hsP ▸ ht.1) (.app g ts) rfl
                  (fun _ _ h => by cases h; exact fun j => ihg j (ht.2 j))
        | app f as =>
            have has_acc : ∀ i, Acc lt (as i) := hargs f as rfl
            refine finLex_acc_induction (r := lt) (fun bs => Acc lt (.app f bs)) ?_ as has_acc
            intro bs hbs_acc ih_bs
            refine Acc.intro (GroundTerm.app f bs) fun t ht => ?_
            induction t with
            | const d =>
                unfold lt lpoGroundGt at ht
                rcases ht with ⟨i, heqi | hgt⟩ | hp
                · rw [← heqi]; exact hbs_acc i
                · exact (hbs_acc i).inv hgt
                · exact ihP (spec.prec (.inl d)) (hsP ▸ hp) (.const d) rfl (fun _ _ h => by cases h)
            | app g ts ihg =>
                unfold lt lpoGroundGt at ht
                rcases ht with ⟨i, heqi | hgt⟩ | ⟨hp, hall⟩ | ⟨rfl, hlex, hall⟩
                · rw [← heqi]; exact hbs_acc i
                · exact (hbs_acc i).inv hgt
                · exact ihP (spec.prec (.inr g)) (hsP ▸ hp) (.app g ts) rfl
                    (fun _ _ h => by cases h; exact fun j => ihg j (hall j))
                · exact ih_bs ts (fun j => ihg j (hall j)) hlex
  refine ⟨fun t => ?_⟩
  induction t with
  | const c => exact hbuild (spec.prec (.inl c)) (.const c) rfl (fun _ _ h => by cases h)
  | app f as ih => exact hbuild (spec.prec (.inr f)) (.app f as) rfl (fun _ _ h => by cases h; exact ih)

/-- Admissible LPO induces a `TotalGroundOrder σ` directly usable in `OrderedTRSModel`. -/
def LPOSpec.toTotalGroundOrder (spec : LPOSpec σ) : TotalGroundOrder σ where
  lt u v := lpoGroundGt spec v u
  wf := lpoGroundGt_wf spec
  irrefl := lpoGroundGt_irrefl spec
  trans h1 h2 := lpoGroundGt_trans spec h2 h1
  trich a b := by
    rcases lpoGroundGt_trich spec a b with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  ctx_mono c _ _ h := lpoGroundGt_ctx_mono spec c h

/-- Open-term LPO `lpoGt spec s t`. -/
def lpoGt (spec : LPOSpec σ) : Term σ → Term σ → Prop
  | .var _, _ => False
  | .const _, .var _ => False
  | .app _ ss, .var y => ∃ i, ss i = .var y ∨ lpoGt spec (ss i) (.var y)
  | .const c, .const d => spec.prec (.inl d) < spec.prec (.inl c)
  | .const c, .app g ts =>
      spec.prec (.inr g) < spec.prec (.inl c) ∧ ∀ j, lpoGt spec (.const c) (ts j)
  | .app f ss, .const d =>
      (∃ i, ss i = .const d ∨ lpoGt spec (ss i) (.const d)) ∨
      spec.prec (.inl d) < spec.prec (.inr f)
  | .app f ss, .app g ts =>
      (∃ i, ss i = .app g ts ∨ lpoGt spec (ss i) (.app g ts)) ∨
      (spec.prec (.inr g) < spec.prec (.inr f) ∧ ∀ j, lpoGt spec (.app f ss) (ts j)) ∨
      (∃ h : f = g,
        (∃ i : Fin (σ.functionArity f),
          (∀ k : Fin (σ.functionArity f), k < i → ss k = (h ▸ ts) k) ∧
          lpoGt spec (ss i) ((h ▸ ts) i)) ∧
        ∀ j, lpoGt spec (.app f ss) (ts j))
termination_by s t => (s.size, t.size)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ (termSize_arg_lt _ _ _)
    | exact Prod.Lex.left _ _ (termSize_arg_lt _ _ _)

/-- **Ground substitution stability of open LPO**: `lpoGt spec s t → lpoGroundGt spec (γ s) (γ t)`. -/
theorem lpoGt_ground_subst (spec : LPOSpec σ) {s t : Term σ}
    (h : lpoGt spec s t) (γ : Grounding σ) :
    lpoGroundGt spec (γ.groundTerm s) (γ.groundTerm t) := by
  suffices hmain : ∀ N : ℕ, ∀ s t : Term σ, s.size + t.size ≤ N →
      lpoGt spec s t → lpoGroundGt spec (γ.groundTerm s) (γ.groundTerm t) by
    exact hmain _ s t le_rfl h
  intro N
  induction N with
  | zero => intro s _ hN _; have := Term.size_pos s; omega
  | succ n ih =>
      intro s t hN h
      cases s with
      | var _ => unfold lpoGt at h; exact False.elim h
      | const c =>
          cases t with
          | var _ => unfold lpoGt at h; exact False.elim h
          | const d =>
              unfold lpoGt at h; unfold lpoGroundGt; exact h
          | app g ts =>
              unfold lpoGt at h; unfold lpoGroundGt
              refine ⟨h.1, fun j => ?_⟩
              have hlt := termSize_arg_lt g ts j
              exact ih (.const c) (ts j) (by omega) (h.2 j)
      | app f ss =>
          have hsub : ∀ i, (ss i = t ∨ lpoGt spec (ss i) t) →
              lpoGroundGt spec (γ.groundTerm (.app f ss)) (γ.groundTerm t) := by
            intro i hi
            have hlt := termSize_arg_lt f ss i
            rcases hi with rfl | hgt
            · exact lpoGroundGt_subterm spec f (fun k => γ.groundTerm (ss k)) i
            · exact lpoGroundGt_trans spec
                (lpoGroundGt_subterm spec f (fun k => γ.groundTerm (ss k)) i)
                (ih (ss i) t (by omega) hgt)
          cases t with
          | var y =>
              unfold lpoGt at h
              obtain ⟨i, hi⟩ := h
              exact hsub i hi
          | const d =>
              unfold lpoGt at h
              rcases h with ⟨i, hi⟩ | hp
              · exact hsub i hi
              · unfold lpoGroundGt; exact Or.inr hp
          | app g ts =>
              unfold lpoGt at h
              have hall_lift : (∀ j, lpoGt spec (.app f ss) (ts j)) →
                  ∀ j, lpoGroundGt spec (γ.groundTerm (.app f ss)) (γ.groundTerm (ts j)) := fun hall j => by
                have hlt := termSize_arg_lt g ts j
                exact ih (.app f ss) (ts j) (by omega) (hall j)
              rcases h with ⟨i, hi⟩ | ⟨hp, hall⟩ | ⟨rfl, ⟨i, hi_eq, hi_gt⟩, hall⟩
              · exact hsub i hi
              · unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hp, hall_lift hall⟩)
              · have hlt1 := termSize_arg_lt f ss i
                have hlt2 := termSize_arg_lt f ts i
                unfold lpoGroundGt
                refine Or.inr (Or.inr ⟨rfl, ⟨i, fun k hk => ?_, ih (ss i) (ts i) (by omega) hi_gt⟩, hall_lift hall⟩)
                simp only [hi_eq k hk]

/-! ## Part 3: Unified `ReductionOrder` and Sound Order Closures (Generic, KBO, AND LPO!) -/

/-- Unified interface for a ground-total simplification order with substitution-stable open lifting. -/
structure ReductionOrder (σ : LPSignature.{u, u, v, u}) where
  gt : Term σ → Term σ → Prop
  groundOrder : TotalGroundOrder σ
  gt_subst : ∀ {s t : Term σ}, gt s t → ∀ γ : Grounding σ,
    groundOrder.lt (γ.groundTerm t) (γ.groundTerm s)
  subterm_gt : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ)
    (i : Fin (σ.functionArity f)), groundOrder.lt (args i) (.app f args)

/-- Package an admissible KBO as a `ReductionOrder σ`. -/
def KBOSpec.toReductionOrder [DecidableEq σ.vars] (spec : KBOSpec σ) : ReductionOrder σ where
  gt := kboGt spec
  groundOrder := spec.toTotalGroundOrder
  gt_subst h γ := kboGt_ground_subst spec h γ
  subterm_gt f args i := kboGroundGt_subterm spec f args i

/-- Package an admissible LPO as a `ReductionOrder σ`. -/
def LPOSpec.toReductionOrder (spec : LPOSpec σ) : ReductionOrder σ where
  gt := lpoGt spec
  groundOrder := spec.toTotalGroundOrder
  gt_subst h γ := lpoGt_ground_subst spec h γ
  subterm_gt f args i := lpoGroundGt_subterm spec f args i

/-- Ground satisfaction of symbolic equality constraints `eqC` and strict order constraints `gtC`. -/
def SatisfiesConstraints (O : ReductionOrder σ)
    (eqC gtC : List (Term σ × Term σ)) (γ : Grounding σ) : Prop :=
  (∀ p ∈ eqC, γ.groundTerm p.1 = γ.groundTerm p.2) ∧
  (∀ p ∈ gtC, O.groundOrder.lt (γ.groundTerm p.2) (γ.groundTerm p.1))

/-- Equational congruence closure of `eqC` on open terms. -/
inductive EqClosure (eqC : List (Term σ × Term σ)) : Term σ → Term σ → Prop where
  | refl (t : Term σ) : EqClosure eqC t t
  | base {s t : Term σ} : (s, t) ∈ eqC → EqClosure eqC s t
  | symm {s t : Term σ} : EqClosure eqC s t → EqClosure eqC t s
  | trans {s u t : Term σ} : EqClosure eqC s u → EqClosure eqC u t → EqClosure eqC s t
  | app (f : σ.functionSymbols) {ss ts : Fin (σ.functionArity f) → Term σ} :
      (∀ i, EqClosure eqC (ss i) (ts i)) → EqClosure eqC (.app f ss) (.app f ts)

theorem EqClosure.sound {O : ReductionOrder σ} {eqC gtC : List (Term σ × Term σ)}
    {γ : Grounding σ} (hγ : SatisfiesConstraints O eqC gtC γ)
    {s t : Term σ} (h : EqClosure eqC s t) :
    γ.groundTerm s = γ.groundTerm t := by
  induction h with
  | refl _ => rfl
  | base hmem => exact hγ.1 _ hmem
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | app f _ ih => exact congrArg (GroundTerm.app f) (funext ih)

/-- **KBO Order Closure** over `(eqC, gtC)`. -/
inductive KBOClosure [DecidableEq σ.vars] (spec : KBOSpec σ)
    (eqC gtC : List (Term σ × Term σ)) : Term σ → Term σ → Prop where
  | base {s t : Term σ} : (s, t) ∈ gtC → KBOClosure spec eqC gtC s t
  | order {s t : Term σ} : kboGt spec s t → KBOClosure spec eqC gtC s t
  | trans {s u t : Term σ} :
      KBOClosure spec eqC gtC s u → KBOClosure spec eqC gtC u t → KBOClosure spec eqC gtC s t
  | eqL {s s' t : Term σ} :
      EqClosure eqC s s' → KBOClosure spec eqC gtC s' t → KBOClosure spec eqC gtC s t
  | eqR {s t t' : Term σ} :
      EqClosure eqC t t' → KBOClosure spec eqC gtC s t' → KBOClosure spec eqC gtC s t
  | ctx (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) :
      KBOClosure spec eqC gtC (ss pos) (ts pos) →
      (∀ j, j ≠ pos → EqClosure eqC (ss j) (ts j)) →
      KBOClosure spec eqC gtC (.app f ss) (.app f ts)
  | subterm_eq (f : σ.functionSymbols) (ss : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) {t : Term σ} :
      EqClosure eqC (ss pos) t → KBOClosure spec eqC gtC (.app f ss) t
  | subterm_gt (f : σ.functionSymbols) (ss : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) {t : Term σ} :
      KBOClosure spec eqC gtC (ss pos) t → KBOClosure spec eqC gtC (.app f ss) t
  | kbo_head_app (f g : σ.functionSymbols)
      (ss : Fin (σ.functionArity f) → Term σ) (ts : Fin (σ.functionArity g) → Term σ) :
      spec.termWeight (.app f ss) = spec.termWeight (.app g ts) →
      (∀ x, varCount x (.app f ss) = varCount x (.app g ts)) →
      spec.prec (.inr g) < spec.prec (.inr f) →
      KBOClosure spec eqC gtC (.app f ss) (.app g ts)
  | kbo_lex (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) :
      spec.termWeight (.app f ss) = spec.termWeight (.app f ts) →
      (∀ x, varCount x (.app f ss) = varCount x (.app f ts)) →
      (∀ k : Fin (σ.functionArity f), k < pos → EqClosure eqC (ss k) (ts k)) →
      KBOClosure spec eqC gtC (ss pos) (ts pos) →
      KBOClosure spec eqC gtC (.app f ss) (.app f ts)

/-- Soundness of `KBOClosure`: every derivable inequality holds under all constraint-satisfying groundings! -/
theorem KBOClosure.sound [DecidableEq σ.vars] {spec : KBOSpec σ}
    {eqC gtC : List (Term σ × Term σ)} {γ : Grounding σ}
    (hγ : SatisfiesConstraints spec.toReductionOrder eqC gtC γ)
    {s t : Term σ} (h : KBOClosure spec eqC gtC s t) :
    kboGroundGt spec (γ.groundTerm s) (γ.groundTerm t) := by
  induction h with
  | base hmem => exact hγ.2 _ hmem
  | order hgt => exact kboGt_ground_subst spec hgt γ
  | trans _ _ ih1 ih2 => exact kboGroundGt_trans spec ih1 ih2
  | eqL heq _ ih => rw [EqClosure.sound hγ heq]; exact ih
  | eqR heq _ ih => rw [EqClosure.sound hγ heq]; exact ih
  | ctx f ss ts pos _ hother ih =>
      have hupd : (fun i => γ.groundTerm (ss i)) =
          Function.update (fun i => γ.groundTerm (ts i)) pos (γ.groundTerm (ss pos)) := by
        funext i
        by_cases hi : i = pos
        · subst hi; simp
        · simp [Function.update_of_ne hi, EqClosure.sound hγ (hother i hi)]
      simp only [Grounding.groundTerm]
      rw [hupd]
      exact kboGroundGt_app_update spec f (fun i => γ.groundTerm (ts i)) pos ih rfl
  | subterm_eq f ss pos heq =>
      rw [← EqClosure.sound hγ heq]
      exact kboGroundGt_subterm spec f (fun i => γ.groundTerm (ss i)) pos
  | subterm_gt f ss pos _ ih =>
      exact kboGroundGt_trans spec (kboGroundGt_subterm spec f (fun i => γ.groundTerm (ss i)) pos) ih
  | kbo_head_app f g ss ts hw hvc hprec =>
      let hvs := termVarFinset (.app f ss) ∪ termVarFinset (.app g ts)
      have hws := spec.groundWeight_groundTerm γ (.app f ss) hvs
        (fun _ hx => Finset.mem_union_left _ (varOccurs_mem_termVarFinset hx))
      have hwt := spec.groundWeight_groundTerm γ (.app g ts) hvs
        (fun _ hx => Finset.mem_union_right _ (varOccurs_mem_termVarFinset hx))
      have hsum1 : ∑ x ∈ hvs, varCount x (.app f ss) * spec.w0 =
          ∑ x ∈ hvs, varCount x (.app g ts) * spec.w0 :=
        Finset.sum_congr rfl fun x _ => by rw [hvc x]
      have hsum2 : ∑ x ∈ hvs, varCount x (.app f ss) * spec.groundWeight (γ x) =
          ∑ x ∈ hvs, varCount x (.app g ts) * spec.groundWeight (γ x) :=
        Finset.sum_congr rfl fun x _ => by rw [hvc x]
      have hweq : spec.groundWeight (γ.groundTerm (.app g ts)) =
          spec.groundWeight (γ.groundTerm (.app f ss)) := by omega
      unfold kboGroundGt
      exact Or.inr ⟨hweq, Or.inl hprec⟩
  | kbo_lex f ss ts pos hw hvc hpre _ ih =>
      let hvs := termVarFinset (.app f ss) ∪ termVarFinset (.app f ts)
      have hws := spec.groundWeight_groundTerm γ (.app f ss) hvs
        (fun _ hx => Finset.mem_union_left _ (varOccurs_mem_termVarFinset hx))
      have hwt := spec.groundWeight_groundTerm γ (.app f ts) hvs
        (fun _ hx => Finset.mem_union_right _ (varOccurs_mem_termVarFinset hx))
      have hsum1 : ∑ x ∈ hvs, varCount x (.app f ss) * spec.w0 =
          ∑ x ∈ hvs, varCount x (.app f ts) * spec.w0 :=
        Finset.sum_congr rfl fun x _ => by rw [hvc x]
      have hsum2 : ∑ x ∈ hvs, varCount x (.app f ss) * spec.groundWeight (γ x) =
          ∑ x ∈ hvs, varCount x (.app f ts) * spec.groundWeight (γ x) :=
        Finset.sum_congr rfl fun x _ => by rw [hvc x]
      have hweq : spec.groundWeight (γ.groundTerm (.app f ts)) =
          spec.groundWeight (γ.groundTerm (.app f ss)) := by omega
      unfold kboGroundGt
      refine Or.inr ⟨hweq, Or.inr ⟨rfl, pos, fun k hk => EqClosure.sound hγ (hpre k hk), ih⟩⟩

/-- **LPO Order Closure** over `(eqC, gtC)` — solves the LPO closure obligation from
    Sternagel & Winkler (CADE-27, §6). -/
inductive LPOClosure (spec : LPOSpec σ)
    (eqC gtC : List (Term σ × Term σ)) : Term σ → Term σ → Prop where
  | base {s t : Term σ} : (s, t) ∈ gtC → LPOClosure spec eqC gtC s t
  | order {s t : Term σ} : lpoGt spec s t → LPOClosure spec eqC gtC s t
  | trans {s u t : Term σ} :
      LPOClosure spec eqC gtC s u → LPOClosure spec eqC gtC u t → LPOClosure spec eqC gtC s t
  | eqL {s s' t : Term σ} :
      EqClosure eqC s s' → LPOClosure spec eqC gtC s' t → LPOClosure spec eqC gtC s t
  | eqR {s t t' : Term σ} :
      EqClosure eqC t t' → LPOClosure spec eqC gtC s t' → LPOClosure spec eqC gtC s t
  | ctx (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) :
      LPOClosure spec eqC gtC (ss pos) (ts pos) →
      (∀ j, j ≠ pos → EqClosure eqC (ss j) (ts j)) →
      LPOClosure spec eqC gtC (.app f ss) (.app f ts)
  | subterm_eq (f : σ.functionSymbols) (ss : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) {t : Term σ} :
      EqClosure eqC (ss pos) t → LPOClosure spec eqC gtC (.app f ss) t
  | subterm_gt (f : σ.functionSymbols) (ss : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) {t : Term σ} :
      LPOClosure spec eqC gtC (ss pos) t → LPOClosure spec eqC gtC (.app f ss) t
  | lpo_prec_app (f g : σ.functionSymbols)
      (ss : Fin (σ.functionArity f) → Term σ) (ts : Fin (σ.functionArity g) → Term σ) :
      spec.prec (.inr g) < spec.prec (.inr f) →
      (∀ j, LPOClosure spec eqC gtC (.app f ss) (ts j)) →
      LPOClosure spec eqC gtC (.app f ss) (.app g ts)
  | lpo_lex (f : σ.functionSymbols) (ss ts : Fin (σ.functionArity f) → Term σ)
      (pos : Fin (σ.functionArity f)) :
      (∀ k : Fin (σ.functionArity f), k < pos → EqClosure eqC (ss k) (ts k)) →
      LPOClosure spec eqC gtC (ss pos) (ts pos) →
      (∀ j : Fin (σ.functionArity f), LPOClosure spec eqC gtC (.app f ss) (ts j)) →
      LPOClosure spec eqC gtC (.app f ss) (.app f ts)

/-- Soundness of `LPOClosure`: every derivable inequality holds under all constraint-satisfying groundings! -/
theorem LPOClosure.sound {spec : LPOSpec σ}
    {eqC gtC : List (Term σ × Term σ)} {γ : Grounding σ}
    (hγ : SatisfiesConstraints spec.toReductionOrder eqC gtC γ)
    {s t : Term σ} (h : LPOClosure spec eqC gtC s t) :
    lpoGroundGt spec (γ.groundTerm s) (γ.groundTerm t) := by
  induction h with
  | base hmem => exact hγ.2 _ hmem
  | order hgt => exact lpoGt_ground_subst spec hgt γ
  | trans _ _ ih1 ih2 => exact lpoGroundGt_trans spec ih1 ih2
  | eqL heq _ ih => rw [EqClosure.sound hγ heq]; exact ih
  | eqR heq _ ih => rw [EqClosure.sound hγ heq]; exact ih
  | ctx f ss ts pos _ hother ih =>
      have hupd : (fun i => γ.groundTerm (ss i)) =
          Function.update (fun i => γ.groundTerm (ts i)) pos (γ.groundTerm (ss pos)) := by
        funext i
        by_cases hi : i = pos
        · subst hi; simp
        · simp [Function.update_of_ne hi, EqClosure.sound hγ (hother i hi)]
      simp only [Grounding.groundTerm]
      rw [hupd]
      exact lpoGroundGt_app_update spec f (fun i => γ.groundTerm (ts i)) pos ih rfl
  | subterm_eq f ss pos heq =>
      rw [← EqClosure.sound hγ heq]
      exact lpoGroundGt_subterm spec f (fun i => γ.groundTerm (ss i)) pos
  | subterm_gt f ss pos _ ih =>
      exact lpoGroundGt_trans spec (lpoGroundGt_subterm spec f (fun i => γ.groundTerm (ss i)) pos) ih
  | lpo_prec_app f g ss ts hprec _ ih =>
      unfold lpoGroundGt; exact Or.inr (Or.inl ⟨hprec, ih⟩)
  | lpo_lex f ss ts pos hpre _ _ ihpos ihall =>
      unfold lpoGroundGt
      exact Or.inr (Or.inr ⟨rfl, ⟨pos, fun k hk => EqClosure.sound hγ (hpre k hk), ihpos⟩, ihall⟩)

end Mettapedia.Logic.SaturatedModels.TermOrders
