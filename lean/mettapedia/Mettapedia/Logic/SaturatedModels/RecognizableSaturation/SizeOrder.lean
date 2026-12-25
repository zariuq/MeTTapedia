module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.AnswerPrimrec

/-!
# An order with finitely many smaller terms, given by a program

`sizeOrder` compares clocked ground terms by their number of symbols, and terms of one size by their
number (`ClockedCoding`). It is a linear, well-founded simplification order (`sizeOrder_wf`,
`sizeOrder_simplification`), like a Knuth–Bendix order with all weights `1`; below each term there
are finitely many terms, listed in increasing order by a primitive recursive function
(`belowSize`). So the hypotheses of `no_saturation_effective` are met (`no_saturation_by_size`):
with this order, no finite clause set whose data instances imply the clocked theory of the
universal machine has saturated data instances without the empty clause, for any primitive
recursive selection.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## Size -/

/-- The number of symbols of a term. -/
def tsize : T → ℕ
  | .const _ => 1
  | .app _ args => 1 + ∑ i, tsize (args i)

theorem tsize_pos (t : T) : 0 < tsize t := by cases t <;> simp [tsize]

theorem tsize_arg_lt (f : Fn) (args : Fin (arity f) → T) (i : Fin (arity f)) :
    tsize (args i) < tsize (.app f args) := by
  show tsize (args i) < 1 + ∑ j, tsize (args j)
  have := Finset.single_le_sum (f := fun j => tsize (args j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem tsize_update (f : Fn) (args : Fin (arity f) → T) (i : Fin (arity f)) (a : T) :
    tsize (.app f (Function.update args i a)) + tsize (args i) = tsize (.app f args) + tsize a := by
  show (1 + ∑ j, tsize (Function.update args i a j)) + tsize (args i) = (1 + ∑ j, tsize (args j)) + tsize a
  have h1 : (fun j => tsize (Function.update args i a j)) = Function.update (fun j => tsize (args j)) i (tsize a) := by
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [Function.update_of_ne e]
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

/-! ## Size on numbers -/

def sizeN (n : ℕ) : ℕ :=
  if h : n < 5 then 1
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      1 + sizeN (Nat.unpair ((n - 5) / 5)).1 + sizeN (Nat.unpair ((n - 5) / 5)).2
    else 1 + sizeN ((n - 5) / 5)
termination_by n

theorem sizeN_eq (n : ℕ) : sizeN n = if n < 5 then 1
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      1 + sizeN (Nat.unpair ((n - 5) / 5)).1 + sizeN (Nat.unpair ((n - 5) / 5)).2
    else 1 + sizeN ((n - 5) / 5) := by
  rw [sizeN]
  by_cases h : n < 5 <;> simp [h]

theorem sizeN_code (t : T) : sizeN (code t) = tsize t := by
  induction t with
  | const c => rw [sizeN_eq]; simp [code, conIndex_lt c, tsize]
  | app f args ih =>
    cases f with
    | p =>
      show sizeN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      rw [sizeN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, true_or]
      simp [tsize, Fin.sum_univ_two]; omega
    | step =>
      show sizeN (5 + 5 * code (args 0) + 1) = _
      rw [sizeN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [tsize]
    | run =>
      show sizeN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      rw [sizeN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, or_true]
      simp [tsize, Fin.sum_univ_two]; omega
    | s =>
      show sizeN (5 + 5 * code (args 0) + 3) = _
      rw [sizeN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [tsize]
    | sep =>
      show sizeN (5 + 5 * code (args 0) + 4) = _
      rw [sizeN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [tsize]

def sizeStep (L : List ℕ) : ℕ :=
  if L.length < 5 then 1
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    1 + L.getD (Nat.unpair ((L.length - 5) / 5)).1 0 + L.getD (Nat.unpair ((L.length - 5) / 5)).2 0
  else 1 + L.getD ((L.length - 5) / 5) 0

theorem primrec_sizeStep : Primrec sizeStep := by
  have hn : Primrec fun L : List ℕ => L.length := Primrec.list_length
  have hq : Primrec fun L : List ℕ => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List ℕ => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).1 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).2 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List ℕ => L.getD ((L.length - 5) / 5) 0 :=
    (Primrec.list_getD 0).comp Primrec.id hq
  unfold sizeStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) (Primrec.const 1) ?_
  exact Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) g1) g2) (Primrec.nat_add.comp (Primrec.const 1) g3)

theorem primrec_sizeN : Primrec sizeN := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => sizeN n := by
    refine Primrec.nat_strong_rec (fun _ n => sizeN n) (g := fun _ L => some (sizeStep L))
      (Primrec.option_some.comp (primrec_sizeStep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [sizeN_eq n]
    unfold sizeStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrec_tsize : Primrec tsize :=
  (primrec_sizeN.comp primrec_code).of_eq sizeN_code

/-! ## The order -/

/-- Size first, then number. -/
def sizeKey (t : T) : ℕ ×ₗ ℕ := toLex (tsize t, code t)

theorem sizeKey_injective : Function.Injective sizeKey := by
  intro a b h
  have := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) h
  simp only [sizeKey, ofLex_toLex] at this
  exact termEquiv.injective this

/-- **The order by size, then number.** -/
abbrev sizeOrder : LinearOrder T := LinearOrder.lift' sizeKey sizeKey_injective

attribute [local instance 1100] sizeOrder

theorem size_lt_iff {a b : T} : a < b ↔ tsize a < tsize b ∨ (tsize a = tsize b ∧ code a < code b) := by
  show sizeKey a < sizeKey b ↔ _
  rw [Prod.Lex.lt_iff]
  rfl

theorem size_le_of_le {a b : T} (h : a ≤ b) : tsize a ≤ tsize b := by
  rcases h.lt_or_eq with h | rfl
  · rcases size_lt_iff.mp h with h | ⟨h, -⟩ <;> omega
  · exact le_rfl

theorem sizeOrder_wf : WellFoundedLT T := by
  constructor
  exact (InvImage.wf sizeKey wellFounded_lt).apply

theorem code_update_lt (f : Fn) (args : Fin (arity f) → T) (i : Fin (arity f)) (a : T)
    (h : code a < code (args i)) : code (.app f (Function.update args i a)) < code (.app f args) := by
  cases f with
  | p =>
    show 5 + 5 * Nat.pair (code (Function.update args i a 0)) (code (Function.update args i a 1)) + 0 <
      5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      have := Nat.pair_lt_pair_left (code (args 1)) h
      omega
    · rw [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      have := Nat.pair_lt_pair_right (code (args 0)) h
      omega
  | step =>
    show 5 + 5 * code (Function.update args i a 0) + 1 < 5 + 5 * code (args 0) + 1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Function.update_self]
    omega
  | run =>
    show 5 + 5 * Nat.pair (code (Function.update args i a 0)) (code (Function.update args i a 1)) + 2 <
      5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      have := Nat.pair_lt_pair_left (code (args 1)) h
      omega
    · rw [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      have := Nat.pair_lt_pair_right (code (args 0)) h
      omega
  | s =>
    show 5 + 5 * code (Function.update args i a 0) + 3 < 5 + 5 * code (args 0) + 3
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Function.update_self]
    omega
  | sep =>
    show 5 + 5 * code (Function.update args i a 0) + 4 < 5 + 5 * code (args 0) + 4
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Function.update_self]
    omega

theorem sizeOrder_simplification : GroundSimplification sig where
  monotone f args i a h := by
    have hu := tsize_update f args i a
    rcases size_lt_iff.mp h with h | ⟨h, hc⟩
    · exact size_lt_iff.mpr (Or.inl (by omega))
    · exact size_lt_iff.mpr (Or.inr ⟨by omega, code_update_lt f args i a hc⟩)
  subterm f args i := size_lt_iff.mpr (Or.inl (tsize_arg_lt f args i))

attribute [local instance] sizeOrder_wf sizeOrder_simplification

/-! ## Finitely many smaller terms, listed -/

/-- A bound for the numbers of the terms with at most `n` symbols. -/
def bound : ℕ → ℕ
  | 0 => 0
  | n + 1 => 5 + 5 * Nat.pair (bound n) (bound n) + 4

theorem bound_le_succ (n : ℕ) : bound n ≤ bound (n + 1) := by
  show bound n ≤ 5 + 5 * Nat.pair (bound n) (bound n) + 4
  have := Nat.left_le_pair (bound n) (bound n)
  omega

theorem bound_mono : Monotone bound := monotone_nat_of_le_succ bound_le_succ

theorem pair_le_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a' b := by
    rcases ha.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_left b h).le
    · exact le_rfl
  have h2 : Nat.pair a' b ≤ Nat.pair a' b' := by
    rcases hb.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_right a' h).le
    · exact le_rfl
  exact h1.trans h2

/-- **Numbers grow with size**: the number of a term is at most the bound of its size. -/
theorem code_le_bound (t : T) : code t ≤ bound (tsize t) := by
  induction t with
  | const c =>
    show conIndex c ≤ bound 1
    have := conIndex_lt c
    show conIndex c ≤ 5 + 5 * Nat.pair 0 0 + 4
    omega
  | app f args ih =>
    cases f with
    | p | run =>
      have e : tsize (.app _ args) = tsize (args 0) + tsize (args 1) + 1 := by
        simp only [tsize, Fin.sum_univ_two]; omega
      rw [e]
      have h0 : code (args 0) ≤ bound (tsize (args 0) + tsize (args 1)) :=
        (ih 0).trans (bound_mono (by omega))
      have h1 : code (args 1) ≤ bound (tsize (args 0) + tsize (args 1)) :=
        (ih 1).trans (bound_mono (by omega))
      have hp := pair_le_pair h0 h1
      first
        | show 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 ≤
            5 + 5 * Nat.pair (bound (tsize (args 0) + tsize (args 1))) (bound (tsize (args 0) + tsize (args 1))) + 4
          omega
        | show 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 ≤
            5 + 5 * Nat.pair (bound (tsize (args 0) + tsize (args 1))) (bound (tsize (args 0) + tsize (args 1))) + 4
          omega
    | step | s | sep =>
      have e : tsize (.app _ args) = tsize (args 0) + 1 := by
        simp only [tsize, Fin.sum_univ_one]; omega
      rw [e]
      have hp := Nat.left_le_pair (bound (tsize (args 0))) (bound (tsize (args 0)))
      have h0 := ih 0
      first
        | show 5 + 5 * code (args 0) + 1 ≤ 5 + 5 * Nat.pair (bound (tsize (args 0))) (bound (tsize (args 0))) + 4
          omega
        | show 5 + 5 * code (args 0) + 3 ≤ 5 + 5 * Nat.pair (bound (tsize (args 0))) (bound (tsize (args 0))) + 4
          omega
        | show 5 + 5 * code (args 0) + 4 ≤ 5 + 5 * Nat.pair (bound (tsize (args 0))) (bound (tsize (args 0))) + 4
          omega

/-- The terms at or below `m`, by size and then number. -/
def belowSize (m : T) : List T :=
  (List.range (tsize m + 1)).flatMap fun n => (List.range (bound n + 1)).filterMap fun c =>
    if tsize (decode c) = n ∧ decode c ≤ m then some (decode c) else none

theorem mem_belowSize (m u : T) : u ∈ belowSize m ↔ u ≤ m := by
  unfold belowSize
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨n, -, c, -, h⟩
    split at h
    · next cond => cases h; exact cond.2
    · cases h
  · intro h
    refine ⟨tsize u, by have := size_le_of_le h; omega, code u, by have := code_le_bound u; omega, ?_⟩
    rw [decode_code]
    simp [h]

theorem belowSize_sorted (m : T) : (belowSize m).Pairwise (· < ·) := by
  unfold belowSize
  rw [List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, ?_⟩
  · refine List.Pairwise.filterMap _ (fun c c' lt x hx y hy => ?_) List.pairwise_lt_range
    split at hx
    · next hc =>
      split at hy
      · next hc' =>
        cases hx; cases hy
        exact size_lt_iff.mpr (Or.inr ⟨hc.1.trans hc'.1.symm, by rw [code_decode, code_decode]; exact lt⟩)
      · cases hy
    · cases hx
  · refine List.pairwise_lt_range.imp fun {n n'} lt x hx y hy => ?_
    obtain ⟨c, -, hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨c', -, hy⟩ := List.mem_filterMap.mp hy
    split at hx
    · next hc =>
      split at hy
      · next hc' =>
        cases hx; cases hy
        exact size_lt_iff.mpr (Or.inl (by rw [hc.1, hc'.1]; exact lt))
      · cases hy
    · cases hx

/-! ## Primitive recursion -/

theorem bound_eq_iterate (n : ℕ) : bound n = (fun x => 5 + 5 * Nat.pair x x + 4)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem primrec_bound : Primrec bound := by
  have : Primrec fun n : ℕ => (fun x => 5 + 5 * Nat.pair x x + 4)^[n] 0 :=
    Primrec.nat_iterate Primrec.id (Primrec.const 0) (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec₂.natPair.comp Primrec.snd Primrec.snd))) (Primrec.const 4)).to₂
  exact this.of_eq fun n => (bound_eq_iterate n).symm

theorem primrecRel_sizeLt : PrimrecRel fun a b : T => a < b := by
  have hs1 : Primrec fun p : T × T => tsize p.1 := primrec_tsize.comp Primrec.fst
  have hs2 : Primrec fun p : T × T => tsize p.2 := primrec_tsize.comp Primrec.snd
  have hc1 : Primrec fun p : T × T => code p.1 := primrec_code.comp Primrec.fst
  have hc2 : Primrec fun p : T × T => code p.2 := primrec_code.comp Primrec.snd
  exact (PrimrecPred.or (Primrec.nat_lt.comp hs1 hs2)
    (PrimrecPred.and (Primrec.eq.comp hs1 hs2) (Primrec.nat_lt.comp hc1 hc2))).of_eq fun p => size_lt_iff.symm

theorem primrec_belowSize : Primrec belowSize := by
  unfold belowSize
  have hle := primrecRel_le primrecRel_sizeLt
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_tsize)) ?_
  have hb : Primrec fun p : T × ℕ => List.range (bound p.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (primrec_bound.comp Primrec.snd))
  have hd : Primrec fun p : (T × ℕ) × ℕ => decode p.2 := primrec_decode.comp Primrec.snd
  have hn : Primrec fun p : (T × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hm : Primrec fun p : (T × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hg : Primrec₂ fun (p : T × ℕ) (c : ℕ) =>
      if tsize (decode c) = p.2 ∧ decode c ≤ p.1 then some (decode c) else none :=
    (Primrec.ite (PrimrecPred.and (Primrec.eq.comp (primrec_tsize.comp hd) hn) (PrimrecRel.comp hle hd hm))
      (Primrec.option_some.comp hd) (Primrec.const none)).to₂
  have inner : Primrec fun p : T × ℕ => (List.range (bound p.2 + 1)).filterMap fun c =>
      if tsize (decode c) = p.2 ∧ decode c ≤ p.1 then some (decode c) else none :=
    Primrec.listFilterMap hb hg
  exact inner.to₂

/-! ## The consequence -/

/-- **With the order by size, the universal machine has no saturated set.** For every primitive
recursive selection and every finite clause set whose data instances imply the clocked theory of the
universal machine, those instances are not saturated, or contain the empty clause. -/
theorem no_saturation_by_size (S : Selection T) {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation_effective primrecRel_sizeLt belowSize_sorted mem_belowSize primrec_belowSize S hsel hselp F hF

/-- The same without selection: the purely ordered calculus does not finish either. -/
theorem no_saturation_by_size_unselected (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated (Selection.none T) (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation_by_size (Selection.none T) (sel := fun _ => true) (fun _ => by simp [Selection.none])
    (Primrec.const true) F hF

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_by_size
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_by_size_unselected
