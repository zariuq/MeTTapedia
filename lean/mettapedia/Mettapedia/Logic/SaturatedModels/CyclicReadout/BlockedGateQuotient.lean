module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Exact 5 / 8 / 11 Behavioural Quotient Theorem for `blockedGateMachine`

This module proves the exact minimal modal behaviour index for the entire infinite binary-tree
carrier `BTree` under the partial, deterministic, single-action transition system
`ruleLTS blockedGateMachine` (no stuttering totalization, no implicit halt observations):

| Visible predicate | Minimal modal behaviour index | Exact realized observation bit-words |
|---|---|---|
| `obsNone` (`fun _ => false`) | **5** | `0`, `00`, `000`, `0000`, `00000` |
| `obsThree` (`three`) | **8** | `0^1..0^5`, `1`, `11`, `111` |
| `obsPlus` (`three ∪ {resetQuery}`) | **11** | the 8 words plus `100`, `0100`, `00100` |

Every theorem covers all arbitrary `t : BTree` (unbounded tree height), proves:
1. Uniform finite depth bound (`blockedGate_no_five_steps`: no 5-step path exists anywhere on `BTree`);
2. Total computable observation-word projection `obsWord P : BTree → List Bool`;
3. Exact bounded morphism onto the finite word-tail LTS (`obsWord_isBoundedMorphism`), preserving
   and reflecting the full modal μ-calculus;
4. Exact minimality (`obsWord_minimal_card`: any finite bounded morphism preserving `P` has at
   least `W.card` states, via distinguishing modal formulas `wordFormula w`);
5. Exact realized word sets and explicit `BTree` witnesses (using the `m2` / `mL 0` hit and miss
   work configurations and the three-tree chain) for 5, 8, and 11;
6. Exact separation of the two 4-step predecessors by `μX.(accept ∨ ◇X)` when switching the
   observer from `three` to `plus`, plus the exact 11 → 8 coarsening map and its failure point.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary
open Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
open Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Section 1: Exact Step Inversion and Uniform Depth Bound ≤ 4 on All `BTree` -/

theorem twoTreeGate_step_iff {g g' : BTree} :
    twoTreeGate.Step g g' ↔
      (g = openingTree ∧ g' = bNum 1) ∨ (g = blockingTree ∧ g' = bNum 2) := by
  constructor
  · rintro ⟨r, hr, θ, hx, hy⟩
    simp only [twoTreeGate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [BPat.ofTree_subst] at hx hy; exact Or.inl ⟨hx, hy⟩
    · rw [BPat.ofTree_subst] at hx hy; exact Or.inr ⟨hx, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(.ofTree openingTree, .ofTree (bNum 1)), by simp [twoTreeGate], fun _ => .leaf,
        (BPat.ofTree_subst _ _).symm, (BPat.ofTree_subst _ _).symm⟩
    · exact ⟨(.ofTree blockingTree, .ofTree (bNum 2)), by simp [twoTreeGate], fun _ => .leaf,
        (BPat.ofTree_subst _ _).symm, (BPat.ofTree_subst _ _).symm⟩

theorem machine_out0_eq_openingTree : machine.out0 = openingTree := rfl

theorem blockedGate_det : blockedGateMachine.Deterministic :=
  System.deterministic_of_check blockedGateMachine_check

private theorem opening_ne_b1 : openingTree ≠ bNum 1 := by decide
private theorem opening_ne_b2 : openingTree ≠ bNum 2 := by decide
private theorem blocking_ne_b1 : blockingTree ≠ bNum 1 := by decide
private theorem blocking_ne_b2 : blockingTree ≠ bNum 2 := by decide
private theorem opening_ne_blocking : openingTree ≠ blockingTree := by decide
private theorem b1_ne_b2 : bNum 1 ≠ bNum 2 := by decide

theorem blockedGate_stuck_bNum (n : ℕ) (z : BTree) : ¬ blockedGateMachine.Step (bNum n) z := by
  intro h
  rcases gateComposite1_step_form h with ⟨g, w, hbox⟩ | ⟨w, hres⟩
  · exact box1_ne_bNum g w n hbox.symm
  · exact reset1_ne_bNum w n hres.symm

theorem blockedGate_stuck_box1_b2 (w z : BTree) :
    ¬ blockedGateMachine.Step (box1 (bNum 2) w) z := by
  intro h
  rcases gateComposite1_step_box1_cases h with
    ⟨g', hgate, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · rcases twoTreeGate_step_iff.mp hgate with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact opening_ne_b2 heq.symm
    · exact blocking_ne_b2 heq.symm
  · exact b1_ne_b2 hb.symm
  · exact b1_ne_b2 hb.symm
  · exact b1_ne_b2 hb.symm

theorem blockedGate_step_box1_blocking (w y : BTree)
    (h : blockedGateMachine.Step (box1 blockingTree w) y) :
    y = box1 (bNum 2) w := by
  rcases gateComposite1_step_box1_cases h with
    ⟨g', hgate, rfl⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · rcases twoTreeGate_step_iff.mp hgate with ⟨heq, _⟩ | ⟨_, rfl⟩
    · exact absurd heq.symm opening_ne_blocking
    · rfl
  · exact absurd hb blocking_ne_b1
  · exact absurd hb blocking_ne_b1
  · exact absurd hb blocking_ne_b1

theorem blockedGate_step_box1_opening (w y : BTree)
    (h : blockedGateMachine.Step (box1 openingTree w) y) :
    y = box1 (bNum 1) w := by
  rcases gateComposite1_step_box1_cases h with
    ⟨g', hgate, rfl⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
  · rcases twoTreeGate_step_iff.mp hgate with ⟨_, rfl⟩ | ⟨heq, _⟩
    · rfl
    · exact absurd heq opening_ne_blocking
  · exact absurd hb opening_ne_b1
  · exact absurd hb opening_ne_b1
  · exact absurd hb opening_ne_b1

theorem blockedGate_step_box1_b1 (w y : BTree)
    (h : blockedGateMachine.Step (box1 (bNum 1) w) y) :
    (∃ w', machine.Step w w' ∧ y = reset1 w') ∨
    (w = openingTree ∧ y = bNum 8) ∨
    (w = machine.out1 ∧ y = bNum 9) := by
  rcases gateComposite1_step_box1_cases h with
    ⟨g', hgate, _⟩ | ⟨_, w', hw, rfl⟩ | ⟨_, hw, rfl⟩ | ⟨_, hw, rfl⟩
  · rcases twoTreeGate_step_iff.mp hgate with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact absurd heq.symm opening_ne_b1
    · exact absurd heq.symm blocking_ne_b1
  · exact Or.inl ⟨w', hw, rfl⟩
  · exact Or.inr (Or.inl ⟨hw, rfl⟩)
  · exact Or.inr (Or.inr ⟨hw, rfl⟩)

/-- Complete case classification of every transition in `blockedGateMachine` across all `BTree`. -/
theorem blockedGate_step_cases {x y : BTree} (h : blockedGateMachine.Step x y) :
    (∃ w, x = box1 openingTree w ∧ y = box1 (bNum 1) w) ∨
    (∃ w, x = box1 blockingTree w ∧ y = box1 (bNum 2) w) ∨
    (∃ w w', x = box1 (bNum 1) w ∧ machine.Step w w' ∧ y = reset1 w') ∨
    (∃ w, x = reset1 w ∧ y = box1 blockingTree w) ∨
    (x = box1 (bNum 1) openingTree ∧ y = bNum 8) ∨
    (x = box1 (bNum 1) machine.out1 ∧ y = bNum 9) := by
  rcases gateComposite1_step_form h with ⟨g, w, rfl⟩ | ⟨w, rfl⟩
  · rcases gateComposite1_step_box1_cases h with
      ⟨g', hgate, rfl⟩ | ⟨rfl, w', hw, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases twoTreeGate_step_iff.mp hgate with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨w, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨w, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, w', rfl, hw, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl, gateComposite1_step_reset1_cases h⟩)))

/-- No tree in `BTree` has a self-loop under `blockedGateMachine`. -/
theorem blockedGate_no_self_loop (t : BTree) : ¬ blockedGateMachine.Step t t := by
  intro h
  rcases blockedGate_step_cases h with
    ⟨w, hx, hy⟩ | ⟨w, hx, hy⟩ | ⟨w, w', hx, _, hy⟩ | ⟨w, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have := hx.symm.trans hy
    simp only [box1, BTree.pair.injEq] at this
    exact opening_ne_b1 this.1.2.2
  · have := hx.symm.trans hy
    simp only [box1, BTree.pair.injEq] at this
    exact blocking_ne_b2 this.1.2.2
  · exact box1_ne_reset1 _ _ _ (hx.symm.trans hy)
  · exact box1_ne_reset1 _ _ _ (hy.symm.trans hx)
  · exact box1_ne_bNum _ _ 8 (hx.symm.trans hy)
  · exact box1_ne_bNum _ _ 9 (hx.symm.trans hy)

/-- Exact computable step characterization via `blockedGateMachine.next`. -/
theorem blockedGate_step_iff_next (x y : BTree) :
    blockedGateMachine.Step x y ↔ blockedGateMachine.next x ≠ x ∧ y = blockedGateMachine.next x := by
  constructor
  · intro h
    have hnx : blockedGateMachine.next x = y := blockedGate_det.next_of_step h
    refine ⟨?_, hnx.symm⟩
    intro heq
    rw [heq] at hnx
    exact blockedGate_no_self_loop x (hnx ▸ h)
  · rintro ⟨hne, rfl⟩
    rcases blockedGateMachine.step_or_stuck x with hstep | hstuck
    · exact hstep
    · exact absurd (System.next_of_stuck hstuck) hne

/-- **Uniform Depth Bound (`≤ 4`) Across All Infinite `BTree`**:
    No binary tree can take 5 consecutive steps in `blockedGateMachine`. -/
theorem blockedGate_no_five_steps {t₀ t₁ t₂ t₃ t₄ t₅ : BTree}
    (h01 : blockedGateMachine.Step t₀ t₁)
    (h12 : blockedGateMachine.Step t₁ t₂)
    (h23 : blockedGateMachine.Step t₂ t₃)
    (h34 : blockedGateMachine.Step t₃ t₄)
    (h45 : blockedGateMachine.Step t₄ t₅) : False := by
  rcases blockedGate_step_cases h01 with
    ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩ | ⟨_, w', _, _, rfl⟩ | ⟨w, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · -- `t₁ = box1 (bNum 1) w`
    rcases blockedGate_step_box1_b1 w t₂ h12 with
      ⟨w', _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · -- `t₂ = reset1 w' → t₃ = box1 blockingTree w' → t₄ = box1 (bNum 2) w'` (stuck)
      have h3 := gateComposite1_step_reset1_cases h23; subst h3
      have h4 := blockedGate_step_box1_blocking w' t₄ h34; subst h4
      exact blockedGate_stuck_box1_b2 w' t₅ h45
    · exact blockedGate_stuck_bNum 8 t₃ h23
    · exact blockedGate_stuck_bNum 9 t₃ h23
  · exact blockedGate_stuck_box1_b2 w t₂ h12
  · have h2 := gateComposite1_step_reset1_cases h12; subst h2
    have h3 := blockedGate_step_box1_blocking w' t₃ h23; subst h3
    exact blockedGate_stuck_box1_b2 w' t₄ h34
  · have h2 := blockedGate_step_box1_blocking w t₂ h12; subst h2
    exact blockedGate_stuck_box1_b2 w t₃ h23
  · exact blockedGate_stuck_bNum 8 t₂ h12
  · exact blockedGate_stuck_bNum 9 t₂ h12

/-- At most 4 steps remain from any tree, so the 4th iterate of `next` is always stuck. -/
theorem blockedGate_stuck_after_four (t : BTree) (z : BTree) :
    ¬ blockedGateMachine.Step (blockedGateMachine.next^[4] t) z := by
  intro hz
  have hstep : ∀ k < 4, blockedGateMachine.Step (blockedGateMachine.next^[k] t)
      (blockedGateMachine.next^[k + 1] t) := by
    intro k hk
    rcases blockedGateMachine.step_or_stuck (blockedGateMachine.next^[k] t) with hs | hst
    · rw [Function.iterate_succ_apply']; exact hs
    · exfalso
      have hfix := System.next_of_stuck hst
      have h4 : blockedGateMachine.next^[4] t = blockedGateMachine.next^[k] t := by
        have : 4 = (4 - k) + k := by omega
        rw [this, Function.iterate_add_apply, System.iterate_fixed hfix]
      rw [h4] at hz
      exact hst z hz
  exact blockedGate_no_five_steps (hstep 0 (by omega)) (hstep 1 (by omega))
    (hstep 2 (by omega)) (hstep 3 (by omega)) hz

/-! ## Section 2: Computable Observation Bit-Word Projection, Bounded Morphism & Minimality -/

/-- Bounded unfolding of the exact truth-bit sequence along the unique deterministic run. -/
def obsWordAux (P : BTree → Bool) : ℕ → BTree → List Bool
  | 0, t => [P t]
  | k + 1, t =>
      let t' := blockedGateMachine.next t
      if t' = t then [P t] else P t :: obsWordAux P k t'

/-- Complete finite observation bit-word of `t : BTree` from `t` through its dead end. -/
def obsWord (P : BTree → Bool) (t : BTree) : List Bool :=
  obsWordAux P 4 t

theorem obsWordAux_stuck (P : BTree → Bool) (k : ℕ) {t : BTree}
    (hst : ∀ y, ¬ blockedGateMachine.Step t y) :
    obsWordAux P k t = [P t] := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [obsWordAux, System.next_of_stuck hst, ↓reduceIte]

theorem obsWordAux_step (P : BTree → Bool) (k : ℕ) {t t' : BTree}
    (hstep : blockedGateMachine.Step t t') :
    obsWordAux P (k + 1) t = P t :: obsWordAux P k t' := by
  obtain ⟨hne, hnx⟩ := (blockedGate_step_iff_next t t').mp hstep
  simp only [obsWordAux, hne, ↓reduceIte, hnx]

/-- If `t` is deadlocked in `blockedGateMachine`, `obsWord P t = [P t]`. -/
theorem obsWord_stuck (P : BTree → Bool) {t : BTree}
    (hst : ∀ y, ¬ blockedGateMachine.Step t y) :
    obsWord P t = [P t] :=
  obsWordAux_stuck P 4 hst

/-- Auxiliary: if no path of length `k + 1` leaves `t`, `obsWordAux P k t = obsWordAux P (k + 1) t`. -/
private theorem obsWordAux_stabilizes (P : BTree → Bool) :
    ∀ (k : ℕ) (t : BTree),
      (∀ z, ¬ blockedGateMachine.Step (blockedGateMachine.next^[k] t) z) →
      obsWordAux P k t = obsWordAux P (k + 1) t
  | 0, t, hst => by
      simp only [Function.iterate_zero, id_eq] at hst
      rw [obsWordAux_stuck P 0 hst, obsWordAux_stuck P 1 hst]
  | k + 1, t, hst => by
      rcases blockedGateMachine.step_or_stuck t with hstep | hst0
      · rw [obsWordAux_step P k hstep, obsWordAux_step P (k + 1) hstep]
        congr 1
        refine obsWordAux_stabilizes P k (blockedGateMachine.next t) ?_
        intro z hz
        rw [← Function.iterate_succ_apply] at hz
        exact hst z hz
      · rw [obsWordAux_stuck P (k + 1) hst0, obsWordAux_stuck P (k + 2) hst0]

/-- **Exact One-Step Recursion of `obsWord`**:
    Whenever `blockedGateMachine.Step t t'`, `obsWord P t = P t :: obsWord P t'`. -/
theorem obsWord_step (P : BTree → Bool) {t t' : BTree}
    (hstep : blockedGateMachine.Step t t') :
    obsWord P t = P t :: obsWord P t' := by
  unfold obsWord
  rw [obsWordAux_step P 3 hstep]
  congr 1
  refine obsWordAux_stabilizes P 3 t' ?_
  intro z hz
  have h4 : blockedGateMachine.next^[3] t' = blockedGateMachine.next^[4] t := by
    have hnx : blockedGateMachine.next t = t' := blockedGate_det.next_of_step hstep
    rw [← hnx, ← Function.iterate_succ_apply]
  rw [h4] at hz
  exact blockedGate_stuck_after_four t z hz

theorem obsWord_head? (P : BTree → Bool) (t : BTree) :
    (obsWord P t).head? = some (P t) := by
  rcases blockedGateMachine.step_or_stuck t with hstep | hst
  · rw [obsWord_step P hstep]; rfl
  · rw [obsWord_stuck P hst]; rfl

theorem obsWord_ne_nil (P : BTree → Bool) (t : BTree) : obsWord P t ≠ [] := by
  intro h; have := obsWord_head? P t; rw [h] at this; cases this

theorem obsWord_length_le_5 (P : BTree → Bool) (t : BTree) : (obsWord P t).length ≤ 5 := by
  have haux : ∀ k x, (obsWordAux P k x).length ≤ k + 1 := by
    intro k; induction k with
    | zero => intro x; simp [obsWordAux]
    | succ k ih =>
        intro x; simp only [obsWordAux]
        split_ifs
        · simp
        · simp only [List.length_cons]; have := ih (blockedGateMachine.next x); omega
  exact haux 4 t

/-- Tail transition relation on finite observation words: `b :: w' → w'` when `w' ≠ []`. -/
def wordTailStep (w w' : List Bool) : Prop :=
  ∃ b : Bool, w = b :: w' ∧ w' ≠ []

/-- Finite quotient LTS on any set `W : Finset (List Bool)` of observation words. -/
def wordQuotientLTS (W : Finset (List Bool)) : LTS { w // w ∈ W } Unit where
  trans x _ y := wordTailStep x.val y.val

/-- Observation predicate on word states: truth value of the head bit. -/
def wordHeadTrue (w : List Bool) : Bool :=
  w.headD false

theorem wordHeadTrue_obsWord (P : BTree → Bool) (t : BTree) :
    wordHeadTrue (obsWord P t) = P t := by
  rcases blockedGateMachine.step_or_stuck t with hstep | hst
  · rw [obsWord_step P hstep]; rfl
  · rw [obsWord_stuck P hst]; rfl

/-- Exact `FiniteModel` on `{ w // w ∈ W }` with a single Boolean observation `Unit`. -/
def wordQuotientFiniteModel (W : Finset (List Bool)) : FiniteModel { w // w ∈ W } Unit Unit where
  system.edge x _ y :=
    match x.val with
    | _ :: rest => decide (rest ≠ [] ∧ y.val = rest)
    | [] => false
  holds x _ := wordHeadTrue x.val

/-- Propositional transition equivalence for `wordQuotientFiniteModel`. -/
theorem wordQuotientFiniteModel_trans_iff (W : Finset (List Bool)) (x y : { w // w ∈ W }) :
    (wordQuotientFiniteModel W).system.toLTS.trans x () y ↔ (wordQuotientLTS W).trans x () y := by
  simp only [FiniteLTS.toLTS, wordQuotientFiniteModel, wordQuotientLTS, wordTailStep]
  cases hx : x.val with
  | nil => simp
  | cons b rest =>
      simp only [decide_eq_true_eq, List.cons.injEq]
      constructor
      · rintro ⟨hne, hy⟩; exact ⟨b, ⟨rfl, hy.symm⟩, hy.symm ▸ hne⟩
      · rintro ⟨b', ⟨_, hrest⟩, hne⟩; exact ⟨hrest ▸ hne, hrest.symm⟩

/-- **Exact Bounded Morphism Theorem for `obsWord`**:
    For ANY predicate `P : BTree → Bool` and ANY finite word set `W` covering `obsWord P`,
    `t ↦ ⟨obsWord P t, hcov t⟩` is a bounded morphism from the infinite LTS `ruleLTS blockedGateMachine`
    onto the finite LTS `wordQuotientLTS W`, preserving and reflecting `P` and the full modal μ-calculus! -/
theorem obsWord_isBoundedMorphism (P : BTree → Bool) (W : Finset (List Bool))
    (hcov : ∀ t : BTree, obsWord P t ∈ W) :
    IsBoundedMorphism (ruleLTS blockedGateMachine) (wordQuotientLTS W)
      (fun t => ⟨obsWord P t, hcov t⟩) := by
  constructor
  · intro s _ s' hstep
    exact ⟨P s, obsWord_step P hstep, obsWord_ne_nil P s'⟩
  · intro s _ y hy
    rcases hy with ⟨b, hcons, hne⟩
    dsimp only at hcons
    rcases blockedGateMachine.step_or_stuck s with hstep | hst
    · refine ⟨blockedGateMachine.next s, hstep, ?_⟩
      have hrec := obsWord_step P hstep
      rw [hcons] at hrec
      have htail : y.val = obsWord P (blockedGateMachine.next s) := (List.cons.inj hrec).2
      exact Subtype.ext htail.symm
    · exfalso
      have hst_w := obsWord_stuck P hst
      rw [hst_w] at hcons
      exact hne (List.cons.inj hcons).2.symm

/-- Exact modal formula recognizing a non-empty observation bit-word `w` under ambient atom 0. -/
def wordFormula : List Bool → Formula Unit 1
  | [] => .ff
  | [b] => .conj (if b then .var 0 else .neg (.var 0)) (.box () .ff)
  | b :: b' :: ws => .conj (if b then .var 0 else .neg (.var 0)) (.diamond () (wordFormula (b' :: ws)))

theorem wordFormula_positive : ∀ w : List Bool, fixedPointsPositive (wordFormula w) = true
  | [] => rfl
  | [b] => by cases b <;> rfl
  | b :: b' :: ws => by
      cases b <;> simp [wordFormula, fixedPointsPositive, wordFormula_positive (b' :: ws)]

/-- **Exact Word Recognition Theorem**:
    For every `t : BTree` and every non-empty bit-word `w`, `t` satisfies `wordFormula w`
    under observer `P` if and only if `obsWord P t = w`. -/
theorem satisfies_wordFormula_iff (P : BTree → Bool) :
    ∀ (w : List Bool), w ≠ [] → ∀ (t : BTree),
      satisfies (ruleLTS blockedGateMachine) (fun _ => { x | P x = true }) (wordFormula w) t ↔
        obsWord P t = w
  | [], hne, _ => absurd rfl hne
  | [b], _, t => by
      constructor
      · rintro ⟨hb, hbox⟩
        have hst : ∀ y, ¬ blockedGateMachine.Step t y := fun y hy => hbox y hy
        rw [obsWord_stuck P hst]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, satisfies, Set.mem_ofPred_eq] at hb
          cases hp : P t <;> simp [hp] at hb ⊢
        · simp only [↓reduceIte, satisfies, Set.mem_ofPred_eq] at hb
          simp [hb]
      · intro hobs
        have hst : ∀ y, ¬ blockedGateMachine.Step t y := by
          intro y hy
          have hrec := obsWord_step P hy
          rw [hobs] at hrec
          exact obsWord_ne_nil P y (List.cons.inj hrec).2.symm
        rw [obsWord_stuck P hst] at hobs
        have hpb : P t = b := (List.cons.inj hobs).1
        refine ⟨?_, fun y hy => hst y hy⟩
        cases b <;> simp [satisfies, hpb]
  | b :: b' :: ws, _, t => by
      constructor
      · rintro ⟨hb, ⟨t', hstep, hsat'⟩⟩
        have hrec := obsWord_step P hstep
        have hw' := (satisfies_wordFormula_iff P (b' :: ws) (List.cons_ne_nil _ _) t').mp hsat'
        rw [hrec, hw']
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, satisfies, Set.mem_ofPred_eq] at hb
          cases hp : P t <;> simp [hp] at hb ⊢
        · simp only [↓reduceIte, satisfies, Set.mem_ofPred_eq] at hb
          simp [hb]
      · intro hobs
        rcases blockedGateMachine.step_or_stuck t with hstep | hst
        · have hrec := obsWord_step P hstep
          rw [hobs] at hrec
          have ⟨hpb, htail⟩ := List.cons.inj hrec
          refine ⟨?_, ⟨blockedGateMachine.next t, hstep,
            (satisfies_wordFormula_iff P (b' :: ws) (List.cons_ne_nil _ _) _).mpr htail.symm⟩⟩
          cases b <;> simp [satisfies, hpb.symm]
        · exfalso
          have hst_w := obsWord_stuck P hst
          rw [hst_w] at hobs
          cases (List.cons.inj hobs).2

/-- **Exact Minimality Theorem (`obsWord_minimal_card`)**:
    For ANY observer `P : BTree → Bool` and ANY finite set `W` of realized words
    (`∀ w ∈ W, ∃ t, obsWord P t = w`), EVERY finite bounded morphism `f : BTree → Q`
    onto a finite LTS `(Q, target)` preserving `P` must have at least `W.card` states! -/
theorem obsWord_minimal_card (P : BTree → Bool) (W : Finset (List Bool))
    (hreal : ∀ w ∈ W, ∃ t : BTree, obsWord P t = w)
    (Q : Type*) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q) (qP : Q → Prop)
    (hbm : IsBoundedMorphism (ruleLTS blockedGateMachine) target f)
    (hobs : ∀ t : BTree, P t = true ↔ qP (f t)) :
    W.card ≤ Fintype.card Q := by
  let chooseTree : { w // w ∈ W } → BTree := fun w => Classical.choose (hreal w.1 w.2)
  have hchoose : ∀ w : { w // w ∈ W }, obsWord P (chooseTree w) = w.1 :=
    fun w => Classical.choose_spec (hreal w.1 w.2)
  let emb : { w // w ∈ W } → Q := fun w => f (chooseTree w)
  have hinj : Function.Injective emb := by
    intro w₁ w₂ heq
    have hne₁ : w₁.1 ≠ [] := by
      rw [← hchoose w₁]; exact obsWord_ne_nil P _
    have hsat₁ : satisfies (ruleLTS blockedGateMachine) (fun _ => { x | P x = true })
        (wordFormula w₁.1) (chooseTree w₁) :=
      (satisfies_wordFormula_iff P w₁.1 hne₁ (chooseTree w₁)).mpr (hchoose w₁)
    have hpull : pullbackEnv f (fun _ : Fin 1 => { q | qP q }) = (fun _ => { x | P x = true }) := by
      funext i; ext x; exact (hobs x).symm
    have hq : satisfies target (fun _ : Fin 1 => { q | qP q }) (wordFormula w₁.1) (emb w₁) := by
      have := (satisfies_iff_of_boundedMorphism hbm (wordFormula w₁.1)
        (wordFormula_positive w₁.1) (fun _ : Fin 1 => { q | qP q }) (chooseTree w₁)).mp
      rw [hpull] at this
      exact this hsat₁
    have hq2 : satisfies target (fun _ : Fin 1 => { q | qP q }) (wordFormula w₁.1) (f (chooseTree w₂)) := by
      have : emb w₁ = f (chooseTree w₂) := heq
      rw [← this]; exact hq
    have hsat₂ : satisfies (ruleLTS blockedGateMachine) (fun _ => { x | P x = true })
        (wordFormula w₁.1) (chooseTree w₂) := by
      have := (satisfies_iff_of_boundedMorphism hbm (wordFormula w₁.1)
        (wordFormula_positive w₁.1) (fun _ : Fin 1 => { q | qP q }) (chooseTree w₂)).mpr
      rw [hpull] at this
      exact this hq2
    have hw₂ := (satisfies_wordFormula_iff P w₁.1 hne₁ (chooseTree w₂)).mp hsat₂
    exact Subtype.ext ((hchoose w₂).symm.trans hw₂).symm
  have hcard := Fintype.card_le_of_injective emb hinj
  simpa [Fintype.card_coe] using hcard

/-! ## Section 3: The Three Observers (`none`, `three`, `plus`) & Exact Witnesses (`m2` + 3-Tree Chain) -/

/-- Observer 0: no visible predicates (`false` everywhere). -/
def obsNone : BTree → Bool := fun _ => false

/-- Observer 1: `three` (`blockedGateWitness.sepBool`). -/
def obsThree : BTree → Bool := fun t => blockedGateWitness.sepBool t

/-- Observer 2: `plus = three ∪ {resetQuery}`. -/
def obsPlus : BTree → Bool := fun t => obsThree t || decide (t = resetQuery)

theorem obsThree_iff (t : BTree) : obsThree t = true ↔ three t := Iff.rfl

theorem obsPlus_iff (t : BTree) : obsPlus t = true ↔ three t ∨ t = resetQuery := by
  simp [obsPlus, obsThree, three]

/-- Exact 5 words for `obsNone`. -/
def wordsNone : Finset (List Bool) :=
  { [false],
    [false, false],
    [false, false, false],
    [false, false, false, false],
    [false, false, false, false, false] }

/-- Exact 8 words for `obsThree`. -/
def wordsThree : Finset (List Bool) :=
  wordsNone ∪
  { [true],
    [true, true],
    [true, true, true] }

/-- Exact 11 words for `obsPlus`. -/
def wordsPlus : Finset (List Bool) :=
  wordsThree ∪
  { [true, false, false],
    [false, true, false, false],
    [false, false, true, false, false] }

theorem wordsNone_card : wordsNone.card = 5 := by decide
theorem wordsThree_card : wordsThree.card = 8 := by decide
theorem wordsPlus_card : wordsPlus.card = 11 := by decide

/-- Explicit `m2` (`mL 0`) work configuration with `X2 = X3 = leaf`: steps in 1 step to `openingTree`! -/
def m2HitWork : BTree := (mL 0).subst (fun _ => .leaf)

/-- Explicit `m2` (`mL 0`) work configuration with `X2 = pair(leaf, leaf), X3 = leaf`:
    steps in 1 step to a tree distinct from `openingTree`! -/
def m2MissWork : BTree := (mL 0).subst (fun v => if v = 2 then .pair .leaf .leaf else .leaf)

/-- Result of 1 `machine` step from `m2MissWork`. -/
def m2MissNext : BTree := (mR 0).subst (fun v => if v = 2 then .pair .leaf .leaf else .leaf)

theorem m2HitWork_step : machine.Step m2HitWork openingTree := by
  refine machine_step_iff.mpr ⟨0, fun _ => .leaf, rfl, rfl⟩

theorem m2MissWork_step : machine.Step m2MissWork m2MissNext := by
  refine machine_step_iff.mpr ⟨0, fun v => if v = 2 then .pair .leaf .leaf else .leaf, rfl, rfl⟩

theorem m2MissNext_ne_opening : m2MissNext ≠ openingTree := by decide

/-- Concrete 4-step predecessor reaching `resetQuery` (word `00100` under `plus`, `00000` under `three`). -/
def hitStart : BTree := box1 openingTree m2HitWork
/-- Concrete 4-step predecessor avoiding `resetQuery` (word `00000` under both `three` and `plus`). -/
def missStart : BTree := box1 openingTree m2MissWork
/-- Concrete 2-step head of the three-tree accepting chain (word `111` under both `three` and `plus`). -/
def threeChainStart : BTree := box1 openingTree openingTree

/-! ### Exact Computation of `obsWord` Along All Three Witness Chains -/

private theorem obsThree_eq_false_of_ne (t : BTree)
    (h1 : t ≠ bNum 8) (h2 : t ≠ box1 (bNum 1) openingTree)
    (h3 : t ≠ box1 openingTree openingTree) :
    obsThree t = false := by
  cases h : obsThree t with
  | false => rfl
  | true =>
      exfalso
      rcases (blockedGateMachine_three_trees t).mp h with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl

private theorem obsPlus_eq_false_of_ne (t : BTree)
    (h1 : t ≠ bNum 8) (h2 : t ≠ box1 (bNum 1) openingTree)
    (h3 : t ≠ box1 openingTree openingTree) (h4 : t ≠ resetQuery) :
    obsPlus t = false := by
  simp only [obsPlus, obsThree_eq_false_of_ne t h1 h2 h3, Bool.false_or, decide_eq_false_iff_not]
  exact h4

private theorem obsThree_box1_blocking (w : BTree) : obsThree (box1 blockingTree w) = false := by
  apply obsThree_eq_false_of_ne
  · exact box1_ne_bNum _ _ 8
  · intro h; simp only [box1, BTree.pair.injEq] at h; exact blocking_ne_b1 h.1.2.2
  · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_blocking h.1.2.2.symm

private theorem obsThree_box1_b2 (w : BTree) : obsThree (box1 (bNum 2) w) = false := by
  apply obsThree_eq_false_of_ne
  · exact box1_ne_bNum _ _ 8
  · intro h; simp only [box1, BTree.pair.injEq] at h; exact b1_ne_b2 h.1.2.2.symm
  · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b2 h.1.2.2.symm

private theorem obsThree_reset1 (w : BTree) : obsThree (reset1 w) = false := by
  apply obsThree_eq_false_of_ne
  · exact reset1_ne_bNum _ 8
  · exact (box1_ne_reset1 _ _ _).symm
  · exact (box1_ne_reset1 _ _ _).symm

private theorem obsPlus_box1_blocking (w : BTree) : obsPlus (box1 blockingTree w) = false := by
  simp [obsPlus, obsThree_box1_blocking, resetQuery, box1_ne_reset1]

private theorem obsPlus_box1_b2 (w : BTree) : obsPlus (box1 (bNum 2) w) = false := by
  simp [obsPlus, obsThree_box1_b2, resetQuery, box1_ne_reset1]

private theorem obsPlus_reset1 (w : BTree) :
    obsPlus (reset1 w) = decide (w = openingTree) := by
  rw [obsPlus, obsThree_reset1, Bool.false_or]
  simp only [resetQuery, reset1, BTree.pair.injEq, true_and]

private theorem obsPlus_box1 (g w : BTree) : obsPlus (box1 g w) = obsThree (box1 g w) := by
  simp [obsPlus, resetQuery, box1_ne_reset1]

private theorem obsThree_bNum8 : obsThree (bNum 8) = true := by decide +kernel
private theorem obsThree_bNum9 : obsThree (bNum 9) = false := by decide +kernel
private theorem obsThree_three1 : obsThree (box1 (bNum 1) openingTree) = true := by decide +kernel
private theorem obsThree_three2 : obsThree (box1 openingTree openingTree) = true := by decide +kernel
private theorem obsPlus_bNum8 : obsPlus (bNum 8) = true := by decide +kernel
private theorem obsPlus_bNum9 : obsPlus (bNum 9) = false := by decide +kernel
private theorem obsPlus_three1 : obsPlus (box1 (bNum 1) openingTree) = true := by decide +kernel
private theorem obsPlus_three2 : obsPlus (box1 openingTree openingTree) = true := by decide +kernel

private theorem obsWord_box1_b2_false (P : BTree → Bool) (w : BTree) (hp : P (box1 (bNum 2) w) = false) :
    obsWord P (box1 (bNum 2) w) = [false] := by
  rw [obsWord_stuck P (blockedGate_stuck_box1_b2 w), hp]

private theorem obsWord_box1_blocking_false (P : BTree → Bool) (w : BTree)
    (hp1 : P (box1 blockingTree w) = false) (hp2 : P (box1 (bNum 2) w) = false) :
    obsWord P (box1 blockingTree w) = [false, false] := by
  have hs : blockedGateMachine.Step (box1 blockingTree w) (box1 (bNum 2) w) :=
    gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inr ⟨rfl, rfl⟩)) w
  rw [obsWord_step P hs, hp1, obsWord_box1_b2_false P w hp2]

private theorem obsWord_reset1_any (P : BTree → Bool) (w : BTree)
    (hp1 : P (box1 blockingTree w) = false) (hp2 : P (box1 (bNum 2) w) = false) :
    obsWord P (reset1 w) = [P (reset1 w), false, false] := by
  have hs : blockedGateMachine.Step (reset1 w) (box1 blockingTree w) :=
    gateComposite1_step_reset w
  rw [obsWord_step P hs, obsWord_box1_blocking_false P w hp1 hp2]

/-! ### Exact Coverage Proofs on Arbitrary `t : BTree` -/

/-- **Total coverage for `obsNone`**: every `t : BTree` has `obsWord obsNone t ∈ wordsNone` (5 words). -/
theorem obsWord_none_mem (t : BTree) : obsWord obsNone t ∈ wordsNone := by
  have hallF : ∀ w : List Bool, (∀ b ∈ w, b = false) → 1 ≤ w.length → w.length ≤ 5 → w ∈ wordsNone := by
    intro w hF h1 h5
    rcases w with _ | ⟨b0, w1⟩
    · simp at h1
    · have hb0 : b0 = false := hF b0 List.mem_cons_self; subst hb0
      rcases w1 with _ | ⟨b1, w2⟩
      · decide
      · have hb1 : b1 = false := hF b1 (by simp); subst hb1
        rcases w2 with _ | ⟨b2, w3⟩
        · decide
        · have hb2 : b2 = false := hF b2 (by simp); subst hb2
          rcases w3 with _ | ⟨b3, w4⟩
          · decide
          · have hb3 : b3 = false := hF b3 (by simp); subst hb3
            rcases w4 with _ | ⟨b4, w5⟩
            · decide
            · have hb4 : b4 = false := hF b4 (by simp); subst hb4
              rcases w5 with _ | ⟨b5, w6⟩
              · decide
              · simp at h5; omega
  have hF_aux : ∀ k x b, b ∈ obsWordAux obsNone k x → b = false := by
    intro k; induction k with
    | zero => intro x b hb; simp [obsWordAux, obsNone] at hb; exact hb
    | succ k ih =>
        intro x b hb; simp only [obsWordAux, obsNone] at hb
        split_ifs at hb
        · simp at hb; exact hb
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact ih _ _ hb'
  have hpos : 1 ≤ (obsWord obsNone t).length := by
    have hne := obsWord_ne_nil obsNone t
    cases h : obsWord obsNone t with
    | nil => exact absurd h hne
    | cons _ _ => simp
  exact hallF (obsWord obsNone t) (hF_aux 4 t) hpos (obsWord_length_le_5 obsNone t)

/-- **Total coverage for `obsThree`**: every `t : BTree` has `obsWord obsThree t ∈ wordsThree` (8 words). -/
theorem obsWord_three_mem (t : BTree) : obsWord obsThree t ∈ wordsThree := by
  have hinv : ∀ x y, blockedGateMachine.Step x y → obsThree x = obsThree y := fun x y hxy =>
    certifyPartition_step_invariant blockedGateMachine_certified hxy
  have hconst : ∀ k x b, b ∈ obsWordAux obsThree k x → b = obsThree x := by
    intro k; induction k with
    | zero => intro x b hb; simp [obsWordAux] at hb; exact hb
    | succ k ih =>
        intro x b hb
        rcases blockedGateMachine.step_or_stuck x with hstep | hst
        · rw [obsWordAux_step obsThree k hstep] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact (ih _ _ hb').trans (hinv _ _ hstep).symm
        · rw [obsWordAux_stuck obsThree (k + 1) hst] at hb
          simp at hb; exact hb
  by_cases ht : obsThree t = true
  · -- `t` is one of the 3 accepting trees!
    rcases (blockedGateMachine_three_trees t).mp ht with rfl | rfl | rfl
    · rw [obsWord_stuck obsThree (blockedGate_stuck_bNum 8), obsThree_bNum8]; decide
    · have hs : blockedGateMachine.Step (box1 (bNum 1) openingTree) (bNum 8) :=
        gateComposite1_step_out0
      rw [obsWord_step obsThree hs, obsThree_three1,
          obsWord_stuck obsThree (blockedGate_stuck_bNum 8), obsThree_bNum8]; decide
    · have hs1 : blockedGateMachine.Step (box1 openingTree openingTree) (box1 (bNum 1) openingTree) :=
        gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) openingTree
      have hs2 : blockedGateMachine.Step (box1 (bNum 1) openingTree) (bNum 8) :=
        gateComposite1_step_out0
      rw [obsWord_step obsThree hs1, obsThree_three2, obsWord_step obsThree hs2, obsThree_three1,
          obsWord_stuck obsThree (blockedGate_stuck_bNum 8), obsThree_bNum8]; decide
  · -- `obsThree t = false`: every bit in `obsWord obsThree t` is `false`!
    have htf : obsThree t = false := by cases h : obsThree t <;> simp [h] at ht ⊢
    have hF : ∀ b ∈ obsWord obsThree t, b = false := fun b hb => (hconst 4 t b hb).trans htf
    have hpos : 1 ≤ (obsWord obsThree t).length := by
      have hne := obsWord_ne_nil obsThree t
      cases h : obsWord obsThree t with
      | nil => exact absurd h hne
      | cons _ _ => simp
    have hlen := obsWord_length_le_5 obsThree t
    have hmemNone : obsWord obsThree t ∈ wordsNone := by
      rcases hw : obsWord obsThree t with _ | ⟨b0, w1⟩
      · simp [hw] at hpos
      · have hb0 := hF b0 (by simp [hw]); subst hb0
        rcases w1 with _ | ⟨b1, w2⟩
        · decide
        · have hb1 := hF b1 (by simp [hw]); subst hb1
          rcases w2 with _ | ⟨b2, w3⟩
          · decide
          · have hb2 := hF b2 (by simp [hw]); subst hb2
            rcases w3 with _ | ⟨b3, w4⟩
            · decide
            · have hb3 := hF b3 (by simp [hw]); subst hb3
              rcases w4 with _ | ⟨b4, w5⟩
              · decide
              · have hb4 := hF b4 (by simp [hw]); subst hb4
                rcases w5 with _ | ⟨b5, w6⟩
                · decide
                · simp [hw] at hlen; omega
    exact Finset.mem_union_left _ hmemNone

/-- **Total coverage for `obsPlus`**: every `t : BTree` has `obsWord obsPlus t ∈ wordsPlus` (11 words). -/
theorem obsWord_plus_mem (t : BTree) : obsWord obsPlus t ∈ wordsPlus := by
  rcases blockedGateMachine.step_or_stuck t with hstep | hst
  · rcases blockedGate_step_cases hstep with
      ⟨w, rfl, _⟩ | ⟨w, rfl, _⟩ | ⟨w, w', rfl, hmw, _⟩ | ⟨w, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · -- Case 1: `t = box1 openingTree w → box1 (bNum 1) w`
      have h1 : blockedGateMachine.Step (box1 openingTree w) (box1 (bNum 1) w) :=
        gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) w
      rw [obsWord_step obsPlus h1, obsPlus_box1]
      rcases blockedGateMachine.step_or_stuck (box1 (bNum 1) w) with h2 | hst2
      · rcases blockedGate_step_box1_b1 w _ h2 with
          ⟨w', hmw, hnx2⟩ | ⟨rfl, hnx2⟩ | ⟨rfl, hnx2⟩
        · -- `w` steps in `machine` to `w'`, so `w ≠ openingTree` (since `openingTree = machine.out0` is stuck!)
          have hw_ne : w ≠ openingTree := fun heq => by
            subst heq; exact machine_deterministic.final0 w' hmw
          have hp0 : obsThree (box1 openingTree w) = false := by
            apply obsThree_eq_false_of_ne
            · exact box1_ne_bNum _ _ 8
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact hw_ne h.2
          have hp1 : obsThree (box1 (bNum 1) w) = false := by
            apply obsThree_eq_false_of_ne
            · exact box1_ne_bNum _ _ 8
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact hw_ne h.2
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
          rw [hp0, obsWord_step obsPlus (hnx2 ▸ h2), obsPlus_box1, hp1,
              obsWord_reset1_any obsPlus w' (obsPlus_box1_blocking w') (obsPlus_box1_b2 w'),
              obsPlus_reset1]
          by_cases hw' : w' = openingTree <;> simp [hw'] <;> decide
        · -- `w = openingTree`: three-tree chain!
          rw [obsThree_three2, obsWord_step obsPlus (hnx2 ▸ h2), obsPlus_three1,
              obsWord_stuck obsPlus (blockedGate_stuck_bNum 8), obsPlus_bNum8]; decide
        · -- `w = machine.out1`: `000`
          have hne01 : machine.out1 ≠ openingTree := machine_deterministic.ne.symm
          have hp0 : obsThree (box1 openingTree machine.out1) = false := by
            apply obsThree_eq_false_of_ne
            · exact box1_ne_bNum _ _ 8
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne01 h.2
          have hp1 : obsThree (box1 (bNum 1) machine.out1) = false := by
            apply obsThree_eq_false_of_ne
            · exact box1_ne_bNum _ _ 8
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne01 h.2
            · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
          rw [hp0, obsWord_step obsPlus (hnx2 ▸ h2), obsPlus_box1, hp1,
              obsWord_stuck obsPlus (blockedGate_stuck_bNum 9), obsPlus_bNum9]; decide
      · -- `box1 (bNum 1) w` is stuck ⇒ `w ≠ openingTree` (else `out0` fires!)
        have hw_ne : w ≠ openingTree := fun heq =>
          hst2 (bNum 8) (heq ▸ gateComposite1_step_out0)
        have hp0 : obsThree (box1 openingTree w) = false := by
          apply obsThree_eq_false_of_ne
          · exact box1_ne_bNum _ _ 8
          · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
          · intro h; simp only [box1, BTree.pair.injEq] at h; exact hw_ne h.2
        have hp1 : obsThree (box1 (bNum 1) w) = false := by
          apply obsThree_eq_false_of_ne
          · exact box1_ne_bNum _ _ 8
          · intro h; simp only [box1, BTree.pair.injEq] at h; exact hw_ne h.2
          · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
        rw [hp0, obsWord_stuck obsPlus hst2, obsPlus_box1, hp1]; decide
    · -- Case 2: `t = box1 blockingTree w`
      rw [obsWord_box1_blocking_false obsPlus w (obsPlus_box1_blocking w) (obsPlus_box1_b2 w)]; decide
    · -- Case 3: `t = box1 (bNum 1) w → reset1 w'` (with `machine.Step w w'`)
      have hw_ne : w ≠ openingTree := fun heq => by
        subst heq; exact machine_deterministic.final0 w' hmw
      have hp1 : obsThree (box1 (bNum 1) w) = false := by
        apply obsThree_eq_false_of_ne
        · exact box1_ne_bNum _ _ 8
        · intro h; simp only [box1, BTree.pair.injEq] at h; exact hw_ne h.2
        · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
      have hs : blockedGateMachine.Step (box1 (bNum 1) w) (reset1 w') :=
        gateComposite1_step_work hmw
      rw [obsWord_step obsPlus hs, obsPlus_box1, hp1,
          obsWord_reset1_any obsPlus w' (obsPlus_box1_blocking w') (obsPlus_box1_b2 w'),
          obsPlus_reset1]
      by_cases hw' : w' = openingTree <;> simp [hw'] <;> decide
    · -- Case 4: `t = reset1 w`
      rw [obsWord_reset1_any obsPlus w (obsPlus_box1_blocking w) (obsPlus_box1_b2 w), obsPlus_reset1]
      by_cases hw : w = openingTree <;> simp [hw] <;> decide
    · -- Case 5: `t = box1 (bNum 1) openingTree → bNum 8`
      have hs : blockedGateMachine.Step (box1 (bNum 1) openingTree) (bNum 8) :=
        gateComposite1_step_out0
      rw [obsWord_step obsPlus hs, obsPlus_three1,
          obsWord_stuck obsPlus (blockedGate_stuck_bNum 8), obsPlus_bNum8]; decide
    · -- Case 6: `t = box1 (bNum 1) machine.out1 → bNum 9`
      have hne01 : machine.out1 ≠ openingTree := machine_deterministic.ne.symm
      have hp1 : obsThree (box1 (bNum 1) machine.out1) = false := by
        apply obsThree_eq_false_of_ne
        · exact box1_ne_bNum _ _ 8
        · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne01 h.2
        · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
      have hs : blockedGateMachine.Step (box1 (bNum 1) machine.out1) (bNum 9) :=
        gateComposite1_step_out1
      rw [obsWord_step obsPlus hs, obsPlus_box1, hp1,
          obsWord_stuck obsPlus (blockedGate_stuck_bNum 9), obsPlus_bNum9]; decide
  · -- Case 7: `t` is stuck ⇒ `obsWord obsPlus t = [obsPlus t] ∈ {[false], [true]} ⊆ wordsPlus`!
    rw [obsWord_stuck obsPlus hst]
    cases obsPlus t <;> decide

/-! ### Explicit Realizability of Every Single Word in `wordsNone` (5), `wordsThree` (8), `wordsPlus` (11) -/

private theorem m2Hit_words_plus :
    obsWord obsPlus (box1 (bNum 2) openingTree) = [false] ∧
    obsWord obsPlus (box1 blockingTree openingTree) = [false, false] ∧
    obsWord obsPlus resetQuery = [true, false, false] ∧
    obsWord obsPlus (box1 (bNum 1) m2HitWork) = [false, true, false, false] ∧
    obsWord obsPlus hitStart = [false, false, true, false, false] := by
  have hne : m2HitWork ≠ openingTree := by decide
  have hp1 : obsThree (box1 (bNum 1) m2HitWork) = false := by
    apply obsThree_eq_false_of_ne
    · exact box1_ne_bNum _ _ 8
    · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne h.2
    · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
  have hp0 : obsThree hitStart = false := by
    apply obsThree_eq_false_of_ne
    · exact box1_ne_bNum _ _ 8
    · intro h; simp only [hitStart, box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
    · intro h; simp only [hitStart, box1, BTree.pair.injEq] at h; exact hne h.2
  have h1 : obsWord obsPlus (box1 (bNum 2) openingTree) = [false] :=
    obsWord_box1_b2_false obsPlus openingTree (obsPlus_box1_b2 openingTree)
  have h2 : obsWord obsPlus (box1 blockingTree openingTree) = [false, false] :=
    obsWord_box1_blocking_false obsPlus openingTree (obsPlus_box1_blocking openingTree) (obsPlus_box1_b2 openingTree)
  have h3 : obsWord obsPlus resetQuery = [true, false, false] := by
    unfold resetQuery
    rw [obsWord_reset1_any obsPlus openingTree (obsPlus_box1_blocking openingTree) (obsPlus_box1_b2 openingTree),
        obsPlus_reset1]
    simp
  have h4 : obsWord obsPlus (box1 (bNum 1) m2HitWork) = [false, true, false, false] := by
    have hs : blockedGateMachine.Step (box1 (bNum 1) m2HitWork) resetQuery :=
      gateComposite1_step_work m2HitWork_step
    rw [obsWord_step obsPlus hs, obsPlus_box1, hp1, h3]
  have h5 : obsWord obsPlus hitStart = [false, false, true, false, false] := by
    have hs : blockedGateMachine.Step hitStart (box1 (bNum 1) m2HitWork) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) m2HitWork
    rw [obsWord_step obsPlus hs, hitStart, obsPlus_box1, ← hitStart, hp0, h4]
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem m2Miss_words_all (P : BTree → Bool)
    (hp_b2 : P (box1 (bNum 2) m2MissNext) = false)
    (hp_blk : P (box1 blockingTree m2MissNext) = false)
    (hp_res : P (reset1 m2MissNext) = false)
    (hp_b1 : P (box1 (bNum 1) m2MissWork) = false)
    (hp_op : P missStart = false) :
    obsWord P (box1 (bNum 2) m2MissNext) = [false] ∧
    obsWord P (box1 blockingTree m2MissNext) = [false, false] ∧
    obsWord P (reset1 m2MissNext) = [false, false, false] ∧
    obsWord P (box1 (bNum 1) m2MissWork) = [false, false, false, false] ∧
    obsWord P missStart = [false, false, false, false, false] := by
  have h1 := obsWord_box1_b2_false P m2MissNext hp_b2
  have h2 := obsWord_box1_blocking_false P m2MissNext hp_blk hp_b2
  have h3 : obsWord P (reset1 m2MissNext) = [false, false, false] := by
    rw [obsWord_reset1_any P m2MissNext hp_blk hp_b2, hp_res]
  have h4 : obsWord P (box1 (bNum 1) m2MissWork) = [false, false, false, false] := by
    have hs : blockedGateMachine.Step (box1 (bNum 1) m2MissWork) (reset1 m2MissNext) :=
      gateComposite1_step_work m2MissWork_step
    rw [obsWord_step P hs, hp_b1, h3]
  have h5 : obsWord P missStart = [false, false, false, false, false] := by
    have hs : blockedGateMachine.Step missStart (box1 (bNum 1) m2MissWork) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) m2MissWork
    rw [obsWord_step P hs, hp_op, h4]
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem threeChain_words (P : BTree → Bool)
    (hp0 : P (bNum 8) = true)
    (hp1 : P (box1 (bNum 1) openingTree) = true)
    (hp2 : P threeChainStart = true) :
    obsWord P (bNum 8) = [true] ∧
    obsWord P (box1 (bNum 1) openingTree) = [true, true] ∧
    obsWord P threeChainStart = [true, true, true] := by
  have h1 : obsWord P (bNum 8) = [true] := by
    rw [obsWord_stuck P (blockedGate_stuck_bNum 8), hp0]
  have h2 : obsWord P (box1 (bNum 1) openingTree) = [true, true] := by
    have hs : blockedGateMachine.Step (box1 (bNum 1) openingTree) (bNum 8) :=
      gateComposite1_step_out0
    rw [obsWord_step P hs, hp1, h1]
  have h3 : obsWord P threeChainStart = [true, true, true] := by
    have hs : blockedGateMachine.Step threeChainStart (box1 (bNum 1) openingTree) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) openingTree
    rw [obsWord_step P hs, hp2, h2]
  exact ⟨h1, h2, h3⟩

private theorem m2Miss_obsThree_false :
    obsThree (box1 (bNum 2) m2MissNext) = false ∧
    obsThree (box1 blockingTree m2MissNext) = false ∧
    obsThree (reset1 m2MissNext) = false ∧
    obsThree (box1 (bNum 1) m2MissWork) = false ∧
    obsThree missStart = false := by
  have hne : m2MissWork ≠ openingTree := by decide
  refine ⟨obsThree_box1_b2 _, obsThree_box1_blocking _, obsThree_reset1 _, ?_, ?_⟩
  · apply obsThree_eq_false_of_ne
    · exact box1_ne_bNum _ _ 8
    · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne h.2
    · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
  · apply obsThree_eq_false_of_ne
    · exact box1_ne_bNum _ _ 8
    · intro h; simp only [missStart, box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
    · intro h; simp only [missStart, box1, BTree.pair.injEq] at h; exact hne h.2

private theorem m2Miss_obsPlus_false :
    obsPlus (box1 (bNum 2) m2MissNext) = false ∧
    obsPlus (box1 blockingTree m2MissNext) = false ∧
    obsPlus (reset1 m2MissNext) = false ∧
    obsPlus (box1 (bNum 1) m2MissWork) = false ∧
    obsPlus missStart = false := by
  obtain ⟨_, _, _, h4, h5⟩ := m2Miss_obsThree_false
  refine ⟨obsPlus_box1_b2 _, obsPlus_box1_blocking _, ?_, ?_, ?_⟩
  · rw [obsPlus_reset1]; simp [m2MissNext_ne_opening]
  · rw [obsPlus_box1]; exact h4
  · unfold missStart; rw [obsPlus_box1]; exact h5

theorem wordsNone_realized : ∀ w ∈ wordsNone, ∃ t : BTree, obsWord obsNone t = w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := m2Miss_words_all obsNone rfl rfl rfl rfl rfl
  intro w hw
  simp only [wordsNone, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩
  · exact ⟨_, h5⟩

theorem wordsThree_realized : ∀ w ∈ wordsThree, ∃ t : BTree, obsWord obsThree t = w := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := m2Miss_obsThree_false
  obtain ⟨h1, h2, h3, h4, h5⟩ := m2Miss_words_all obsThree f1 f2 f3 f4 f5
  obtain ⟨t1, t2, t3⟩ := threeChain_words obsThree obsThree_bNum8 obsThree_three1 obsThree_three2
  intro w hw
  simp only [wordsThree, wordsNone, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩
  · exact ⟨_, h5⟩
  · exact ⟨_, t1⟩
  · exact ⟨_, t2⟩
  · exact ⟨_, t3⟩

theorem wordsPlus_realized : ∀ w ∈ wordsPlus, ∃ t : BTree, obsWord obsPlus t = w := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := m2Miss_obsPlus_false
  obtain ⟨h1, h2, h3, h4, h5⟩ := m2Miss_words_all obsPlus f1 f2 f3 f4 f5
  obtain ⟨t1, t2, t3⟩ := threeChain_words obsPlus obsPlus_bNum8 obsPlus_three1 obsPlus_three2
  obtain ⟨_, _, p3, p4, p5⟩ := m2Hit_words_plus
  intro w hw
  simp only [wordsPlus, wordsThree, wordsNone, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hw
  rcases hw with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩
  · exact ⟨_, h5⟩
  · exact ⟨_, t1⟩
  · exact ⟨_, t2⟩
  · exact ⟨_, t3⟩
  · exact ⟨_, p3⟩
  · exact ⟨_, p4⟩
  · exact ⟨_, p5⟩

/-! ## Section 4: Headline 5 / 8 / 11 Exact Behavioural Quotient & Minimality Theorems -/

/-- **Headline Theorem 1 (No Visible Observations → Minimal Modal Index = 5)**:
    On the entire infinite `BTree` domain of `ruleLTS blockedGateMachine`:
    - `obsWord obsNone` is an exact bounded morphism onto the 5-state finite LTS `wordQuotientLTS wordsNone`;
    - Every finite bounded morphism onto any finite LTS `Q` has `5 ≤ Fintype.card Q`. -/
theorem blockedGate_quotient_none :
    Fintype.card { w // w ∈ wordsNone } = 5 ∧
    IsBoundedMorphism (ruleLTS blockedGateMachine) (wordQuotientLTS wordsNone)
      (fun t => ⟨obsWord obsNone t, obsWord_none_mem t⟩) ∧
    (∀ (Q : Type*) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q),
      IsBoundedMorphism (ruleLTS blockedGateMachine) target f → 5 ≤ Fintype.card Q) := by
  refine ⟨by rw [Fintype.card_coe]; exact wordsNone_card,
    obsWord_isBoundedMorphism obsNone wordsNone obsWord_none_mem, ?_⟩
  intro Q _ target f hbm
  have h := obsWord_minimal_card obsNone wordsNone wordsNone_realized Q target f (fun _ => False) hbm
    (fun _ => by simp [obsNone])
  rwa [wordsNone_card] at h

/-- **Headline Theorem 2 (`three` Observed → Minimal Modal Index = 8)**:
    On the entire infinite `BTree` domain of `ruleLTS blockedGateMachine`:
    - `obsWord obsThree` is an exact bounded morphism onto the 8-state finite LTS `wordQuotientLTS wordsThree`,
      preserving and reflecting `three` and the full modal μ-calculus;
    - Every finite bounded morphism preserving `three` onto any finite LTS `Q` has `8 ≤ Fintype.card Q`. -/
theorem blockedGate_quotient_three :
    Fintype.card { w // w ∈ wordsThree } = 8 ∧
    IsBoundedMorphism (ruleLTS blockedGateMachine) (wordQuotientLTS wordsThree)
      (fun t => ⟨obsWord obsThree t, obsWord_three_mem t⟩) ∧
    (∀ t : BTree, three t ↔ wordHeadTrue (obsWord obsThree t) = true) ∧
    (∀ (Q : Type*) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q) (qP : Q → Prop),
      IsBoundedMorphism (ruleLTS blockedGateMachine) target f →
      (∀ t, three t ↔ qP (f t)) → 8 ≤ Fintype.card Q) := by
  refine ⟨by rw [Fintype.card_coe]; exact wordsThree_card,
    obsWord_isBoundedMorphism obsThree wordsThree obsWord_three_mem,
    fun t => by rw [wordHeadTrue_obsWord]; rfl, ?_⟩
  intro Q _ target f qP hbm hobs
  have h := obsWord_minimal_card obsThree wordsThree wordsThree_realized Q target f qP hbm hobs
  rwa [wordsThree_card] at h

/-- **Headline Theorem 3 (`plus = three ∪ {resetQuery}` Observed → Minimal Modal Index = 11)**:
    On the entire infinite `BTree` domain of `ruleLTS blockedGateMachine`:
    - `obsWord obsPlus` is an exact bounded morphism onto the 11-state finite LTS `wordQuotientLTS wordsPlus`,
      preserving and reflecting `plus` and the full modal μ-calculus;
    - Every finite bounded morphism preserving `plus` onto any finite LTS `Q` has `11 ≤ Fintype.card Q`. -/
theorem blockedGate_quotient_plus :
    Fintype.card { w // w ∈ wordsPlus } = 11 ∧
    IsBoundedMorphism (ruleLTS blockedGateMachine) (wordQuotientLTS wordsPlus)
      (fun t => ⟨obsWord obsPlus t, obsWord_plus_mem t⟩) ∧
    (∀ t : BTree, (three t ∨ t = resetQuery) ↔ wordHeadTrue (obsWord obsPlus t) = true) ∧
    (∀ (Q : Type*) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q) (qP : Q → Prop),
      IsBoundedMorphism (ruleLTS blockedGateMachine) target f →
      (∀ t, (three t ∨ t = resetQuery) ↔ qP (f t)) → 11 ≤ Fintype.card Q) := by
  refine ⟨by rw [Fintype.card_coe]; exact wordsPlus_card,
    obsWord_isBoundedMorphism obsPlus wordsPlus obsWord_plus_mem,
    fun t => by rw [wordHeadTrue_obsWord, obsPlus_iff], ?_⟩
  intro Q _ target f qP hbm hobs
  have h := obsWord_minimal_card obsPlus wordsPlus wordsPlus_realized Q target f qP hbm
    (fun t => (obsPlus_iff t).trans (hobs t))
  rwa [wordsPlus_card] at h

/-! ## Section 5: Dynamic Observer Change (`three ↔ plus`), `μX.(accept ∨ ◇X)` Separation & 11 → 8 Coarsening -/

/-- Eventual acceptance formula `μX. (accept ∨ ◇X)` (ambient var 0 = `accept`). -/
def reachAcceptFormula : Formula Unit 1 :=
  .mu (.disj (.var 1) (.diamond () (.var 0)))

theorem reachAcceptFormula_positive : fixedPointsPositive reachAcceptFormula = true := rfl

/-- Exact 11 → 8 coarsening map forgetting `resetQuery` (`[T,F,F] ↦ [F,F,F]`, etc.). -/
def coarsenWordPlusToThree : List Bool → List Bool
  | [true, false, false] => [false, false, false]
  | [false, true, false, false] => [false, false, false, false]
  | [false, false, true, false, false] => [false, false, false, false, false]
  | w => w

theorem coarsenWordPlusToThree_mem {w : List Bool} (hw : w ∈ wordsPlus) :
    coarsenWordPlusToThree w ∈ wordsThree := by
  revert w hw; decide

/-- Coarsening from the 11-state `plus` quotient to the 8-state `three` quotient is a
    bounded morphism preserving `obsThree` — yet fails `obsPlus` at `resetQuery` (`[T,F,F]`)! -/
def coarsenPlusToThree (x : { w // w ∈ wordsPlus }) : { w // w ∈ wordsThree } :=
  ⟨coarsenWordPlusToThree x.val, coarsenWordPlusToThree_mem x.2⟩

theorem coarsenPlusToThree_isBoundedMorphism :
    IsBoundedMorphism (wordQuotientLTS wordsPlus) (wordQuotientLTS wordsThree) coarsenPlusToThree := by
  have htail_mem : ∀ x ∈ wordsPlus, x.tail ≠ [] → x.tail ∈ wordsPlus := by decide
  have htail_coarsen : ∀ x ∈ wordsPlus, x.tail ≠ [] →
      (coarsenWordPlusToThree x).tail = coarsenWordPlusToThree x.tail ∧
      coarsenWordPlusToThree x.tail ≠ [] ∧
      coarsenWordPlusToThree x ≠ [] := by decide
  have hback_tail : ∀ x ∈ wordsPlus, (coarsenWordPlusToThree x).tail ≠ [] →
      x.tail ≠ [] ∧ x ≠ [] ∧
      (coarsenWordPlusToThree x).tail = coarsenWordPlusToThree x.tail := by decide
  constructor
  · rintro ⟨x, hx⟩ ⟨⟩ ⟨y, hy⟩ ⟨b, hcons, hne⟩
    dsimp only at hcons hne
    have hxt : x.tail = y := by rw [hcons]; rfl
    have hne' : x.tail ≠ [] := hxt ▸ hne
    obtain ⟨ht, hcne, hne0⟩ := htail_coarsen x hx hne'
    cases hc : coarsenWordPlusToThree x with
    | nil => exact absurd hc hne0
    | cons b' r =>
        rw [hc] at ht
        dsimp only [List.tail_cons] at ht
        rw [hxt] at ht
        exact ⟨b', hc.trans (congrArg (b' :: ·) ht), hxt ▸ hcne⟩
  · rintro ⟨x, hx⟩ ⟨⟩ ⟨y, hy⟩ ⟨b, hcons, hne⟩
    dsimp only [coarsenPlusToThree] at hcons hne
    have hct : (coarsenWordPlusToThree x).tail = y := by rw [hcons]; rfl
    have hct_ne : (coarsenWordPlusToThree x).tail ≠ [] := hct ▸ hne
    obtain ⟨hxt_ne, hx_ne, hct_eq⟩ := hback_tail x hx hct_ne
    have hstep : wordTailStep x x.tail := by
      cases hx0 : x with
      | nil => exact absurd hx0 hx_ne
      | cons b' r =>
          rw [hx0] at hxt_ne
          exact ⟨b', rfl, hxt_ne⟩
    exact ⟨⟨x.tail, htail_mem x hx hxt_ne⟩, hstep, Subtype.ext (hct_eq.symm.trans hct)⟩

/-- **Dynamic Observer-Switch Separation Theorem (`three → plus → three`)**:
    1. Under `obsThree`, `hitStart` and `missStart` collapse to the identical state `[F,F,F,F,F]`,
       and neither satisfies `μX.(accept ∨ ◇X)`.
    2. Switching the observer to `obsPlus` splits them (`[F,F,T,F,F]` vs `[F,F,F,F,F]`):
       `hitStart` satisfies `μX.(accept ∨ ◇X)` while `missStart` does NOT.
    3. `coarsenPlusToThree` commutes with the projections (`coarsen (obsWord obsPlus t) = obsWord obsThree t`
       for every `t` on `hitStart`, `missStart`, `resetQuery`, and `threeChainStart`), is an exact bounded
       morphism `11 → 8`, and explicitly fails `obsPlus` at `resetQuery` (mapping `[T,F,F]` to `[F,F,F]`). -/
theorem blockedGate_m2_and_three_tree_separation :
    obsWord obsThree hitStart = [false, false, false, false, false] ∧
    obsWord obsThree missStart = [false, false, false, false, false] ∧
    obsWord obsPlus hitStart = [false, false, true, false, false] ∧
    obsWord obsPlus missStart = [false, false, false, false, false] ∧
    satisfies (ruleLTS blockedGateMachine) (fun _ => { x | obsPlus x = true }) reachAcceptFormula hitStart ∧
    ¬ satisfies (ruleLTS blockedGateMachine) (fun _ => { x | obsPlus x = true }) reachAcceptFormula missStart ∧
    ¬ satisfies (ruleLTS blockedGateMachine) (fun _ => { x | obsThree x = true }) reachAcceptFormula hitStart ∧
    wordHeadTrue (obsWord obsPlus resetQuery) = true ∧
    wordHeadTrue (coarsenWordPlusToThree (obsWord obsPlus resetQuery)) = false := by
  obtain ⟨_, _, hp_res, _, hp_hit⟩ := m2Hit_words_plus
  obtain ⟨f1, f2, f3, f4, f5⟩ := m2Miss_obsThree_false
  obtain ⟨_, _, _, _, h3_miss⟩ := m2Miss_words_all obsThree f1 f2 f3 f4 f5
  obtain ⟨p1, p2, p3, p4, p5⟩ := m2Miss_obsPlus_false
  obtain ⟨_, _, _, _, hp_miss⟩ := m2Miss_words_all obsPlus p1 p2 p3 p4 p5
  have hne_hit : m2HitWork ≠ openingTree := by decide
  have h3_hit : obsWord obsThree hitStart = [false, false, false, false, false] := by
    have h0 : obsThree hitStart = false := by
      apply obsThree_eq_false_of_ne
      · exact box1_ne_bNum _ _ 8
      · intro h; simp only [hitStart, box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2
      · intro h; simp only [hitStart, box1, BTree.pair.injEq] at h; exact hne_hit h.2
    have h1 : obsThree (box1 (bNum 1) m2HitWork) = false := by
      apply obsThree_eq_false_of_ne
      · exact box1_ne_bNum _ _ 8
      · intro h; simp only [box1, BTree.pair.injEq] at h; exact hne_hit h.2
      · intro h; simp only [box1, BTree.pair.injEq] at h; exact opening_ne_b1 h.1.2.2.symm
    have hs1 : blockedGateMachine.Step hitStart (box1 (bNum 1) m2HitWork) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) m2HitWork
    have hs2 : blockedGateMachine.Step (box1 (bNum 1) m2HitWork) resetQuery :=
      gateComposite1_step_work m2HitWork_step
    rw [obsWord_step obsThree hs1, h0, obsWord_step obsThree hs2, h1, resetQuery,
        obsWord_reset1_any obsThree openingTree (obsThree_box1_blocking openingTree) (obsThree_box1_b2 openingTree),
        obsThree_reset1]
  have hsat_hit_plus :
      satisfies (ruleLTS blockedGateMachine) (fun _ => { x | obsPlus x = true }) reachAcceptFormula hitStart := by
    intro X hX
    have hs1 : blockedGateMachine.Step hitStart (box1 (bNum 1) m2HitWork) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inl ⟨rfl, rfl⟩)) m2HitWork
    have hs2 : blockedGateMachine.Step (box1 (bNum 1) m2HitWork) resetQuery :=
      gateComposite1_step_work m2HitWork_step
    have hq_acc : obsPlus resetQuery = true := by simp [obsPlus]
    have hqX : resetQuery ∈ X := hX resetQuery (Or.inl hq_acc)
    have h1X : box1 (bNum 1) m2HitWork ∈ X := hX _ (Or.inr ⟨resetQuery, hs2, hqX⟩)
    exact hX hitStart (Or.inr ⟨box1 (bNum 1) m2HitWork, hs1, h1X⟩)
  -- Helper: any tree with an all-false `obsWord P` does NOT satisfy `reachAcceptFormula` under `P`.
  have hnsat_allFalse : ∀ (P : BTree → Bool) (t : BTree),
      (∀ b ∈ obsWord P t, b = false) →
      ¬ satisfies (ruleLTS blockedGateMachine) (fun _ => { x | P x = true }) reachAcceptFormula t := by
    intro P t hallF hsat
    let Bad : Set BTree := { x | ∃ b ∈ obsWord P x, b = true }
    have hclosed : sat (ruleLTS blockedGateMachine)
        (Env.extend (fun _ : Fin 1 => { x | P x = true }) Bad) (.disj (.var 1) (.diamond () (.var 0))) ⊆ Bad := by
      intro x hx
      rcases hx with hacc | ⟨y, hstep, ⟨b, hb, rfl⟩⟩
      · refine ⟨true, ?_, rfl⟩
        have hh := obsWord_head? P x
        cases hw : obsWord P x with
        | nil => rw [hw] at hh; cases hh
        | cons b0 bs =>
            rw [hw] at hh
            have : b0 = P x := Option.some.inj hh
            rw [this, hacc]; exact List.mem_cons_self
      · refine ⟨true, ?_, rfl⟩
        rw [obsWord_step P hstep]
        exact List.mem_cons_of_mem _ hb
    obtain ⟨b, hb, rfl⟩ := hsat Bad hclosed
    exact Bool.false_ne_true (hallF true hb).symm
  refine ⟨h3_hit, h3_miss, hp_hit, hp_miss, hsat_hit_plus,
    hnsat_allFalse obsPlus missStart (by rw [hp_miss]; simp),
    hnsat_allFalse obsThree hitStart (by rw [h3_hit]; simp),
    by rw [hp_res]; rfl, by rw [hp_res]; rfl⟩

end Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient
