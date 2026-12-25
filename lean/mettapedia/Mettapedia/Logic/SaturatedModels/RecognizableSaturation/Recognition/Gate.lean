module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.MachineReflection
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.SelectionEffective

/-!
# Gated machines, and undecidability of recognition

We formalize two deterministic root-rewrite gate constructions combining a gate machine `G` and a
work machine `W` with a closed reset parameter `t`:

1. `gateComposite G W t n₀ n₁`: the direct 3-family enabling gate
   `B(g, w) → B(g', w)`, `B(a, w) → B(t, w')`, `B(a, uᵢ) → Oᵢ`,
   matching `clocked-gate-v1.json` rule-for-rule.
2. `gateComposite1 G W t n₀ n₁`: a single-reset-site normalized gate introducing one reset marker
   `R1(w) → B1(t, w)` so that `t` appears **exactly once** in the entire finite rule list, input
   clause list, and final clause list.

For both constructions we prove:
* preservation of `System.check` (`gateComposite_check`, `gateComposite1_check`), hence determinism
  and ground saturation under the fixed LPO order and explicit computable selection `effectiveSel`;
* the exact equivalence
  `Separable (gateComposite G W t n₀ n₁) ↔ (¬ G.Reach t G.out0 ∨ Separable W)`
  and identically for `gateComposite1`, covering every binary tree including malformed boxes,
  arbitrary permissions, stuck states, loops, and `t = G.out0`;
* the difference between the least model and arbitrary computable models
  (`gateComposite_least_model_noncomputable_while_computable_exists`): when `G = machine` and
  `¬ G.Reach t G.out0`, a computable model exists while the least data model still has a
  noncomputable `sep` predicate;
* complete kernel verification of all 27 observations of `clocked-gate-v1.json`, its revision
  sequence `2 → 1 → 3 → 2` at budgets `0..4`, and the concrete failure when the reset rule retains
  permission `0`;
* **Undecidability** (`queryGate_halting_complement`, `queryGate_no_partial_classifier`, `queryGate_inseparable_no_classifier`):
  on a fixed finite signature with bounded clause count (50 input / 59 final clauses), bounded
  variables (`< 8`), a single closed varying term, explicit computable selection `effectiveSel`,
  and every member promised satisfiable and ground-saturated, recognizing existence of a computable
  model is not decidable (and not even recursively enumerable, nor solvable by any partial algorithm
  total on the promised family).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Shifting variables by 1 -/

/-- Move every variable index in a pattern up by 1, freeing variable `0`. -/
def shift1 : BPat → BPat
  | .var n => .var (n + 1)
  | .leaf => .leaf
  | .pair a b => .pair (shift1 a) (shift1 b)

theorem shift1_subst (θ : ℕ → BTree) : ∀ p : BPat, (shift1 p).subst θ = p.subst fun n => θ (n + 1)
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by simp only [shift1, BPat.subst, shift1_subst θ a, shift1_subst θ b]

theorem shift1_clash : ∀ p q : BPat, (shift1 p).clash (shift1 q) = p.clash q
  | .pair a b, .pair c d => by simp only [shift1, BPat.clash, shift1_clash a c, shift1_clash b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf | .leaf, .var _ | .pair _ _, .var _ => rfl
  | .var _, _ => by simp only [shift1, BPat.clash]

theorem shift1_clash_tree : ∀ (p : BPat) (t : BTree), (shift1 p).clash (.ofTree t) = p.clash (.ofTree t)
  | .pair a b, .pair c d => by
      simp only [shift1, BPat.ofTree, BPat.clash, shift1_clash_tree a c, shift1_clash_tree b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf => rfl
  | .var _, _ => by simp only [shift1, BPat.clash]

theorem varsLt_shift1 {M : ℕ} : ∀ p : BPat, (shift1 p).varsLt (M + 1) = p.varsLt M
  | .var n => by simp [shift1, BPat.varsLt]
  | .leaf => rfl
  | .pair a b => by simp only [shift1, BPat.varsLt, varsLt_shift1 a, varsLt_shift1 b]

theorem varsLt_mono {M N : ℕ} (hMN : M ≤ N) : ∀ p : BPat, p.varsLt M = true → p.varsLt N = true
  | .var n, h => by simp only [BPat.varsLt, decide_eq_true_eq] at h ⊢; omega
  | .leaf, _ => rfl
  | .pair a b, h => by
      simp only [BPat.varsLt, Bool.and_eq_true] at h ⊢
      exact ⟨varsLt_mono hMN a h.1, varsLt_mono hMN b h.2⟩

theorem occurs_shift1_succ (n : ℕ) : ∀ p : BPat, (shift1 p).occurs (n + 1) = p.occurs n
  | .var m => by simp [shift1, BPat.occurs]
  | .leaf => rfl
  | .pair a b => by simp only [shift1, BPat.occurs, occurs_shift1_succ n a, occurs_shift1_succ n b]

theorem occurs_shift1_zero : ∀ p : BPat, (shift1 p).occurs 0 = false
  | .var m => by simp [shift1, BPat.occurs]
  | .leaf => rfl
  | .pair a b => by simp only [shift1, BPat.occurs, occurs_shift1_zero a, occurs_shift1_zero b, Bool.or_false]

/-! ## Box constructors and numeral disjointness -/

/-- Direct gate box `B(g, w) = pair(pair(leaf, g), w)`. -/
def box (g w : BTree) : BTree := .pair (.pair .leaf g) w

/-- Direct gate box pattern. -/
def pBox (g w : BPat) : BPat := .pair (.pair .leaf g) w

theorem pBox_subst (θ : ℕ → BTree) (g w : BPat) :
    (pBox g w).subst θ = box (g.subst θ) (w.subst θ) := rfl

theorem box_ne_bNum (g w : BTree) (n : ℕ) : box g w ≠ bNum n := by
  cases n with
  | zero => intro h; cases h
  | succ n => intro h; simp [box, bNum] at h

theorem pBox_clash_bNum (g w : BPat) (n : ℕ) : (pBox g w).clash (.ofTree (bNum n)) = true := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Single-site tagged box `B1(g, w) = pair(pair(leaf, pair(leaf, g)), w)`. -/
def box1 (g w : BTree) : BTree := .pair (.pair .leaf (.pair .leaf g)) w

/-- Single-site reset tag `R1(w) = pair(pair(leaf, leaf), w)`. -/
def reset1 (w : BTree) : BTree := .pair (.pair .leaf .leaf) w

/-- Pattern constructors for the single-site normalized gate. -/
def pBox1 (g w : BPat) : BPat := .pair (.pair .leaf (.pair .leaf g)) w
def pReset1 (w : BPat) : BPat := .pair (.pair .leaf .leaf) w

theorem pBox1_subst (θ : ℕ → BTree) (g w : BPat) :
    (pBox1 g w).subst θ = box1 (g.subst θ) (w.subst θ) := rfl

theorem pReset1_subst (θ : ℕ → BTree) (w : BPat) :
    (pReset1 w).subst θ = reset1 (w.subst θ) := rfl

theorem box1_ne_bNum (g w : BTree) (n : ℕ) : box1 g w ≠ bNum n := by
  cases n with
  | zero => intro h; cases h
  | succ n => intro h; simp [box1, bNum] at h

theorem reset1_ne_bNum (w : BTree) (n : ℕ) : reset1 w ≠ bNum n := by
  cases n with
  | zero => intro h; cases h
  | succ n => intro h; simp [reset1, bNum] at h

theorem box1_ne_reset1 (g w w' : BTree) : box1 g w ≠ reset1 w' := by
  intro h; simp [box1, reset1] at h

theorem pBox1_clash_bNum (g w : BPat) (n : ℕ) : (pBox1 g w).clash (.ofTree (bNum n)) = true := by
  cases n <;> rfl

theorem pReset1_clash_bNum (w : BPat) (n : ℕ) : (pReset1 w).clash (.ofTree (bNum n)) = true := by
  cases n <;> rfl

/-! ## The direct enabling gate: `gateComposite` -/

/-- Direct two-machine enabling gate:
* `B(g, w) → B(g', w)` for each gate rule `g → g'` in `G` (variables shifted by 1),
* `B(G.out0, w) → B(t, w')` for each work rule `w → w'` in `W`,
* `B(G.out0, W.out0) → bNum n₀` and `B(G.out0, W.out1) → bNum n₁`. -/
def gateComposite (G W : System) (t : BTree) (n₀ n₁ : ℕ) : System where
  rules :=
    G.rules.map (fun r => (pBox (shift1 r.1) (.var 0), pBox (shift1 r.2) (.var 0))) ++
    W.rules.map (fun r => (pBox (.ofTree G.out0) r.1, pBox (.ofTree t) r.2)) ++
    [(pBox (.ofTree G.out0) (.ofTree W.out0), .ofTree (bNum n₀)),
     (pBox (.ofTree G.out0) (.ofTree W.out1), .ofTree (bNum n₁))]
  out0 := bNum n₀
  out1 := bNum n₁

theorem gateComposite_check {G W : System} {Mg Mw n₀ n₁ : ℕ}
    (hG : G.check Mg = true) (hW : W.check Mw = true) (hne : n₀ ≠ n₁) (t : BTree) :
    (gateComposite G W t n₀ n₁).check (max (Mg + 1) Mw) = true := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hG hW ⊢
  obtain ⟨⟨⟨hGv, hGc⟩, hGo⟩, _⟩ := hG
  obtain ⟨⟨⟨hWv, hWc⟩, hWo⟩, hWne⟩ := hW
  have hMg : Mg + 1 ≤ max (Mg + 1) Mw := le_max_left _ _
  have hMw : Mw ≤ max (Mg + 1) Mw := le_max_right _ _
  have mem : ∀ r ∈ (gateComposite G W t n₀ n₁).rules,
      (∃ rg ∈ G.rules, r = (pBox (shift1 rg.1) (.var 0), pBox (shift1 rg.2) (.var 0))) ∨
      (∃ rw ∈ W.rules, r = (pBox (.ofTree G.out0) rw.1, pBox (.ofTree t) rw.2)) ∨
      r = (pBox (.ofTree G.out0) (.ofTree W.out0), .ofTree (bNum n₀)) ∨
      r = (pBox (.ofTree G.out0) (.ofTree W.out1), .ofTree (bNum n₁)) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨rg, hrg, rfl⟩ := List.mem_map.mp hr
        exact Or.inl ⟨rg, hrg, rfl⟩
      · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
        exact Or.inr (Or.inl ⟨rw, hrw, rfl⟩)
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using Or.inr (Or.inr hr)
  refine ⟨⟨⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩, fun r hr => ?_⟩,
    fun h => hne (bNum_injective h)⟩
  · rcases mem r hr with ⟨rg, hrg, rfl⟩ | ⟨rw, hrw, rfl⟩ | rfl | rfl
    · refine ⟨?_, fun x _ => ?_⟩
      · have h1 : (shift1 rg.2).varsLt (Mg + 1) = true := by
          rw [varsLt_shift1]; exact (hGv rg hrg).1
        simp only [pBox, BPat.varsLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, varsLt_mono hMg _ h1⟩, by omega⟩
      · cases x with
        | zero => exact Or.inr (by simp [pBox, BPat.occurs])
        | succ m =>
          rcases Bool.eq_false_or_eq_true (rg.2.occurs m) with ho | ho
          · refine Or.inr ?_
            rcases (hGv rg hrg).2 m (BPat.occurs_lt _ (hGv rg hrg).1 m ho) with h | h
            · rw [ho] at h; cases h
            · simp [pBox, BPat.occurs, occurs_shift1_succ, h]
          · exact Or.inl (by simp [pBox, BPat.occurs, occurs_shift1_succ, ho])
    · refine ⟨?_, fun x _ => ?_⟩
      · simp only [pBox, BPat.varsLt, Bool.and_eq_true]
        exact ⟨⟨trivial, varsLt_tree _ _⟩, varsLt_mono hMw _ (hWv rw hrw).1⟩
      · rcases Bool.eq_false_or_eq_true (rw.2.occurs x) with ho | ho
        · refine Or.inr ?_
          rcases (hWv rw hrw).2 x (BPat.occurs_lt _ (hWv rw hrw).1 x ho) with h | h
          · rw [ho] at h; cases h
          · simp [pBox, BPat.occurs, h]
        · exact Or.inl (by simp [pBox, BPat.occurs, occurs_tree, ho])
    · exact ⟨varsLt_tree _ _, fun x _ => Or.inl (by simp [occurs_tree])⟩
    · exact ⟨varsLt_tree _ _, fun x _ => Or.inl (by simp [occurs_tree])⟩
  · rcases mem r hr with ⟨rg, hrg, rfl⟩ | ⟨rw, hrw, rfl⟩ | rfl | rfl <;>
      rcases mem r' hr' with ⟨rg', hrg', rfl⟩ | ⟨rw', hrw', rfl⟩ | rfl | rfl
    · rcases hGc rg hrg rg' hrg' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [pBox, BPat.clash, shift1_clash, hc])
    · exact Or.inr (by simp [pBox, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · rcases hWc rw hrw rw' hrw' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [pBox, BPat.clash, hc])
    · exact Or.inr (by simp [pBox, BPat.clash, (hWo rw hrw).1])
    · exact Or.inr (by simp [pBox, BPat.clash, (hWo rw hrw).2])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_comm _ rw'.1, (hWo rw' hrw').1])
    · exact Or.inl rfl
    · exact Or.inr (by simp [pBox, BPat.clash, clash_trees hWne])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_comm _ rw'.1, (hWo rw' hrw').2])
    · exact Or.inr (by simp [pBox, BPat.clash, clash_trees (Ne.symm hWne)])
    · exact Or.inl rfl
  · rcases mem r hr with ⟨rg, _, rfl⟩ | ⟨rw, _, rfl⟩ | rfl | rfl <;>
      exact ⟨pBox_clash_bNum _ _ n₀, pBox_clash_bNum _ _ n₁⟩

section GateCompositeSemantics

variable {G W : System} {t : BTree} {n₀ n₁ : ℕ}

theorem gateComposite_step_gate {g g' : BTree} (h : G.Step g g') (w : BTree) :
    (gateComposite G W t n₀ n₁).Step (box g w) (box g' w) := by
  obtain ⟨rg, hrg, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨rg, hrg, rfl⟩)),
    fun | 0 => w | n + 1 => θ n, ?_, ?_⟩ <;>
    simp only [pBox, box, BPat.subst, shift1_subst]

theorem gateComposite_step_work {w w' : BTree} (h : W.Step w w') :
    (gateComposite G W t n₀ n₁).Step (box G.out0 w) (box t w') := by
  obtain ⟨rw, hrw, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨rw, hrw, rfl⟩)),
    θ, ?_, ?_⟩ <;>
    simp only [pBox, box, BPat.subst, BPat.ofTree_subst]

theorem gateComposite_step_out0 :
    (gateComposite G W t n₀ n₁).Step (box G.out0 W.out0) (bNum n₀) :=
  ⟨_, List.mem_append_right _ List.mem_cons_self, fun _ => .leaf,
    by simp [pBox, box, BPat.subst, BPat.ofTree_subst],
    by simp [BPat.ofTree_subst]⟩

theorem gateComposite_step_out1 :
    (gateComposite G W t n₀ n₁).Step (box G.out0 W.out1) (bNum n₁) :=
  ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ => .leaf,
    by simp [pBox, box, BPat.subst, BPat.ofTree_subst],
    by simp [BPat.ofTree_subst]⟩

/-- Only boxed configurations make steps in `gateComposite`. -/
theorem gateComposite_step_form {x y : BTree} (h : (gateComposite G W t n₀ n₁).Step x y) :
    ∃ g w, x = box g w := by
  obtain ⟨r, hr, θ, rfl, _⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Exact step inversion on boxed states. -/
theorem gateComposite_step_cases {g w y : BTree}
    (h : (gateComposite G W t n₀ n₁).Step (box g w) y) :
    (∃ g', G.Step g g' ∧ y = box g' w) ∨
    (g = G.out0 ∧ ∃ w', W.Step w w' ∧ y = box t w') ∨
    (g = G.out0 ∧ w = W.out0 ∧ y = bNum n₀) ∨
    (g = G.out0 ∧ w = W.out1 ∧ y = bNum n₁) := by
  obtain ⟨r, hr, θ, hx, rfl⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨rg, hrg, rfl⟩ := List.mem_map.mp hr
      simp only [pBox, box, BPat.subst, shift1_subst, BTree.pair.injEq] at hx
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hx
      exact Or.inl ⟨_, ⟨rg, hrg, fun n => θ (n + 1), rfl, rfl⟩,
        by simp only [pBox, box, BPat.subst, shift1_subst]⟩
    · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
      simp only [pBox, box, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inl ⟨rfl, _, ⟨rw, hrw, θ, rfl, rfl⟩,
        by simp only [pBox, box, BPat.subst, BPat.ofTree_subst]⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [pBox, box, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
    · obtain ⟨⟨_, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, BPat.ofTree_subst θ (bNum n₀)⟩))
    · obtain ⟨⟨_, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, BPat.ofTree_subst θ (bNum n₁)⟩))

/-- Any run of `gateComposite` from `box g w` to `bNum n₀` (or `bNum n₁`) projects onto a run of
`W` from `w` to `W.out0` (or `W.out1`). -/
theorem gateComposite_reach_out_proj (hne : n₀ ≠ n₁) :
    ∀ {x y : BTree}, ReflTransGen (gateComposite G W t n₀ n₁).Step x y →
      ∀ g w, x = box g w →
        (y = bNum n₀ → ReflTransGen W.Step w W.out0) ∧
        (y = bNum n₁ → ReflTransGen W.Step w W.out1) := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    intro g w hx
    exact ⟨fun hy => absurd (hx.symm.trans hy) (box_ne_bNum g w n₀),
           fun hy => absurd (hx.symm.trans hy) (box_ne_bNum g w n₁)⟩
  | @head a b hab hby ih =>
    intro g w rfl
    rcases gateComposite_step_cases hab with
      ⟨g', _, rfl⟩ | ⟨rfl, w', hww', rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ih g' w rfl
    · have ⟨h0, h1⟩ := ih t w' rfl
      exact ⟨fun hy => .head hww' (h0 hy), fun hy => .head hww' (h1 hy)⟩
    · have hstuck : ∀ z, ¬ (gateComposite G W t n₀ n₁).Step (bNum n₀) z := fun z hs => by
        obtain ⟨g', w', hbox⟩ := gateComposite_step_form hs
        exact box_ne_bNum g' w' n₀ hbox.symm
      have hy0 : y = bNum n₀ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (hstuck _)
      exact ⟨fun _ => .refl, fun hy1 => absurd (bNum_injective (hy0.symm.trans hy1)) hne⟩
    · have hstuck : ∀ z, ¬ (gateComposite G W t n₀ n₁).Step (bNum n₁) z := fun z hs => by
        obtain ⟨g', w', hbox⟩ := gateComposite_step_form hs
        exact box_ne_bNum g' w' n₁ hbox.symm
      have hy1 : y = bNum n₁ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (hstuck _)
      exact ⟨fun hy0 => absurd (bNum_injective (hy0.symm.trans hy1)) hne, fun _ => .refl⟩

/-- If `¬ ReflTransGen G.Step g G.out0`, then `box g w` can never reach any `bNum n`. -/
theorem gateComposite_blocked_silent :
    ∀ {x y : BTree}, ReflTransGen (gateComposite G W t n₀ n₁).Step x y →
      ∀ g w n, x = box g w → ¬ ReflTransGen G.Step g G.out0 → y ≠ bNum n := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    intro g w n rfl _
    exact box_ne_bNum g w n
  | @head a b hab _ ih =>
    intro g w n rfl hno
    rcases gateComposite_step_cases hab with
      ⟨g', hgg', rfl⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact ih g' w n rfl fun hreach => hno (.head hgg' hreach)
    · exact absurd .refl hno
    · exact absurd .refl hno
    · exact absurd .refl hno

/-- When `¬ ReflTransGen G.Step t G.out0`, a boxed configuration `box g w` reaches `bNum nᵢ`
**only** if `w` is already terminal `W.outᵢ` and `g` reaches `G.out0`. -/
theorem gateComposite_closed_only_terminal (hne : n₀ ≠ n₁) (hno : ¬ ReflTransGen G.Step t G.out0) :
    ∀ {x y : BTree}, ReflTransGen (gateComposite G W t n₀ n₁).Step x y →
      ∀ g w, x = box g w →
        (y = bNum n₀ → w = W.out0 ∧ ReflTransGen G.Step g G.out0) ∧
        (y = bNum n₁ → w = W.out1 ∧ ReflTransGen G.Step g G.out0) := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    intro g w rfl
    exact ⟨fun hy => absurd hy (box_ne_bNum g w n₀), fun hy => absurd hy (box_ne_bNum g w n₁)⟩
  | @head a b hab hby ih =>
    intro g w rfl
    rcases gateComposite_step_cases hab with
      ⟨g', hgg', rfl⟩ | ⟨rfl, w', _, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have ⟨h0, h1⟩ := ih g' w rfl
      exact ⟨fun hy => let ⟨hw, hg⟩ := h0 hy; ⟨hw, .head hgg' hg⟩,
             fun hy => let ⟨hw, hg⟩ := h1 hy; ⟨hw, .head hgg' hg⟩⟩
    · exact ⟨fun hy => absurd hy (gateComposite_blocked_silent hby t w' n₀ rfl hno),
             fun hy => absurd hy (gateComposite_blocked_silent hby t w' n₁ rfl hno)⟩
    · have hstuck : ∀ z, ¬ (gateComposite G W t n₀ n₁).Step (bNum n₀) z := fun z hs => by
        obtain ⟨g', w', hbox⟩ := gateComposite_step_form hs
        exact box_ne_bNum g' w' n₀ hbox.symm
      have hy0 : y = bNum n₀ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (hstuck _)
      exact ⟨fun _ => ⟨rfl, .refl⟩,
             fun hy1 => absurd (bNum_injective (hy0.symm.trans hy1)) hne⟩
    · have hstuck : ∀ z, ¬ (gateComposite G W t n₀ n₁).Step (bNum n₁) z := fun z hs => by
        obtain ⟨g', w', hbox⟩ := gateComposite_step_form hs
        exact box_ne_bNum g' w' n₁ hbox.symm
      have hy1 : y = bNum n₁ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (hstuck _)
      exact ⟨fun hy0 => absurd (bNum_injective (hy0.symm.trans hy1)) hne,
             fun _ => ⟨rfl, .refl⟩⟩

/-- Lifting gate steps to boxed configurations. -/
theorem gateComposite_lift_gate {g g' : BTree} (hr : ReflTransGen G.Step g g') (w : BTree) :
    ReflTransGen (gateComposite G W t n₀ n₁).Step (box g w) (box g' w) := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (gateComposite_step_gate hstep w) ih

/-- When the gate opens from `t`, every `W`-run from `w` to `w'` lifts to `box t w →* box t w'`. -/
theorem gateComposite_sim_work (hopen : ReflTransGen G.Step t G.out0)
    {w w' : BTree} (hr : ReflTransGen W.Step w w') :
    ReflTransGen (gateComposite G W t n₀ n₁).Step (box t w) (box t w') := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih =>
    exact (gateComposite_lift_gate hopen _).trans (.head (gateComposite_step_work hstep) ih)

/-- **Exact characterization of separability for `gateComposite`**, covering every tree
(malformed boxes, arbitrary permissions, loops, stuck states, zero steps, and `t = G.out0`). -/
theorem gateComposite_separable_iff {Mg Mw : ℕ}
    (hG : G.check Mg = true) (hW : W.check Mw = true) (hne : n₀ ≠ n₁) :
    Separable (gateComposite G W t n₀ n₁) ↔ (¬ G.Reach t G.out0 ∨ Separable W) := by
  have hGd : G.Deterministic := System.deterministic_of_check hG
  have hWd : W.Deterministic := System.deterministic_of_check hW
  have hCd : (gateComposite G W t n₀ n₁).Deterministic :=
    System.deterministic_of_check (gateComposite_check hG hW hne t)
  constructor
  · intro hsep
    by_cases hopen : G.Reach t G.out0
    · right
      have hopen' : ReflTransGen G.Step t G.out0 := hGd.reach_iff.mp hopen
      obtain ⟨R, hR, hR0, hR1⟩ := hsep
      obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hR
      have hbox : Primrec (fun w : BTree => box t w) :=
        primrec_pair.comp (Primrec.const (BTree.pair .leaf t)) Primrec.id
      refine ⟨fun w => R (box t w),
        ComputablePred.computable_iff.mpr ⟨fun w => f (box t w), hf.comp hbox.to_comp,
          by funext w; exact congrFun hfe (box t w)⟩,
        fun w hw => ?_, fun w hw => ?_⟩
      · have hrun := (gateComposite_sim_work (n₀ := n₀) (n₁ := n₁) hopen'
          (hWd.reach_iff.mp hw)).trans
          ((gateComposite_lift_gate hopen' W.out0).trans (.single gateComposite_step_out0))
        exact hR0 _ (hCd.reach_iff.mpr hrun)
      · have hrun := (gateComposite_sim_work (n₀ := n₀) (n₁ := n₁) hopen'
          (hWd.reach_iff.mp hw)).trans
          ((gateComposite_lift_gate hopen' W.out1).trans (.single gateComposite_step_out1))
        exact hR1 _ (hCd.reach_iff.mpr hrun)
    · exact Or.inl hopen
  · rintro (hclosed | ⟨Rw, hRw, hRw0, hRw1⟩)
    · -- Gate never opens from `t`: simple payload-and-literal separator.
      have hno : ¬ ReflTransGen G.Step t G.out0 := fun h => hclosed (hGd.reach_iff.mpr h)
      let dec : BTree → Bool := fun x =>
        decide (x = bNum n₀) ||
        match x with
        | .pair (.pair .leaf _) w => decide (w = W.out0)
        | _ => false
      have hdec : Primrec dec := by
        have hbox0 : Primrec (fun x : BTree =>
            decide (x ≠ .leaf) && decide (left x ≠ .leaf) &&
            decide (left (left x) = .leaf) && decide (right x = W.out0)) :=
          Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const BTree.leaf)).decide)
                (Primrec.not.comp (Primrec.eq.comp primrec_left (Primrec.const BTree.leaf)).decide))
              (Primrec.eq.comp (primrec_left.comp primrec_left) (Primrec.const BTree.leaf)).decide)
            (Primrec.eq.comp primrec_right (Primrec.const W.out0)).decide
        refine (Primrec.or.comp (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₀))).decide hbox0).of_eq ?_
        intro x
        cases x with
        | leaf => simp [dec, left, right]
        | pair a w =>
          cases a with
          | leaf => simp [dec, left, right]
          | pair a1 g =>
            cases a1 <;> simp [dec, left, right]
            rfl
      refine ⟨fun x => dec x = true,
        ComputablePred.computable_iff.mpr ⟨dec, hdec.to_comp, rfl⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hrun : ReflTransGen (gateComposite G W t n₀ n₁).Step x (bNum n₀) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl => simp [dec]
        | head hab hrest =>
          obtain ⟨g, w, rfl⟩ := gateComposite_step_form hab
          have ⟨hw, _⟩ := (gateComposite_closed_only_terminal hne hno (.head hab hrest) g w rfl).1 rfl
          subst hw
          simp [dec, box]
      · have hrun : ReflTransGen (gateComposite G W t n₀ n₁).Step x (bNum n₁) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl =>
          simp only [dec, Bool.or_eq_true, decide_eq_true_eq, not_or]
          refine ⟨fun h => hne (bNum_injective h.symm), ?_⟩
          cases hbn : bNum n₁ with
          | leaf => simp
          | pair a w =>
            cases a with
            | leaf => simp
            | pair a1 g =>
              cases a1 with
              | pair _ _ => simp
              | leaf => exact absurd hbn.symm (box_ne_bNum g w n₁)
        | head hab hrest =>
          obtain ⟨g, w, rfl⟩ := gateComposite_step_form hab
          have ⟨hw, _⟩ := (gateComposite_closed_only_terminal hne hno (.head hab hrest) g w rfl).2 rfl
          subst hw
          simp only [dec, box, Bool.or_eq_true, decide_eq_true_eq, not_or]
          exact ⟨box_ne_bNum g W.out1 n₀, hWd.ne.symm⟩
    · -- `W` is separable: project onto payload `w` for boxed states, handle literal outputs directly.
      obtain ⟨fw, hfw, hfwe⟩ := ComputablePred.computable_iff.mp hRw
      let dec : BTree → Bool := fun x =>
        if x = bNum n₀ then true
        else if x = bNum n₁ then false
        else match x with
          | .pair (.pair .leaf _) w => fw w
          | _ => false
      let isBox : BTree → Bool := fun x =>
        decide (x ≠ .leaf) && decide (left x ≠ .leaf) && decide (left (left x) = .leaf)
      have hdec : Computable dec := by
        have hisBox : Primrec isBox :=
          Primrec.and.comp
            (Primrec.and.comp
              (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const BTree.leaf)).decide)
              (Primrec.not.comp (Primrec.eq.comp primrec_left (Primrec.const BTree.leaf)).decide))
            (Primrec.eq.comp (primrec_left.comp primrec_left) (Primrec.const BTree.leaf)).decide
        have hcomp : Computable fun x : BTree =>
            cond (decide (x = bNum n₀)) true
              (cond (decide (x = bNum n₁)) false
                (cond (isBox x) (fw (right x)) false)) :=
          Computable.cond (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₀))).decide.to_comp
            (Computable.const true)
            (Computable.cond (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₁))).decide.to_comp
              (Computable.const false)
              (Computable.cond hisBox.to_comp
                (hfw.comp primrec_right.to_comp) (Computable.const false)))
        refine hcomp.of_eq fun x => ?_
        by_cases h0 : x = bNum n₀
        · simp [dec, h0]
        · by_cases h1 : x = bNum n₁
          · simp [dec, h1]
          · simp only [dec, h0, h1, decide_false, Bool.cond_false, ↓reduceIte]
            cases x with
            | leaf => simp [isBox, left]
            | pair a w =>
              cases a with
              | leaf => simp [isBox, left]
              | pair a1 g =>
                cases a1 <;> simp [isBox, left, right]
      refine ⟨fun x => dec x = true,
        ComputablePred.computable_iff.mpr ⟨dec, hdec, rfl⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hrun : ReflTransGen (gateComposite G W t n₀ n₁).Step x (bNum n₀) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl => simp [dec]
        | head hab hrest =>
          obtain ⟨g, w, rfl⟩ := gateComposite_step_form hab
          have hw : W.Reach w W.out0 :=
            hWd.reach_iff.mpr ((gateComposite_reach_out_proj hne (.head hab hrest) g w rfl).1 rfl)
          have hfw_true : fw w = true := by
            have := congrFun hfwe w
            exact of_eq_true (eq_true (hRw0 w hw) ▸ this.symm)
          simp only [dec, box_ne_bNum g w n₀, box_ne_bNum g w n₁, ↓reduceIte]
          simpa [box] using hfw_true
      · have hrun : ReflTransGen (gateComposite G W t n₀ n₁).Step x (bNum n₁) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl =>
          have hne' : bNum n₁ ≠ bNum n₀ := fun h => hne (bNum_injective h.symm)
          simp [dec, hne']
        | head hab hrest =>
          obtain ⟨g, w, rfl⟩ := gateComposite_step_form hab
          have hw : W.Reach w W.out1 :=
            hWd.reach_iff.mpr ((gateComposite_reach_out_proj hne (.head hab hrest) g w rfl).2 rfl)
          have hfw_false : fw w ≠ true := by
            have := congrFun hfwe w
            intro ht
            exact hRw1 w hw (by rw [this]; exact ht)
          simp only [dec, box_ne_bNum g w n₀, box_ne_bNum g w n₁, ↓reduceIte]
          simpa [box] using hfw_false

/-- **Contrast between the least model and arbitrary computable models**:
when `G = machine`, `W = machine`, and `t = machine.out1` (so `¬ G.Reach t G.out0`),
a computable model **exists**, yet the least data model (`sep x ↔ Reach x out0`) still has a
noncomputable `sep` predicate (it decides the halting problem on boxed terminal payloads). -/
theorem gateComposite_least_model_noncomputable_while_computable_exists :
    let S := gateComposite machine machine machine.out1 8 9
    (∃ (I : Structure) (_ : Primcodable I.D), Theory S ⟨true, true, true⟩ I ∧ ComputableModel I) ∧
    (Theory S ⟨true, true, true⟩ (data S fun x => S.Reach x S.out0) ∧
      ¬ ComputablePred fun x => S.Reach x S.out0) := by
  have hm : machine.check 7 = true := by decide
  have hS_check : (gateComposite machine machine machine.out1 8 9).check (max (7 + 1) 7) = true :=
    gateComposite_check hm hm (by decide) machine.out1
  have hSd : (gateComposite machine machine machine.out1 8 9).Deterministic :=
    System.deterministic_of_check hS_check
  have hno : ¬ machine.Reach machine.out1 machine.out0 := fun h =>
    machine_deterministic.not_both h ⟨0, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (computable_model_iff hSd true).mpr
      ((gateComposite_separable_iff hm hm (by decide)).mpr (Or.inl hno))
  · exact (data_theory_iff hSd ⟨true, true, true⟩ _).mpr
      ⟨fun _ _ h => h, fun _ _ h1 h0 => hSd.not_both h0 h1⟩
  · intro hcomp
    obtain ⟨cH, hcH⟩ := exists_cHalt
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hcomp
    have hmap : Primrec (fun e : ℕ => box (query cH e) machine.out0) :=
      primrec_pair.comp (primrec_pair.comp (Primrec.const BTree.leaf) (primrec_query cH))
        (Primrec.const machine.out0)
    have hnotU : ComputablePred fun e => ¬ (U e).Dom := by
      refine ComputablePred.computable_iff.mpr ⟨fun e => !(f (box (query cH e) machine.out0)),
        Primrec.not.to_comp.comp (hf.comp hmap.to_comp), ?_⟩
      funext e
      have hreach_iff : (gateComposite machine machine machine.out1 8 9).Reach
          (box (query cH e) machine.out0) (bNum 8) ↔ (U e).Dom := by
        rw [← (hcH e).1]
        constructor
        · intro hr
          have hno' : ¬ ReflTransGen machine.Step machine.out1 machine.out0 :=
            fun h => hno (machine_deterministic.reach_iff.mpr h)
          have ⟨_, hg⟩ := (gateComposite_closed_only_terminal (W := machine) (by decide) hno'
            (hSd.reach_iff.mp hr) (query cH e) machine.out0 rfl).1 rfl
          exact machine_deterministic.reach_iff.mpr hg
        · intro hg
          exact hSd.reach_iff.mpr
            ((gateComposite_lift_gate (machine_deterministic.reach_iff.mp hg) machine.out0).trans
              (.single gateComposite_step_out0))
      have hfe_e : (gateComposite machine machine machine.out1 8 9).Reach
          (box (query cH e) machine.out0) (bNum 8) = (f (box (query cH e) machine.out0) = true) :=
        congrFun hfe (box (query cH e) machine.out0)
      apply propext
      rw [← hreach_iff, hfe_e]
      cases hf_val : f (box (query cH e) machine.out0) <;> simp [hf_val]
    exact not_computablePred_not_U_dom hnotU

end GateCompositeSemantics

/-! ## The gate with a single reset site: `gateComposite1` -/

/-- Single-reset-site enabling gate:
* `B1(g, w) → B1(g', w)` for each gate rule `g → g'` in `G`,
* `B1(G.out0, w) → R1(w')` for each work rule `w → w'` in `W` (no occurrence of `t`),
* `R1(w) → B1(t, w)` (the **single** rule mentioning `t`),
* `B1(G.out0, W.out0) → bNum n₀` and `B1(G.out0, W.out1) → bNum n₁`. -/
def gateComposite1 (G W : System) (t : BTree) (n₀ n₁ : ℕ) : System where
  rules :=
    G.rules.map (fun r => (pBox1 (shift1 r.1) (.var 0), pBox1 (shift1 r.2) (.var 0))) ++
    W.rules.map (fun r => (pBox1 (.ofTree G.out0) r.1, pReset1 r.2)) ++
    [(pReset1 (.var 0), pBox1 (.ofTree t) (.var 0)),
     (pBox1 (.ofTree G.out0) (.ofTree W.out0), .ofTree (bNum n₀)),
     (pBox1 (.ofTree G.out0) (.ofTree W.out1), .ofTree (bNum n₁))]
  out0 := bNum n₀
  out1 := bNum n₁

theorem gateComposite1_check {G W : System} {Mg Mw n₀ n₁ : ℕ}
    (hG : G.check Mg = true) (hW : W.check Mw = true) (hne : n₀ ≠ n₁) (t : BTree) :
    (gateComposite1 G W t n₀ n₁).check (max (Mg + 1) Mw) = true := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hG hW ⊢
  obtain ⟨⟨⟨hGv, hGc⟩, hGo⟩, _⟩ := hG
  obtain ⟨⟨⟨hWv, hWc⟩, hWo⟩, hWne⟩ := hW
  have hMg : Mg + 1 ≤ max (Mg + 1) Mw := le_max_left _ _
  have hMw : Mw ≤ max (Mg + 1) Mw := le_max_right _ _
  have mem : ∀ r ∈ (gateComposite1 G W t n₀ n₁).rules,
      (∃ rg ∈ G.rules, r = (pBox1 (shift1 rg.1) (.var 0), pBox1 (shift1 rg.2) (.var 0))) ∨
      (∃ rw ∈ W.rules, r = (pBox1 (.ofTree G.out0) rw.1, pReset1 rw.2)) ∨
      r = (pReset1 (.var 0), pBox1 (.ofTree t) (.var 0)) ∨
      r = (pBox1 (.ofTree G.out0) (.ofTree W.out0), .ofTree (bNum n₀)) ∨
      r = (pBox1 (.ofTree G.out0) (.ofTree W.out1), .ofTree (bNum n₁)) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨rg, hrg, rfl⟩ := List.mem_map.mp hr; exact Or.inl ⟨rg, hrg, rfl⟩
      · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr; exact Or.inr (Or.inl ⟨rw, hrw, rfl⟩)
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using Or.inr (Or.inr hr)
  refine ⟨⟨⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩, fun r hr => ?_⟩,
    fun h => hne (bNum_injective h)⟩
  · rcases mem r hr with ⟨rg, hrg, rfl⟩ | ⟨rw, hrw, rfl⟩ | rfl | rfl | rfl
    · refine ⟨?_, fun x _ => ?_⟩
      · have h1 : (shift1 rg.2).varsLt (Mg + 1) = true := by
          rw [varsLt_shift1]; exact (hGv rg hrg).1
        simp only [pBox1, BPat.varsLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, trivial, varsLt_mono hMg _ h1⟩, by omega⟩
      · cases x with
        | zero => exact Or.inr (by simp [pBox1, BPat.occurs])
        | succ m =>
          rcases Bool.eq_false_or_eq_true (rg.2.occurs m) with ho | ho
          · refine Or.inr ?_
            rcases (hGv rg hrg).2 m (BPat.occurs_lt _ (hGv rg hrg).1 m ho) with h | h
            · rw [ho] at h; cases h
            · simp [pBox1, BPat.occurs, occurs_shift1_succ, h]
          · exact Or.inl (by simp [pBox1, BPat.occurs, occurs_shift1_succ, ho])
    · refine ⟨?_, fun x _ => ?_⟩
      · simp only [pReset1, BPat.varsLt, Bool.and_eq_true]
        exact ⟨⟨trivial, trivial⟩, varsLt_mono hMw _ (hWv rw hrw).1⟩
      · rcases Bool.eq_false_or_eq_true (rw.2.occurs x) with ho | ho
        · refine Or.inr ?_
          rcases (hWv rw hrw).2 x (BPat.occurs_lt _ (hWv rw hrw).1 x ho) with h | h
          · rw [ho] at h; cases h
          · simp [pBox1, BPat.occurs, h]
        · exact Or.inl (by simp [pReset1, BPat.occurs, ho])
    · refine ⟨?_, fun x _ => ?_⟩
      · simp only [pBox1, BPat.varsLt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, trivial, varsLt_tree _ _⟩, by omega⟩
      · cases x with
        | zero => exact Or.inr (by simp [pReset1, BPat.occurs])
        | succ _ => exact Or.inl (by simp [pBox1, BPat.occurs, occurs_tree])
    · exact ⟨varsLt_tree _ _, fun x _ => Or.inl (by simp [occurs_tree])⟩
    · exact ⟨varsLt_tree _ _, fun x _ => Or.inl (by simp [occurs_tree])⟩
  · rcases mem r hr with ⟨rg, hrg, rfl⟩ | ⟨rw, hrw, rfl⟩ | rfl | rfl | rfl <;>
      rcases mem r' hr' with ⟨rg', hrg', rfl⟩ | ⟨rw', hrw', rfl⟩ | rfl | rfl | rfl
    · rcases hGc rg hrg rg' hrg' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [pBox1, BPat.clash, shift1_clash, hc])
    · exact Or.inr (by simp [pBox1, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox1, BPat.clash, shift1_clash_tree, (hGo rg hrg).1])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · rcases hWc rw hrw rw' hrw' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [pBox1, BPat.clash, hc])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, BPat.clash, (hWo rw hrw).1])
    · exact Or.inr (by simp [pBox1, BPat.clash, (hWo rw hrw).2])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inl rfl
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_comm _ rw'.1, (hWo rw' hrw').1])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inl rfl
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_trees hWne])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_comm _ (shift1 _), shift1_clash_tree, (hGo rg' hrg').1])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_comm _ rw'.1, (hWo rw' hrw').2])
    · exact Or.inr (by simp [pBox1, pReset1, BPat.clash])
    · exact Or.inr (by simp [pBox1, BPat.clash, clash_trees (Ne.symm hWne)])
    · exact Or.inl rfl
  · rcases mem r hr with ⟨rg, _, rfl⟩ | ⟨rw, _, rfl⟩ | rfl | rfl | rfl
    · exact ⟨pBox1_clash_bNum _ _ n₀, pBox1_clash_bNum _ _ n₁⟩
    · exact ⟨pBox1_clash_bNum _ _ n₀, pBox1_clash_bNum _ _ n₁⟩
    · exact ⟨pReset1_clash_bNum _ n₀, pReset1_clash_bNum _ n₁⟩
    · exact ⟨pBox1_clash_bNum _ _ n₀, pBox1_clash_bNum _ _ n₁⟩
    · exact ⟨pBox1_clash_bNum _ _ n₀, pBox1_clash_bNum _ _ n₁⟩

section GateComposite1Semantics

variable {G W : System} {t : BTree} {n₀ n₁ : ℕ}

theorem gateComposite1_step_gate {g g' : BTree} (h : G.Step g g') (w : BTree) :
    (gateComposite1 G W t n₀ n₁).Step (box1 g w) (box1 g' w) := by
  obtain ⟨rg, hrg, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨rg, hrg, rfl⟩)),
    fun | 0 => w | n + 1 => θ n, ?_, ?_⟩ <;>
    simp only [pBox1, box1, BPat.subst, shift1_subst]

theorem gateComposite1_step_work {w w' : BTree} (h : W.Step w w') :
    (gateComposite1 G W t n₀ n₁).Step (box1 G.out0 w) (reset1 w') := by
  obtain ⟨rw, hrw, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨rw, hrw, rfl⟩)),
    θ, ?_, ?_⟩ <;>
    simp only [pBox1, box1, pReset1, reset1, BPat.subst, BPat.ofTree_subst]

theorem gateComposite1_step_reset (w : BTree) :
    (gateComposite1 G W t n₀ n₁).Step (reset1 w) (box1 t w) :=
  ⟨_, List.mem_append_right _ List.mem_cons_self, fun _ => w, rfl,
    by simp only [pBox1, box1, BPat.subst, BPat.ofTree_subst]⟩

theorem gateComposite1_step_out0 :
    (gateComposite1 G W t n₀ n₁).Step (box1 G.out0 W.out0) (bNum n₀) :=
  ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ => .leaf,
    by simp [pBox1, box1, BPat.subst, BPat.ofTree_subst],
    by simp [BPat.ofTree_subst]⟩

theorem gateComposite1_step_out1 :
    (gateComposite1 G W t n₀ n₁).Step (box1 G.out0 W.out1) (bNum n₁) :=
  ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun _ => .leaf,
    by simp [pBox1, box1, BPat.subst, BPat.ofTree_subst],
    by simp [BPat.ofTree_subst]⟩

theorem gateComposite1_step_form {x y : BTree} (h : (gateComposite1 G W t n₀ n₁).Step x y) :
    (∃ g w, x = box1 g w) ∨ (∃ w, x = reset1 w) := by
  obtain ⟨r, hr, θ, rfl, _⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact Or.inl ⟨_, _, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact Or.inl ⟨_, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩

theorem gateComposite1_step_box1_cases {g w y : BTree}
    (h : (gateComposite1 G W t n₀ n₁).Step (box1 g w) y) :
    (∃ g', G.Step g g' ∧ y = box1 g' w) ∨
    (g = G.out0 ∧ ∃ w', W.Step w w' ∧ y = reset1 w') ∨
    (g = G.out0 ∧ w = W.out0 ∧ y = bNum n₀) ∨
    (g = G.out0 ∧ w = W.out1 ∧ y = bNum n₁) := by
  obtain ⟨r, hr, θ, hx, rfl⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨rg, hrg, rfl⟩ := List.mem_map.mp hr
      simp only [pBox1, box1, BPat.subst, shift1_subst, BTree.pair.injEq] at hx
      obtain ⟨⟨_, _, rfl⟩, rfl⟩ := hx
      exact Or.inl ⟨_, ⟨rg, hrg, fun n => θ (n + 1), rfl, rfl⟩,
        by simp only [pBox1, box1, BPat.subst, shift1_subst]⟩
    · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
      simp only [pBox1, box1, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
      obtain ⟨⟨_, _, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inl ⟨rfl, _, ⟨rw, hrw, θ, rfl, rfl⟩, rfl⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [pBox1, pReset1, box1, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
    · exact absurd hx.1.2 (by simp)
    · obtain ⟨⟨_, _, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, BPat.ofTree_subst θ (bNum n₀)⟩))
    · obtain ⟨⟨_, _, rfl⟩, rfl⟩ := hx
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, BPat.ofTree_subst θ (bNum n₁)⟩))

theorem gateComposite1_step_reset1_cases {w y : BTree}
    (h : (gateComposite1 G W t n₀ n₁).Step (reset1 w) y) : y = box1 t w := by
  obtain ⟨r, hr, θ, hx, rfl⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp [pBox1, reset1, BPat.subst] at hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp [pBox1, reset1, BPat.subst] at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [pReset1, reset1, BPat.subst, BTree.pair.injEq] at hx
      rcases hx with ⟨_, rfl⟩
      simp [pBox1, box1, BPat.subst, BPat.ofTree_subst]
    · simp [pBox1, reset1, BPat.subst] at hx
    · simp [pBox1, reset1, BPat.subst] at hx

private theorem gateComposite1_stuck_bNum (n : ℕ) (z : BTree) :
    ¬ (gateComposite1 G W t n₀ n₁).Step (bNum n) z := fun hs => by
  rcases gateComposite1_step_form hs with ⟨g, w, h⟩ | ⟨w, h⟩
  · exact box1_ne_bNum g w n h.symm
  · exact reset1_ne_bNum w n h.symm

theorem gateComposite1_reach_out_proj (hne : n₀ ≠ n₁) :
    ∀ {x y : BTree}, ReflTransGen (gateComposite1 G W t n₀ n₁).Step x y →
      (∀ g w, x = box1 g w →
        (y = bNum n₀ → ReflTransGen W.Step w W.out0) ∧
        (y = bNum n₁ → ReflTransGen W.Step w W.out1)) ∧
      (∀ w, x = reset1 w →
        (y = bNum n₀ → ReflTransGen W.Step w W.out0) ∧
        (y = bNum n₁ → ReflTransGen W.Step w W.out1)) := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨fun g w hx => ⟨fun hy => absurd (hx.symm.trans hy) (box1_ne_bNum g w n₀),
                          fun hy => absurd (hx.symm.trans hy) (box1_ne_bNum g w n₁)⟩,
           fun w hx => ⟨fun hy => absurd (hx.symm.trans hy) (reset1_ne_bNum w n₀),
                        fun hy => absurd (hx.symm.trans hy) (reset1_ne_bNum w n₁)⟩⟩
  | @head a b hab hby ih =>
    constructor
    · intro g w rfl
      rcases gateComposite1_step_box1_cases hab with
        ⟨g', _, rfl⟩ | ⟨rfl, w', hww', rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ih.1 g' w rfl
      · have ⟨h0, h1⟩ := ih.2 w' rfl
        exact ⟨fun hy => .head hww' (h0 hy), fun hy => .head hww' (h1 hy)⟩
      · have hy0 : y = bNum n₀ := by
          cases hby using ReflTransGen.head_induction_on with
          | refl => rfl
          | head hstep _ => exact absurd hstep (gateComposite1_stuck_bNum n₀ _)
        exact ⟨fun _ => .refl, fun hy1 => absurd (bNum_injective (hy0.symm.trans hy1)) hne⟩
      · have hy1 : y = bNum n₁ := by
          cases hby using ReflTransGen.head_induction_on with
          | refl => rfl
          | head hstep _ => exact absurd hstep (gateComposite1_stuck_bNum n₁ _)
        exact ⟨fun hy0 => absurd (bNum_injective (hy0.symm.trans hy1)) hne, fun _ => .refl⟩
    · intro w rfl
      have hb : b = box1 t w := gateComposite1_step_reset1_cases hab
      subst hb
      exact ih.1 t w rfl

theorem gateComposite1_blocked_silent (hno : ¬ ReflTransGen G.Step t G.out0) :
    ∀ {x y : BTree}, ReflTransGen (gateComposite1 G W t n₀ n₁).Step x y →
      (∀ g w n, x = box1 g w → ¬ ReflTransGen G.Step g G.out0 → y ≠ bNum n) ∧
      (∀ w n, x = reset1 w → y ≠ bNum n) := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨fun g w n hx _ => hx.symm ▸ box1_ne_bNum g w n,
           fun w n hx => hx.symm ▸ reset1_ne_bNum w n⟩
  | @head a b hab _ ih =>
    constructor
    · intro g w n rfl hnog
      rcases gateComposite1_step_box1_cases hab with
        ⟨g', hgg', rfl⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact ih.1 g' w n rfl fun hr => hnog (.head hgg' hr)
      · exact absurd .refl hnog
      · exact absurd .refl hnog
      · exact absurd .refl hnog
    · intro w n rfl
      have hb : b = box1 t w := gateComposite1_step_reset1_cases hab
      subst hb
      exact ih.1 t w n rfl hno

theorem gateComposite1_closed_only_terminal (hne : n₀ ≠ n₁) (hno : ¬ ReflTransGen G.Step t G.out0) :
    ∀ {x y : BTree}, ReflTransGen (gateComposite1 G W t n₀ n₁).Step x y →
      ∀ g w, x = box1 g w →
        (y = bNum n₀ → w = W.out0 ∧ ReflTransGen G.Step g G.out0) ∧
        (y = bNum n₁ → w = W.out1 ∧ ReflTransGen G.Step g G.out0) := by
  intro x y hr
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    intro g w rfl
    exact ⟨fun hy => absurd hy (box1_ne_bNum g w n₀), fun hy => absurd hy (box1_ne_bNum g w n₁)⟩
  | @head a b hab hby ih =>
    intro g w rfl
    rcases gateComposite1_step_box1_cases hab with
      ⟨g', hgg', rfl⟩ | ⟨rfl, w', _, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have ⟨h0, h1⟩ := ih g' w rfl
      exact ⟨fun hy => let ⟨hw, hg⟩ := h0 hy; ⟨hw, .head hgg' hg⟩,
             fun hy => let ⟨hw, hg⟩ := h1 hy; ⟨hw, .head hgg' hg⟩⟩
    · exact ⟨fun hy => absurd hy ((gateComposite1_blocked_silent hno hby).2 w' n₀ rfl),
             fun hy => absurd hy ((gateComposite1_blocked_silent hno hby).2 w' n₁ rfl)⟩
    · have hy0 : y = bNum n₀ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (gateComposite1_stuck_bNum n₀ _)
      exact ⟨fun _ => ⟨rfl, .refl⟩,
             fun hy1 => absurd (bNum_injective (hy0.symm.trans hy1)) hne⟩
    · have hy1 : y = bNum n₁ := by
        cases hby using ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ => exact absurd hstep (gateComposite1_stuck_bNum n₁ _)
      exact ⟨fun hy0 => absurd (bNum_injective (hy0.symm.trans hy1)) hne,
             fun _ => ⟨rfl, .refl⟩⟩

theorem gateComposite1_lift_gate {g g' : BTree} (hr : ReflTransGen G.Step g g') (w : BTree) :
    ReflTransGen (gateComposite1 G W t n₀ n₁).Step (box1 g w) (box1 g' w) := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih => exact .head (gateComposite1_step_gate hstep w) ih

theorem gateComposite1_sim_work (hopen : ReflTransGen G.Step t G.out0)
    {w w' : BTree} (hr : ReflTransGen W.Step w w') :
    ReflTransGen (gateComposite1 G W t n₀ n₁).Step (box1 t w) (box1 t w') := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep _ ih =>
    exact (gateComposite1_lift_gate hopen _).trans
      (.head (gateComposite1_step_work hstep) (.head (gateComposite1_step_reset _) ih))

/-- **Exact characterization of separability for the single-reset-site gate `gateComposite1`.** -/
theorem gateComposite1_separable_iff {Mg Mw : ℕ}
    (hG : G.check Mg = true) (hW : W.check Mw = true) (hne : n₀ ≠ n₁) :
    Separable (gateComposite1 G W t n₀ n₁) ↔ (¬ G.Reach t G.out0 ∨ Separable W) := by
  have hGd : G.Deterministic := System.deterministic_of_check hG
  have hWd : W.Deterministic := System.deterministic_of_check hW
  have hCd : (gateComposite1 G W t n₀ n₁).Deterministic :=
    System.deterministic_of_check (gateComposite1_check hG hW hne t)
  constructor
  · intro hsep
    by_cases hopen : G.Reach t G.out0
    · right
      have hopen' : ReflTransGen G.Step t G.out0 := hGd.reach_iff.mp hopen
      obtain ⟨R, hR, hR0, hR1⟩ := hsep
      obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hR
      have hbox : Primrec (fun w : BTree => box1 t w) :=
        primrec_pair.comp (Primrec.const (BTree.pair .leaf (.pair .leaf t))) Primrec.id
      refine ⟨fun w => R (box1 t w),
        ComputablePred.computable_iff.mpr ⟨fun w => f (box1 t w), hf.comp hbox.to_comp,
          by funext w; exact congrFun hfe (box1 t w)⟩,
        fun w hw => ?_, fun w hw => ?_⟩
      · have hrun := (gateComposite1_sim_work (n₀ := n₀) (n₁ := n₁) hopen'
          (hWd.reach_iff.mp hw)).trans
          ((gateComposite1_lift_gate hopen' W.out0).trans (.single gateComposite1_step_out0))
        exact hR0 _ (hCd.reach_iff.mpr hrun)
      · have hrun := (gateComposite1_sim_work (n₀ := n₀) (n₁ := n₁) hopen'
          (hWd.reach_iff.mp hw)).trans
          ((gateComposite1_lift_gate hopen' W.out1).trans (.single gateComposite1_step_out1))
        exact hR1 _ (hCd.reach_iff.mpr hrun)
    · exact Or.inl hopen
  · rintro (hclosed | ⟨Rw, hRw, hRw0, hRw1⟩)
    · have hno : ¬ ReflTransGen G.Step t G.out0 := fun h => hclosed (hGd.reach_iff.mpr h)
      let dec : BTree → Bool := fun x =>
        decide (x = bNum n₀) ||
        match x with
        | .pair (.pair .leaf (.pair .leaf _)) w => decide (w = W.out0)
        | _ => false
      have hdec : Primrec dec := by
        have hbox0 : Primrec (fun x : BTree =>
            decide (x ≠ .leaf) && decide (left x ≠ .leaf) &&
            decide (left (left x) = .leaf) && decide (right (left x) ≠ .leaf) &&
            decide (left (right (left x)) = .leaf) && decide (right x = W.out0)) :=
          Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.and.comp
                  (Primrec.and.comp
                    (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const BTree.leaf)).decide)
                    (Primrec.not.comp (Primrec.eq.comp primrec_left (Primrec.const BTree.leaf)).decide))
                  (Primrec.eq.comp (primrec_left.comp primrec_left) (Primrec.const BTree.leaf)).decide)
                (Primrec.not.comp (Primrec.eq.comp (primrec_right.comp primrec_left) (Primrec.const BTree.leaf)).decide))
              (Primrec.eq.comp (primrec_left.comp (primrec_right.comp primrec_left)) (Primrec.const BTree.leaf)).decide)
            (Primrec.eq.comp primrec_right (Primrec.const W.out0)).decide
        refine (Primrec.or.comp (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₀))).decide hbox0).of_eq ?_
        intro x
        cases x with
        | leaf => simp [dec, left, right]
        | pair a w =>
          cases a with
          | leaf => simp [dec, left, right]
          | pair a1 a2 =>
            cases a1 with
            | pair _ _ => simp [dec, left, right]
            | leaf =>
              cases a2 with
              | leaf => simp [dec, left, right]
              | pair b1 g =>
                cases b1 <;> simp [dec, left, right]
                rfl
      refine ⟨fun x => dec x = true,
        ComputablePred.computable_iff.mpr ⟨dec, hdec.to_comp, rfl⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hrun : ReflTransGen (gateComposite1 G W t n₀ n₁).Step x (bNum n₀) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl => simp [dec]
        | head hab hrest =>
          rcases gateComposite1_step_form hab with ⟨g, w, rfl⟩ | ⟨w, rfl⟩
          · have ⟨hw, _⟩ := (gateComposite1_closed_only_terminal hne hno (.head hab hrest) g w rfl).1 rfl
            subst hw; simp [dec, box1]
          · exact absurd rfl ((gateComposite1_blocked_silent hno (.head hab hrest)).2 w n₀ rfl)
      · have hrun : ReflTransGen (gateComposite1 G W t n₀ n₁).Step x (bNum n₁) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl =>
          simp only [dec, Bool.or_eq_true, decide_eq_true_eq, not_or]
          refine ⟨fun h => hne (bNum_injective h.symm), ?_⟩
          cases hbn : bNum n₁ with
          | leaf => simp
          | pair a w =>
            cases a with
            | leaf => simp
            | pair a1 a2 =>
              cases a1 with
              | pair _ _ => simp
              | leaf =>
                cases a2 with
                | leaf => simp
                | pair b1 g =>
                  cases b1 with
                  | pair _ _ => simp
                  | leaf => exact absurd hbn.symm (box1_ne_bNum g w n₁)
        | head hab hrest =>
          rcases gateComposite1_step_form hab with ⟨g, w, rfl⟩ | ⟨w, rfl⟩
          · have ⟨hw, _⟩ := (gateComposite1_closed_only_terminal hne hno (.head hab hrest) g w rfl).2 rfl
            subst hw
            simp only [dec, box1, Bool.or_eq_true, decide_eq_true_eq, not_or]
            exact ⟨box1_ne_bNum g W.out1 n₀, hWd.ne.symm⟩
          · exact absurd rfl ((gateComposite1_blocked_silent hno (.head hab hrest)).2 w n₁ rfl)
    · obtain ⟨fw, hfw, hfwe⟩ := ComputablePred.computable_iff.mp hRw
      let dec : BTree → Bool := fun x =>
        if x = bNum n₀ then true
        else if x = bNum n₁ then false
        else match x with
          | .pair (.pair .leaf (.pair .leaf _)) w => fw w
          | .pair (.pair .leaf .leaf) w => fw w
          | _ => false
      let isActive : BTree → Bool := fun x =>
        decide (x ≠ .leaf) && decide (left x ≠ .leaf) &&
        decide (left (left x) = .leaf) &&
        (decide (right (left x) = .leaf) ||
          (decide (right (left x) ≠ .leaf) && decide (left (right (left x)) = .leaf)))
      have hdec : Computable dec := by
        have hisActive : Primrec isActive :=
          Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const BTree.leaf)).decide)
                (Primrec.not.comp (Primrec.eq.comp primrec_left (Primrec.const BTree.leaf)).decide))
              (Primrec.eq.comp (primrec_left.comp primrec_left) (Primrec.const BTree.leaf)).decide)
            (Primrec.or.comp
              (Primrec.eq.comp (primrec_right.comp primrec_left) (Primrec.const BTree.leaf)).decide
              (Primrec.and.comp
                (Primrec.not.comp (Primrec.eq.comp (primrec_right.comp primrec_left) (Primrec.const BTree.leaf)).decide)
                (Primrec.eq.comp (primrec_left.comp (primrec_right.comp primrec_left)) (Primrec.const BTree.leaf)).decide))
        have hcomp : Computable fun x : BTree =>
            cond (decide (x = bNum n₀)) true
              (cond (decide (x = bNum n₁)) false
                (cond (isActive x) (fw (right x)) false)) :=
          Computable.cond (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₀))).decide.to_comp
            (Computable.const true)
            (Computable.cond (Primrec.eq.comp Primrec.id (Primrec.const (bNum n₁))).decide.to_comp
              (Computable.const false)
              (Computable.cond hisActive.to_comp
                (hfw.comp primrec_right.to_comp) (Computable.const false)))
        refine hcomp.of_eq fun x => ?_
        by_cases h0 : x = bNum n₀
        · simp [dec, h0]
        · by_cases h1 : x = bNum n₁
          · simp [dec, h1]
          · simp only [dec, h0, h1, decide_false, Bool.cond_false, ↓reduceIte]
            cases x with
            | leaf => simp [isActive, left]
            | pair a w =>
              cases a with
              | leaf => simp [isActive, left]
              | pair a1 a2 =>
                cases a1 with
                | pair _ _ => simp [isActive, left]
                | leaf =>
                  cases a2 with
                  | leaf => simp [isActive, left, right]
                  | pair b1 g =>
                    cases b1 <;> simp [isActive, left, right]
      refine ⟨fun x => dec x = true,
        ComputablePred.computable_iff.mpr ⟨dec, hdec, rfl⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · have hrun : ReflTransGen (gateComposite1 G W t n₀ n₁).Step x (bNum n₀) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl => simp [dec]
        | head hab hrest =>
          rcases gateComposite1_step_form hab with ⟨g, w, rfl⟩ | ⟨w, rfl⟩
          · have hw : W.Reach w W.out0 :=
              hWd.reach_iff.mpr ((gateComposite1_reach_out_proj hne (.head hab hrest)).1 g w rfl |>.1 rfl)
            have hfw_true : fw w = true := by
              have := congrFun hfwe w; exact of_eq_true (eq_true (hRw0 w hw) ▸ this.symm)
            simp only [dec, box1_ne_bNum g w n₀, box1_ne_bNum g w n₁, ↓reduceIte]
            simpa [box1] using hfw_true
          · have hw : W.Reach w W.out0 :=
              hWd.reach_iff.mpr ((gateComposite1_reach_out_proj hne (.head hab hrest)).2 w rfl |>.1 rfl)
            have hfw_true : fw w = true := by
              have := congrFun hfwe w; exact of_eq_true (eq_true (hRw0 w hw) ▸ this.symm)
            simp only [dec, reset1_ne_bNum w n₀, reset1_ne_bNum w n₁, ↓reduceIte]
            simpa [reset1] using hfw_true
      · have hrun : ReflTransGen (gateComposite1 G W t n₀ n₁).Step x (bNum n₁) :=
          hCd.reach_iff.mp hx
        cases hrun using ReflTransGen.head_induction_on with
        | refl =>
          have hne' : bNum n₁ ≠ bNum n₀ := fun h => hne (bNum_injective h.symm)
          simp [dec, hne']
        | head hab hrest =>
          rcases gateComposite1_step_form hab with ⟨g, w, rfl⟩ | ⟨w, rfl⟩
          · have hw : W.Reach w W.out1 :=
              hWd.reach_iff.mpr ((gateComposite1_reach_out_proj hne (.head hab hrest)).1 g w rfl |>.2 rfl)
            have hfw_false : fw w ≠ true := by
              have := congrFun hfwe w; intro ht; exact hRw1 w hw (by rw [this]; exact ht)
            simp only [dec, box1_ne_bNum g w n₀, box1_ne_bNum g w n₁, ↓reduceIte]
            simpa [box1] using hfw_false
          · have hw : W.Reach w W.out1 :=
              hWd.reach_iff.mpr ((gateComposite1_reach_out_proj hne (.head hab hrest)).2 w rfl |>.2 rfl)
            have hfw_false : fw w ≠ true := by
              have := congrFun hfwe w; intro ht; exact hRw1 w hw (by rw [this]; exact ht)
            simp only [dec, reset1_ne_bNum w n₀, reset1_ne_bNum w n₁, ↓reduceIte]
            simpa [reset1] using hfw_false

end GateComposite1Semantics

/-! ## Single-site occurrence count for `gateComposite1` -/

/-- Exact structural decomposition: `gateComposite1 G W t n₀ n₁` has fixed prefix and suffix
rules completely independent of `t`, with `t` appearing in **exactly one** rule. -/
theorem gateComposite1_single_reset_site (G W : System) (n₀ n₁ : ℕ) :
    ∃ (pre suf : List (BPat × BPat)),
      ∀ t : BTree,
        (gateComposite1 G W t n₀ n₁).rules =
          pre ++ [(pReset1 (.var 0), pBox1 (.ofTree t) (.var 0))] ++ suf ∧
        (gateComposite1 G W t n₀ n₁).rules.length = G.rules.length + W.rules.length + 3 := by
  refine ⟨G.rules.map (fun r => (pBox1 (shift1 r.1) (.var 0), pBox1 (shift1 r.2) (.var 0))) ++
          W.rules.map (fun r => (pBox1 (.ofTree G.out0) r.1, pReset1 r.2)),
          [(pBox1 (.ofTree G.out0) (.ofTree W.out0), .ofTree (bNum n₀)),
           (pBox1 (.ofTree G.out0) (.ofTree W.out1), .ofTree (bNum n₁))],
          fun t => ⟨?_, ?_⟩⟩
  · simp [gateComposite1, List.append_assoc]
  · simp [gateComposite1]; omega

/-! ## Shared executable boundary: `clocked-gate-v1.json` -/

/-- The 3-rule gate of `clocked-gate-v1.json`: `2 → 0`, `3 → 10`, `10 → 3`; `out0 = 0`, `out1 = 1`. -/
def exampleGate : System where
  rules :=
    [(.ofTree (bNum 2), .ofTree (bNum 0)),
     (.ofTree (bNum 3), .ofTree (bNum 10)),
     (.ofTree (bNum 10), .ofTree (bNum 3))]
  out0 := bNum 0
  out1 := bNum 1

/-- The 2-rule work machine of `clocked-gate-v1.json`: `6 → 4`, `7 → 5`; `out0 = 4`, `out1 = 5`. -/
def exampleWork : System where
  rules :=
    [(.ofTree (bNum 6), .ofTree (bNum 4)),
     (.ofTree (bNum 7), .ofTree (bNum 5))]
  out0 := bNum 4
  out1 := bNum 5

/-- The exact 7-rule system of `clocked-gate-v1.json` for reset value `t`. -/
def exampleGated (t : BTree) : System := gateComposite exampleGate exampleWork t 8 9

theorem exampleGate_check : exampleGate.check 0 = true := by decide
theorem exampleWork_check : exampleWork.check 0 = true := by decide

theorem exampleGated_check (t : BTree) : (exampleGated t).check 1 = true :=
  gateComposite_check exampleGate_check exampleWork_check (by decide) t

theorem exampleGated_rule_count (t : BTree) : (exampleGated t).rules.length = 7 := rfl

/-- Outcome label for `clocked-gate-v1.json` queries. -/
inductive GateObs where
  | zero | one | silent
  deriving DecidableEq

/-- Semantic meaning of an observation label on a deterministic system. -/
def GateObs.holds (S : System) (x : BTree) : GateObs → Prop
  | .zero => S.Reach x S.out0
  | .one => S.Reach x S.out1
  | .silent => ¬ S.Reach x S.out0 ∧ ¬ S.Reach x S.out1

/-- Helper: a fixed point `S.next x = x` distinct from `S.out0` and `S.out1` is silent. -/
theorem silent_of_fixed {S : System} {x : BTree} (hf : S.next x = x)
    (h0 : x ≠ S.out0) (h1 : x ≠ S.out1) : GateObs.silent.holds S x := by
  constructor <;> rintro ⟨n, hn⟩ <;> rw [System.iterate_fixed hf] at hn
  · exact h0 hn
  · exact h1 hn

/-- Helper: a 2-cycle `S.next x = y`, `S.next y = x` avoiding both outputs is silent. -/
theorem silent_of_cycle2 {S : System} {x y : BTree}
    (hxy : S.next x = y) (hyx : S.next y = x)
    (hx0 : x ≠ S.out0) (hx1 : x ≠ S.out1) (hy0 : y ≠ S.out0) (hy1 : y ≠ S.out1) :
    GateObs.silent.holds S x := by
  have hmem : ∀ n, S.next^[n] x = x ∨ S.next^[n] x = y := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · exact Or.inr hxy
      · exact Or.inl hyx
  constructor <;> rintro ⟨n, hn⟩ <;> rcases hmem n with h | h <;> rw [h] at hn
  · exact hx0 hn
  · exact hy0 hn
  · exact hx1 hn
  · exact hy1 hn

/-- Helper: stepping to a silent configuration preserves silence (for deterministic systems). -/
theorem silent_of_step {S : System} {x : BTree} (h0 : x ≠ S.out0) (h1 : x ≠ S.out1)
    (hnext : GateObs.silent.holds S (S.next x)) : GateObs.silent.holds S x := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact h0 hn
    | succ n => exact hnext.1 ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact h1 hn
    | succ n => exact hnext.2 ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩

/-- The 9 initial configurations of `clocked-gate-v1.json`. -/
def v1Initials : List BTree :=
  [box (bNum 2) (bNum 6), box (bNum 2) (bNum 7), box (bNum 2) (bNum 4),
   box (bNum 0) (bNum 6), box (bNum 1) (bNum 5), box (bNum 3) (bNum 6),
   bNum 8, bNum 9, bNum 0]

/-- **All 27 observations of `clocked-gate-v1.json`** (`t = 2, 1, 3` × 9 initials),
certified in the Lean kernel with explicit fixed-point / 2-cycle silence invariants. -/
theorem exampleGated_observations :
    -- t = 2 (open reset): [zero, one, zero, zero, silent, silent, zero, one, silent]
    (let S := exampleGated (bNum 2)
     GateObs.zero.holds S (box (bNum 2) (bNum 6)) ∧
     GateObs.one.holds S (box (bNum 2) (bNum 7)) ∧
     GateObs.zero.holds S (box (bNum 2) (bNum 4)) ∧
     GateObs.zero.holds S (box (bNum 0) (bNum 6)) ∧
     GateObs.silent.holds S (box (bNum 1) (bNum 5)) ∧
     GateObs.silent.holds S (box (bNum 3) (bNum 6)) ∧
     GateObs.zero.holds S (bNum 8) ∧
     GateObs.one.holds S (bNum 9) ∧
     GateObs.silent.holds S (bNum 0)) ∧
    -- t = 1 (blocked reset): [silent, silent, zero, silent, silent, silent, zero, one, silent]
    (let S := exampleGated (bNum 1)
     GateObs.silent.holds S (box (bNum 2) (bNum 6)) ∧
     GateObs.silent.holds S (box (bNum 2) (bNum 7)) ∧
     GateObs.zero.holds S (box (bNum 2) (bNum 4)) ∧
     GateObs.silent.holds S (box (bNum 0) (bNum 6)) ∧
     GateObs.silent.holds S (box (bNum 1) (bNum 5)) ∧
     GateObs.silent.holds S (box (bNum 3) (bNum 6)) ∧
     GateObs.zero.holds S (bNum 8) ∧
     GateObs.one.holds S (bNum 9) ∧
     GateObs.silent.holds S (bNum 0)) ∧
    -- t = 3 (cycling reset): [silent, silent, zero, silent, silent, silent, zero, one, silent]
    (let S := exampleGated (bNum 3)
     GateObs.silent.holds S (box (bNum 2) (bNum 6)) ∧
     GateObs.silent.holds S (box (bNum 2) (bNum 7)) ∧
     GateObs.zero.holds S (box (bNum 2) (bNum 4)) ∧
     GateObs.silent.holds S (box (bNum 0) (bNum 6)) ∧
     GateObs.silent.holds S (box (bNum 1) (bNum 5)) ∧
     GateObs.silent.holds S (box (bNum 3) (bNum 6)) ∧
     GateObs.zero.holds S (bNum 8) ∧
     GateObs.one.holds S (bNum 9) ∧
     GateObs.silent.holds S (bNum 0)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- t = 2
  · exact ⟨4, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact silent_of_fixed (by decide) (by decide) (by decide)
  · exact silent_of_cycle2 (y := box (bNum 10) (bNum 6)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact silent_of_fixed (by decide) (by decide) (by decide)
  -- t = 1
  · refine silent_of_step (by decide) (by decide) ?_
    refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_fixed (by decide) (by decide) (by decide)
  · refine silent_of_step (by decide) (by decide) ?_
    refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_fixed (by decide) (by decide) (by decide)
  · exact ⟨2, by decide⟩
  · refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_fixed (by decide) (by decide) (by decide)
  · exact silent_of_fixed (by decide) (by decide) (by decide)
  · exact silent_of_cycle2 (y := box (bNum 10) (bNum 6)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact silent_of_fixed (by decide) (by decide) (by decide)
  -- t = 3
  · refine silent_of_step (by decide) (by decide) ?_
    refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_cycle2 (y := box (bNum 10) (bNum 4)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · refine silent_of_step (by decide) (by decide) ?_
    refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_cycle2 (y := box (bNum 10) (bNum 5)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact ⟨2, by decide⟩
  · refine silent_of_step (by decide) (by decide) ?_
    exact silent_of_cycle2 (y := box (bNum 10) (bNum 4)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact silent_of_fixed (by decide) (by decide) (by decide)
  · exact silent_of_cycle2 (y := box (bNum 10) (bNum 6)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact silent_of_fixed (by decide) (by decide) (by decide)

/-- **Revision sequence `2 → 1 → 3 → 2` on `B(2, 6)` at budgets `0..4`**:
at `t = 2`, budgets `0..3` are undecided (`none`) and budget `4` reports `some true` (`zero`);
at `t = 1` and `t = 3`, all budgets `0..4` return `none` (`silent`). -/
theorem exampleGated_revisions :
    let x := box (bNum 2) (bNum 6)
    let budgets := [0, 1, 2, 3, 4]
    budgets.map (fun b => readout (exampleGated (bNum 2)) b x) =
      [none, none, none, none, some true] ∧
    budgets.map (fun b => readout (exampleGated (bNum 1)) b x) =
      [none, none, none, none, none] ∧
    budgets.map (fun b => readout (exampleGated (bNum 3)) b x) =
      [none, none, none, none, none] := by
  decide

/-- **Broken reset mutation** (retaining permission `0` on the first work rule instead of resetting
to `t`): at `t = 1`, `B(0, 6)` leaks output `zero` in 2 steps instead of staying silent. -/
def exampleGatedNoReset (t : BTree) : System where
  rules :=
    [(pBox (.ofTree (bNum 2)) (.var 0), pBox (.ofTree (bNum 0)) (.var 0)),
     (pBox (.ofTree (bNum 3)) (.var 0), pBox (.ofTree (bNum 10)) (.var 0)),
     (pBox (.ofTree (bNum 10)) (.var 0), pBox (.ofTree (bNum 3)) (.var 0)),
     -- Mutation: retains permission `0` instead of resetting to `t`.
     (pBox (.ofTree (bNum 0)) (.ofTree (bNum 6)), pBox (.ofTree (bNum 0)) (.ofTree (bNum 4))),
     (pBox (.ofTree (bNum 0)) (.ofTree (bNum 7)), pBox (.ofTree t) (.ofTree (bNum 5))),
     (pBox (.ofTree (bNum 0)) (.ofTree (bNum 4)), .ofTree (bNum 8)),
     (pBox (.ofTree (bNum 0)) (.ofTree (bNum 5)), .ofTree (bNum 9))]
  out0 := bNum 8
  out1 := bNum 9

theorem exampleGatedNoReset_reaches_output :
    (exampleGatedNoReset (bNum 1)).Reach (box (bNum 0) (bNum 6)) (bNum 8) ∧
    (exampleGatedNoReset (bNum 1)).Reach (box (bNum 2) (bNum 6)) (bNum 8) ∧
    GateObs.silent.holds (exampleGated (bNum 1)) (box (bNum 0) (bNum 6)) :=
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, exampleGated_observations.2.1.2.2.2.1⟩

/-! ## Undecidability on Finite Saturated Horn Equality Presentations -/

/-- The single-site finite gate presentation parameterized by program `c` and input `e`:
fixed 39 rules, bounded variables `< 8`, 50 input clauses (49 if `d = false`),
59 final clauses (58 if `d = false`), and `t = query c e` occurring in a single clause. -/
def queryGate (c : Turing.ToPartrec.Code) (e : ℕ) : System :=
  gateComposite1 machine machine (query c e) 8 9

theorem queryGate_check (c : Turing.ToPartrec.Code) (e : ℕ) :
    (queryGate c e).check 8 = true :=
  gateComposite1_check (by decide : machine.check 7 = true) (by decide : machine.check 7 = true)
    (by decide) (query c e)

theorem queryGate_counts (c : Turing.ToPartrec.Code) (e : ℕ) (d : Bool) :
    (queryGate c e).rules.length = 39 ∧
    (inputEntries (queryGate c e) ⟨d, true, true⟩).length = (if d then 50 else 49) ∧
    (finalBodies (queryGate c e) d).length = (if d then 59 else 58) := by
  have hr : (queryGate c e).rules.length = 39 := by
    have := (gateComposite1_single_reset_site machine machine 8 9).choose_spec.choose_spec (query c e)
    simpa [queryGate, machine] using this.2
  have hi : (inputEntries (queryGate c e) ⟨d, true, true⟩).length = (if d then 50 else 49) := by
    cases d <;> simp [inputEntries, hr]
  have hf : (finalBodies (queryGate c e) d).length = (if d then 59 else 58) := by
    cases d with
    | true => simp [finalBodies, out_length, hr]
    | false =>
      have hp := (final_perm (queryGate c e)).length_eq
      rw [out_length, List.length_cons, hr] at hp
      show (finalBodies (queryGate c e) false).length = 58
      omega
  exact ⟨hr, hi, hf⟩

/-- **The exact promise met by every member `queryGate c e`**:
1. `inputEntries` and `finalBodies` have identical first-order models (`satisfies_input_iff` / `valid_final_iff`);
2. `groundSet (finalBodies S d)` is ground-saturated under the fixed LPO order and the explicit
   computable selection `effectiveSel S`;
3. the empty clause is absent, so a model always exists;
4. a `ComputableModel` exists for `inputEntries` (equivalently `finalBodies`) iff `Separable S`. -/
theorem queryGate_promise (c : Turing.ToPartrec.Code) (e : ℕ) (d : Bool) :
    let S := queryGate c e
    let P := inputEntries S ⟨d, true, true⟩
    let F := finalBodies S d
    (∀ M : Interp, M.satisfies P ↔ ∀ C ∈ F, valid M C) ∧
    SelSaturated (effectiveSel S) (groundSet F) ∧
    (0 : Clause T) ∉ groundSet F ∧
    (∃ M : Interp, M.satisfies P) ∧
    ((∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies P ∧ ComputableModel I) ↔
      Separable S) := by
  have hchk := queryGate_check c e
  have horth := Clauses.orthogonal_of_check hchk
  have hdet := System.deterministic_of_check hchk
  have hsub : groundSet (finalBodies (queryGate c e) d) ⊆ Clauses.final (queryGate c e) := by
    cases d with
    | true => exact (groundSet_out _).le
    | false => rw [ground_insert]; exact Set.subset_insert _ _
  refine ⟨fun M => ?_, effectiveSel_final_saturated horth d,
    fun h0 => Clauses.zero_not_mem (hsub h0), ?_, ?_⟩
  · rw [satisfies_input_iff, valid_final_iff, valid_out_iff, theory_dist_redundant]
  · obtain ⟨I, hI⟩ := exists_model hdet ⟨d, true, true⟩
    exact ⟨ofClocked I, (satisfies_input_iff (ofClocked I) _ _).mpr (by rw [clocked_ofClocked]; exact hI)⟩
  · rw [← computable_model_iff hdet d]
    refine exists_congr fun I => exists_congr fun _ => and_congr_left' ?_
    rw [satisfies_input_iff, clocked_ofClocked]

/-- Effective presentation coding: every finite TPTP CNF text `List Char` encodes naturally via
`Primcodable (List Char)` (via `Char.toNat` / `Encodable.encode`). Here we directly encode the
printed presentation text as a `List ℕ` of character codes, proving the map `e ↦ printed problem`
is primitive recursive. -/
def printQueryGate (c : Turing.ToPartrec.Code) (d : Bool) (e : ℕ) : List ℕ :=
  (print (inputEntries (queryGate c e) ⟨d, true, true⟩)).map Char.toNat

/-- Primitive-recursive printing of `BTree` into TPTP term characters. -/
def printTreeText : BTree → List Char
  | .leaf => ['l']
  | .pair a b => ['p', '('] ++ printTreeText a ++ [','] ++ printTreeText b ++ [')']

def printTreeCodes (t : BTree) : List ℕ := (printTreeText t).map Char.toNat

private theorem layout_append (ps qs : List (List Char × Tok)) (last : List Char) :
    layout (ps ++ qs) last = layout ps [] ++ layout qs last := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨f, t⟩
    simp [layout, ih, List.append_assoc]

private theorem piecesFrom_append (f : List Char) {A : List Entry} (hA : A ≠ []) (B : List Entry) :
    piecesFrom f (A ++ B) = piecesFrom f A ++ piecesFrom ['\n'] B := by
  induction A generalizing f with
  | nil => exact absurd rfl hA
  | cons a as ih =>
    cases as with
    | nil => simp [piecesFrom]
    | cons a' as' =>
      change (f, .lower cnfName) :: (a.pieces ++ piecesFrom ['\n'] ((a' :: as') ++ B)) =
        (f, .lower cnfName) :: ((a.pieces ++ piecesFrom ['\n'] (a' :: as')) ++ piecesFrom ['\n'] B)
      rw [ih ['\n'] (by simp), List.append_assoc]

private theorem layout_fillers_ofTree (t : BTree) :
    ∀ (prev : Tok) (rest : List Tok) (last : List Char),
      (∀ s, glue prev (.lower s) = []) →
      (∀ r, rest.head? = some r → glue (.lower nL) r = [] ∧ glue .rpar r = []) →
      layout (fillers prev ((ofTree t).toks ++ rest)) last =
        printTreeText t ++ layout (fillers .rpar rest) last := by
  induction t with
  | leaf =>
    intro prev rest last hprev hrest
    show layout (fillers prev (.lower nL :: rest)) last = ['l'] ++ layout (fillers .rpar rest) last
    simp only [fillers, layout, hprev, Tok.text, nL, List.nil_append]
    cases rest with
    | nil => rfl
    | cons r rs =>
      have ⟨h1, h2⟩ := hrest r rfl
      simp [fillers, layout, h1, h2]
  | pair a b iha ihb =>
    intro prev rest last hprev hrest
    have htoks : (ofTree (.pair a b)).toks =
        .lower nP :: .lpar :: ((ofTree a).toks ++ .comma :: ((ofTree b).toks ++ [.rpar])) := by
      simp [ofTree, BPat.ofTree, ofPat, tP, Tm.toks, argToks, moreToks]
    rw [htoks]
    simp only [List.cons_append, List.append_assoc, fillers, layout, hprev nP, Tok.text, nP,
      List.nil_append, printTreeText]
    rw [show glue (.lower ['p']) .lpar = [] from rfl]
    simp only [List.nil_append]
    rw [iha .lpar (.comma :: ((ofTree b).toks ++ (.rpar :: rest))) last
      (fun _ => rfl) (fun r hr => by cases hr; exact ⟨rfl, rfl⟩)]
    simp only [fillers, layout, glue, Tok.text, List.nil_append]
    rw [ihb .comma (.rpar :: rest) last
      (fun _ => rfl) (fun r hr => by cases hr; exact ⟨rfl, rfl⟩)]
    simp only [fillers, layout, glue, Tok.text, List.nil_append]
    simp

theorem primrec_printTreeCodes : Primrec printTreeCodes := by
  let step : List (List ℕ) → List ℕ := fun L =>
    Nat.casesOn L.length (['l'].map Char.toNat) fun n =>
      ['p', '('].map Char.toNat ++ L.getD n.unpair.1 [] ++ [','].map Char.toNat ++
        L.getD n.unpair.2 [] ++ [')'].map Char.toNat
  have hstep : Primrec step := by
    refine Primrec.nat_casesOn Primrec.list_length (Primrec.const _) ?_
    have g1 : Primrec fun p : List (List ℕ) × ℕ => p.1.getD p.2.unpair.1 [] :=
      (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have g2 : Primrec fun p : List (List ℕ) × ℕ => p.1.getD p.2.unpair.2 [] :=
      (Primrec.list_getD []).comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    exact (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.const _) g1)
          (Primrec.const _))
        g2)
      (Primrec.const _)).to₂
  have hF : Primrec₂ fun (_ : Unit) (n : ℕ) => printTreeCodes (codeTree n) := by
    refine Primrec.nat_strong_rec (fun _ n => printTreeCodes (codeTree n))
      (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    cases n with
    | zero => simp [step, codeTree, printTreeCodes, printTreeText]
    | succ n =>
      have hl := Nat.lt_succ_of_le (Nat.unpair_left_le n)
      have hr := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      simp only [step, List.length_map, List.length_range, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
        Option.map_some, Option.getD_some]
      rw [codeTree]
      simp [printTreeCodes, printTreeText, List.map_append, List.append_assoc]
  exact (hF.comp (Primrec.const ()) primrec_treeCode).of_eq fun t => by
    show printTreeCodes (codeTree (treeCode t)) = printTreeCodes t
    rw [codeTree_treeCode]

/-- Generic primitive-recursive printer lemma for any finite clause list family whose entries
split as `pre ++ [mid a] ++ suf` with `mid a` varying only in one embedded closed tree `t a`. -/
theorem primrec_print_split {α : Type} [Primcodable α]
    (pre suf : List Entry) (mid : α → Entry) (t : α → BTree)
    (hne : pre ≠ []) (ht : Primrec t) (rPre rSuf : List Char)
    (hmid : ∀ a, layout (mid a).pieces [] = rPre ++ printTreeText (t a) ++ rSuf) :
    Primrec fun a => (print (pre ++ [mid a] ++ suf)).map Char.toNat := by
  let fullPre : List ℕ :=
    (layout (piecesFrom [] pre) [] ++ ['\n'] ++ Tok.text (.lower cnfName) ++ rPre).map Char.toNat
  let fullSuf : List ℕ :=
    (rSuf ++ layout (piecesFrom ['\n'] suf) ['\n']).map Char.toNat
  have hprim : Primrec fun a => fullPre ++ printTreeCodes (t a) ++ fullSuf :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const _) (primrec_printTreeCodes.comp ht))
      (Primrec.const _)
  refine hprim.of_eq fun a => ?_
  have hne_mid : pre ++ [mid a] ≠ [] := by simp [hne]
  have hne_full : (pre ++ [mid a] ++ suf).isEmpty = false := by
    cases pre with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  unfold print
  rw [hne_full]
  change fullPre ++ printTreeCodes (t a) ++ fullSuf =
    (layout (piecesFrom [] (pre ++ [mid a] ++ suf)) ['\n']).map Char.toNat
  rw [piecesFrom_append [] hne_mid suf, piecesFrom_append [] hne [mid a],
    layout_append, layout_append]
  have hpiece : layout (piecesFrom ['\n'] [mid a]) [] =
      ['\n'] ++ Tok.text (.lower cnfName) ++ (rPre ++ printTreeText (t a) ++ rSuf) := by
    simp only [piecesFrom, List.append_nil, layout, hmid a, List.append_assoc]
  rw [hpiece]
  simp only [fullPre, fullSuf, printTreeCodes, List.map_append, List.append_assoc]

/-- Generic layout split for a single entry whose token list embeds `(ofTree t).toks` between
constant token prefixes and suffixes. -/
theorem entry_pieces_split (nm : Name) (rl : Role) (body : BTree → List Literal)
    (headTok : Tok) (pToks sToks : List Tok) (hpne : pToks ≠ [])
    (hlast : pToks.getLast hpne = .comma)
    (hshead : ∀ r, sToks.head? = some r → glue (.lower nL) r = [] ∧ glue .rpar r = [])
    (hbody : ∀ t, bodyToks (body t) ++ [.rpar, .dot] =
      headTok :: (pToks ++ ((ofTree t).toks ++ sToks))) :
    ∃ rPre rSuf : List Char, ∀ t : BTree,
      layout (Entry.pieces ⟨nm, rl, body t⟩) [] = rPre ++ printTreeText t ++ rSuf := by
  have hfill_app : ∀ (p : Tok) (xs ys : List Tok) (hxs : xs ≠ []),
      fillers p (xs ++ ys) = fillers p xs ++ fillers (xs.getLast hxs) ys := by
    intro p xs ys hxs
    induction xs generalizing p with
    | nil => exact absurd rfl hxs
    | cons x xs' ih =>
      cases xs' with
      | nil => simp [fillers]
      | cons x' xs'' =>
        simp only [List.cons_append, fillers, List.getLast_cons_cons]
        exact congrArg _ (ih x (by simp))
  have hcons6 : ∀ (a1 a2 a3 a4 a5 a6 : List Char × Tok) (xs ys : List (List Char × Tok)),
      layout (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: (xs ++ ys)) [] =
        layout (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: xs) [] ++ layout ys [] := by
    intro a1 a2 a3 a4 a5 a6 xs ys
    change layout ([a1, a2, a3, a4, a5, a6] ++ xs ++ ys) [] =
      layout ([a1, a2, a3, a4, a5, a6] ++ xs) [] ++ layout ys []
    exact layout_append ([a1, a2, a3, a4, a5, a6] ++ xs) ys []
  refine ⟨layout (([], .lpar) :: ([], .lower nm) :: ([], .comma) ::
      ([], .lower rl.name) :: ([], .comma) :: ([' '], headTok) :: fillers headTok pToks) [],
    layout (fillers .rpar sToks) [], fun t => ?_⟩
  unfold Entry.pieces
  rw [hbody t]
  change layout (([], .lpar) :: ([], .lower nm) :: ([], .comma) ::
    ([], .lower rl.name) :: ([], .comma) :: ([' '], headTok) ::
    fillers headTok (pToks ++ ((ofTree t).toks ++ sToks))) [] = _
  rw [hfill_app headTok pToks _ hpne, hlast, hcons6,
    layout_fillers_ofTree t .comma sToks [] (fun _ => rfl) hshead]
  exact (List.append_assoc _ _ _).symm

/-- **The finite TPTP CNF text map `e ↦ printQueryGate c d e` is primitive recursive** and varies
only in the single printed closed reset term `query c e`. -/
theorem primrec_printQueryGate (c : Turing.ToPartrec.Code) (d : Bool) :
    Primrec (printQueryGate c d) := by
  let preEntries : List Entry :=
    [⟨['r', 'u', 'n', '0'], .axiom_, [eqL (tRun tZ (.var vC)) (.var vC)]⟩,
     ⟨['r', 'u', 'n', 's'], .axiom_, [eqL (tRun (tS (.var vT)) (.var vC)) (tRun (.var vT) (tStep (.var vC)))]⟩,
     ⟨['r', 'u', 'n', 'h', '0'], .axiom_, [eqL (tRun (.var vT) t0) t0]⟩,
     ⟨['r', 'u', 'n', 'h', '1'], .axiom_, [eqL (tRun (.var vT) t1) t1]⟩,
     ⟨['s', 't', '0'], .axiom_, [eqL (tStep t0) t0]⟩,
     ⟨['s', 't', '1'], .axiom_, [eqL (tStep t1) t1]⟩] ++
    ((machine.rules.map (fun r => (pBox1 (shift1 r.1) (.var 0), pBox1 (shift1 r.2) (.var 0))) ++
      machine.rules.map (fun r => (pBox1 (.ofTree machine.out0) r.1, pReset1 r.2))).zipIdx.map fun r =>
      ⟨'m' :: Nat.toDigits 10 r.2, .axiom_, [eqL (tStep (ofPat r.1.1)) (ofPat r.1.2)]⟩)
  let sufEntries : List Entry :=
    ([⟨'m' :: Nat.toDigits 10 37, .axiom_,
        [eqL (tStep (ofPat (pBox1 (.ofTree machine.out0) (.ofTree machine.out0))))
          (ofPat (.ofTree (bNum 8)))]⟩,
      ⟨'m' :: Nat.toDigits 10 38, .axiom_,
        [eqL (tStep (ofPat (pBox1 (.ofTree machine.out0) (.ofTree machine.out1))))
          (ofPat (.ofTree (bNum 9)))]⟩,
      ⟨['h', 'a', 'l', 't', '0'], .axiom_, [eqL (tStep (ofTree (bNum 8))) t0]⟩,
      ⟨['h', 'a', 'l', 't', '1'], .axiom_, [eqL (tStep (ofTree (bNum 9))) t1]⟩] ++
     (if d then [⟨['d', 'i', 's', 't'], .axiom_, [neL t0 t1]⟩] else []) ++
     [⟨['c', '1'], .axiom_, [neL (tRun (.var vT) (.var vC)) t0, sepL (.var vC)]⟩,
      ⟨['c', '2'], .axiom_, [neL (tRun (.var vT) (.var vC)) t1, nsepL (.var vC)]⟩])
  let resetBody (t : BTree) : List Literal :=
    [eqL (tStep (ofPat (pReset1 (.var 0)))) (ofPat (pBox1 (.ofTree t) (.var 0)))]
  let resetEntry (t : BTree) : Entry :=
    ⟨'m' :: Nat.toDigits 10 36, .axiom_, resetBody t⟩
  have hsplit : ∀ e, inputEntries (queryGate c e) ⟨d, true, true⟩ =
      preEntries ++ [resetEntry (query c e)] ++ sufEntries := by
    intro e
    have hzip : ((queryGate c e).rules.zipIdx) =
        ((machine.rules.map (fun r => (pBox1 (shift1 r.1) (.var 0), pBox1 (shift1 r.2) (.var 0))) ++
          machine.rules.map (fun r => (pBox1 (.ofTree machine.out0) r.1, pReset1 r.2))).zipIdx) ++
        [((pReset1 (.var 0), pBox1 (.ofTree (query c e)) (.var 0)), 36),
         ((pBox1 (.ofTree machine.out0) (.ofTree machine.out0), .ofTree (bNum 8)), 37),
         ((pBox1 (.ofTree machine.out0) (.ofTree machine.out1), .ofTree (bNum 9)), 38)] := by
      have hlen : (machine.rules.map (fun r => (pBox1 (shift1 r.1) (.var 0), pBox1 (shift1 r.2) (.var 0))) ++
          machine.rules.map (fun r => (pBox1 (.ofTree machine.out0) r.1, pReset1 r.2))).length = 36 := by
        simp [machine]
      unfold queryGate gateComposite1
      rw [List.zipIdx_append, hlen]
      rfl
    unfold inputEntries preEntries resetEntry resetBody sufEntries
    rw [hzip, List.map_append]
    simp [queryGate, gateComposite1, List.append_assoc]
  obtain ⟨rPre, rSuf, hmid⟩ := entry_pieces_split ('m' :: Nat.toDigits 10 36) .axiom_ resetBody
    (.lower nStep)
    [.lpar, .lower nP, .lpar, .lower nP, .lpar, .lower nL, .comma, .lower nL, .rpar,
     .comma, .upper (varName 0), .rpar, .rpar, .eq,
     .lower nP, .lpar, .lower nP, .lpar, .lower nL, .comma, .lower nP, .lpar,
     .lower nL, .comma]
    [.rpar, .rpar, .comma, .upper (varName 0), .rpar, .rpar, .dot]
    (by simp) rfl (fun r hr => by cases hr; exact ⟨rfl, rfl⟩)
    (fun t => by
      simp [resetBody, bodyToks, disjToks, Literal.toks, ofPat, pReset1, pBox1,
        tP, tL, ofTree, Tm.toks, argToks, moreToks, List.append_assoc])
  exact (primrec_print_split preEntries sufEntries (fun e => resetEntry (query c e)) (query c)
    (by simp [preEntries]) (primrec_query c) rPre rSuf (fun e => hmid (query c e))).of_eq fun e => by
    unfold printQueryGate
    rw [hsplit e]

/-- **Halting-Complement Reduction on Promised Finite Saturated Presentations**:
There exists a fixed code `cH` such that for every `e : ℕ`:
1. The printed 50-clause (or 49-clause if `d = false`) TPTP CNF presentation `printQueryGate cH d e`
   is satisfiable and its explicit finite final clause list `finalBodies` is ground-saturated under
   the fixed LPO order and the explicit computable selection `effectiveSel`;
2. It admits a `ComputableModel` **if and only if** `¬ (U e).Dom`;
3. Consequently, no computable classifier, no r.e. recognizer, and no partial computable algorithm
   total on the promised finite saturated presentations can recognize existence of a computable
   model. -/
theorem queryGate_halting_complement (d : Bool) :
    ∃ cH : Turing.ToPartrec.Code,
      Primrec (printQueryGate cH d) ∧
      (∀ e : ℕ,
        let S := queryGate cH e
        let P := inputEntries S ⟨d, true, true⟩
        let F := finalBodies S d
        SelSaturated (effectiveSel S) (groundSet F) ∧
        (0 : Clause T) ∉ groundSet F ∧
        (∃ M : Interp, M.satisfies P) ∧
        ((∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies P ∧ ComputableModel I) ↔
          ¬ (U e).Dom)) ∧
      -- Pullback: no partial computable algorithm total on the printed promised family decides it.
      (∀ f : List ℕ → Part Bool, Partrec f →
        (∀ e : ℕ, (f (printQueryGate cH d e)).Dom) →
        (∀ e : ℕ,
          (true ∈ f (printQueryGate cH d e)) ↔
            (∃ (I : Structure) (_ : Primcodable I.D),
              (ofClocked I).satisfies (inputEntries (queryGate cH e) ⟨d, true, true⟩) ∧
              ComputableModel I)) →
        False) ∧
      -- Not even semi-decidable (not r.e.) on the printed promised family.
      (∀ R : List ℕ → Prop, REPred R →
        (∀ e : ℕ, R (printQueryGate cH d e) ↔
          (∃ (I : Structure) (_ : Primcodable I.D),
            (ofClocked I).satisfies (inputEntries (queryGate cH e) ⟨d, true, true⟩) ∧
            ComputableModel I)) →
        False) := by
  obtain ⟨cH, hcH⟩ := exists_cHalt
  have hm : machine.check 7 = true := by decide
  have hiff : ∀ e : ℕ,
      (∃ (I : Structure) (_ : Primcodable I.D),
        (ofClocked I).satisfies (inputEntries (queryGate cH e) ⟨d, true, true⟩) ∧
        ComputableModel I) ↔ ¬ (U e).Dom := by
    intro e
    rw [(queryGate_promise cH e d).2.2.2.2]
    unfold queryGate
    rw [gateComposite1_separable_iff hm hm (by decide)]
    simp only [machine_not_separable, or_false, (hcH e).1]
  refine ⟨cH, primrec_printQueryGate cH d, fun e => ?_, ?_, ?_⟩
  · have hp := queryGate_promise cH e d
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hiff e⟩
  · intro f hf hdom hcorr
    have hcomp : Computable fun e => (f (printQueryGate cH d e)).get (hdom e) := by
      have hpf : Partrec fun e => f (printQueryGate cH d e) :=
        hf.comp (primrec_printQueryGate cH d).to_comp.partrec
      exact hpf.of_eq_tot fun e => Part.get_mem (hdom e)
    have hpred : ComputablePred fun e => ¬ (U e).Dom := by
      refine ComputablePred.computable_iff.mpr ⟨fun e => (f (printQueryGate cH d e)).get (hdom e), hcomp, ?_⟩
      funext e
      apply propext
      rw [← hiff e, ← hcorr e]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hdom e, h⟩⟩
    exact not_computablePred_not_U_dom hpred
  · intro R hR hcorr
    have hre : REPred fun e => ¬ (U e).Dom := by
      have h1 : REPred fun e => R (printQueryGate cH d e) :=
        hR.comp (primrec_printQueryGate cH d).to_comp
      exact h1.of_eq fun e => (hcorr e).trans (hiff e)
    exact not_rePred_not_U_dom hre

/-- **Inseparable Pair Reduction without Divergence Reflection**:
Using `cU` directly (no converse simulation required), `0 ∈ U e` forces no computable model while
`1 ∈ U e` forces a computable model to exist — obstructing any total or partial-on-promise
classifier directly via `U_inseparable`. -/
theorem queryGate_inseparable_no_classifier (d : Bool) :
    ∃ cU : Turing.ToPartrec.Code,
      Primrec (printQueryGate cU d) ∧
      (∀ e : ℕ, 0 ∈ U e →
        ¬ ∃ (I : Structure) (_ : Primcodable I.D),
          (ofClocked I).satisfies (inputEntries (queryGate cU e) ⟨d, true, true⟩) ∧
          ComputableModel I) ∧
      (∀ e : ℕ, 1 ∈ U e →
        ∃ (I : Structure) (_ : Primcodable I.D),
          (ofClocked I).satisfies (inputEntries (queryGate cU e) ⟨d, true, true⟩) ∧
          ComputableModel I) ∧
      (∀ f : List ℕ → Part Bool, Partrec f →
        (∀ e : ℕ, (f (printQueryGate cU d e)).Dom) →
        (∀ e : ℕ,
          (true ∈ f (printQueryGate cU d e)) ↔
            (∃ (I : Structure) (_ : Primcodable I.D),
              (ofClocked I).satisfies (inputEntries (queryGate cU e) ⟨d, true, true⟩) ∧
              ComputableModel I)) →
        False) := by
  obtain ⟨cU, hcU⟩ := exists_cU
  have hm : machine.check 7 = true := by decide
  have h0 : ∀ e, 0 ∈ U e →
      ¬ ∃ (I : Structure) (_ : Primcodable I.D),
        (ofClocked I).satisfies (inputEntries (queryGate cU e) ⟨d, true, true⟩) ∧
        ComputableModel I := by
    intro e he hcm
    have hsep := (queryGate_promise cU e d).2.2.2.2.mp hcm
    rw [queryGate, gateComposite1_separable_iff hm hm (by decide)] at hsep
    rcases hsep with hno | hms
    · apply hno
      exact machine_deterministic.reach_iff.mpr
        (ReflTransGen.mono (fun _ _ => machine_step_iff.mpr) _ _ (halts_of_U hcU he))
    · exact machine_not_separable hms
  have h1 : ∀ e, 1 ∈ U e →
      ∃ (I : Structure) (_ : Primcodable I.D),
        (ofClocked I).satisfies (inputEntries (queryGate cU e) ⟨d, true, true⟩) ∧
        ComputableModel I := by
    intro e he
    rw [(queryGate_promise cU e d).2.2.2.2, queryGate, gateComposite1_separable_iff hm hm (by decide)]
    left
    intro hreach0
    have hreach1 : machine.Reach (query cU e) machine.out1 :=
      machine_deterministic.reach_iff.mpr
        (ReflTransGen.mono (fun _ _ => machine_step_iff.mpr) _ _ (halts_of_U hcU he))
    exact machine_deterministic.not_both hreach0 hreach1
  refine ⟨cU, primrec_printQueryGate cU d, h0, h1, fun f hf hdom hcorr => ?_⟩
  have hcomp : Computable fun e => (f (printQueryGate cU d e)).get (hdom e) :=
    (hf.comp (primrec_printQueryGate cU d).to_comp.partrec).of_eq_tot fun e => Part.get_mem (hdom e)
  refine U_inseparable ⟨fun e => ¬ ((f (printQueryGate cU d e)).get (hdom e) = true),
    ComputablePred.computable_iff.mpr ⟨fun e => !((f (printQueryGate cU d e)).get (hdom e)),
      Primrec.not.to_comp.comp hcomp, by
        funext e; apply propext
        cases hget : (f (printQueryGate cU d e)).get (hdom e) <;> simp [hget]⟩,
    fun e he htr => h0 e he ((hcorr e).mp ⟨hdom e, htr⟩),
    fun e he hn => hn (by
      obtain ⟨_, hget⟩ := (hcorr e).mpr (h1 e he)
      exact hget)⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.gateComposite_separable_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.gateComposite1_separable_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.gateComposite_least_model_noncomputable_while_computable_exists
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.exampleGated_observations
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.exampleGated_revisions
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.exampleGatedNoReset_reaches_output
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.queryGate_halting_complement
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.queryGate_inseparable_no_classifier
