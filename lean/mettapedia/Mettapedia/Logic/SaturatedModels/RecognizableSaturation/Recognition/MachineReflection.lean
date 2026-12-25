module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UniformExtraction

/-!
# The universal binary-tree machine simulates programs exactly

`EqFreeNoComputableModel` proves the forward simulation (`halt_sim`): whenever a `Turing.ToPartrec.Code`
program `c` outputs `w` on input list `v`, the 18-rule binary-tree machine `machine` reaches `cR .halt w`
from `cN c .halt v`.

Here we prove the exact converse (`machine_reach_cR_halt_iff`): because `machine` is deterministic and
every non-halting continuation transition consumes at least one `MStep`, `machine.Reach (cN c .halt v)
(cR .halt w)` holds **if and only if** `w ∈ c.eval v`. In particular, halting and divergence on both
outputs are reflected faithfully (`machine_reach_out0_iff`, `machine_reach_out1_iff`), yielding a fixed
universal code `cHalt` whose reachability to `machine.out0` is exactly the halting domain of `U`
(`exists_cHalt`). We also provide a two-argument initializer `initTree2` for unary/binary programs.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Turing.ToPartrec StateTransition
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Injectivity of tree encodings -/

theorem bNum_injective : Function.Injective bNum := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => cases h
  | succ m ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n =>
      simp only [bNum, BTree.pair.injEq] at h
      exact congrArg Nat.succ (ih h.2)

theorem bList_injective : Function.Injective bList := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [bList, BTree.pair.injEq] at h
      exact congrArg₂ List.cons (bNum_injective h.1) (ih h.2)

theorem cR_halt_injective : Function.Injective (fun w => cR .halt w) := by
  intro v w h
  simp only [cR, BTree.pair.injEq] at h
  exact bList_injective h.2.2

/-! ## Deterministic step-count splitting -/

private theorem mrun_to_iterate {x y : BTree} (h : MRun x y) :
    ∃ k, machine.next^[k] x = y :=
  machine_deterministic.reach_iff.mpr (ReflTransGen.mono (fun _ _ => machine_step_iff.mpr) _ _ h)

private theorem mrun_pos_to_iterate {x y z : BTree} (hxy : MStep x y) (hyz : MRun y z) :
    ∃ k, machine.next^[k + 1] x = z := by
  obtain ⟨k, hk⟩ := mrun_to_iterate hyz
  exact ⟨k, by
    rw [Function.iterate_succ_apply, machine_deterministic.next_of_step (machine_step_iff.mpr hxy), hk]⟩

private theorem iter_eq_terminal_mono {x z : BTree} (ht : ∀ d, ¬ MStep z d) {m n : ℕ}
    (hm : machine.next^[m] x = z) (hmn : m ≤ n) : machine.next^[n] x = z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [Function.iterate_add_apply, hm,
    System.iterate_fixed (System.next_of_stuck (fun y hy => ht y (machine_step_iff.mp hy)))]

private theorem iter_split_terminal {x y z : BTree} (ht : ∀ d, ¬ MStep z d) {n k : ℕ}
    (hn : machine.next^[n] x = z) (hk : machine.next^[k] x = y) :
    ∃ m ≤ n, machine.next^[m] y = z ∧ (k > 0 → y ≠ z → m < n) := by
  by_cases hkn : k ≤ n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hkn
    refine ⟨m, by omega, ?_, fun hpos _ => by omega⟩
    rw [hm, Function.iterate_add_apply, hk] at hn
    exact hn
  · have hnk : n ≤ k := by omega
    have hyz : y = z := hk.symm.trans (iter_eq_terminal_mono ht hn hnk)
    exact ⟨0, Nat.zero_le n, hyz, fun _ hne => absurd hyz hne⟩

/-- Every non-halting continuation makes at least one `MStep` in `R_sim`. -/
private theorem R_sim_pos {k : Cont} (hk : k ≠ .halt) (v : List ℕ) :
    ∃ y, MStep (cR k v) y ∧ MRun y (cfgB (stepRet k v)) := by
  cases k with
  | halt => exact absurd rfl hk
  | cons₁ fs as k =>
    refine ⟨_, mstep_of 11 (sub7 .leaf (bCode fs) (bCont k) (bList v) .leaf .leaf (bList as))
      (by simp [mL, pR, pKCons1, pt1, pV, BPat.subst, sub7, cR, bCont, t1]) rfl, ?_⟩
    simpa [stepRet, mR, pN, pKCons2, pt0, pt2, pV, BPat.subst, sub7, cN, bCont, t0, t2] using
      N_sim fs (.cons₂ v k) as
  | cons₂ ns k =>
    cases ns with
    | nil =>
      refine ⟨_, mstep_of 12 (sub7 .leaf .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by simp [mL, pR, pKCons2, pt1, pt2, pV, BPat.subst, sub7, cR, bCont, bList, t1, t2]) rfl, ?_⟩
      simpa [stepRet, mR, pR, pCons, pt1, pV, BPat.subst, sub7, cR, bList, bNum, t1] using
        R_sim k (0 :: v)
    | cons x ns =>
      refine ⟨_, mstep_of 13 (sub7 .leaf .leaf (bCont k) (bList v) (bNum x) .leaf (bList ns))
        (by simp [mL, pR, pKCons2, pCons, pt1, pt2, pV, BPat.subst, sub7, cR, bCont, bList, t1, t2]) rfl, ?_⟩
      simpa [stepRet, mR, pR, pCons, pt1, pV, BPat.subst, sub7, cR, bList, t1] using
        R_sim k (x :: v)
  | comp f k =>
    refine ⟨_, mstep_of 14 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf .leaf .leaf)
      (by simp [mL, pR, pKComp, pt1, pt3, pV, BPat.subst, sub7, cR, bCont, t1, t3]) rfl, ?_⟩
    simpa [stepRet, mR, pN, pt0, pV, BPat.subst, sub7, cN, t0] using N_sim f k v
  | fix f k =>
    cases v with
    | nil =>
      refine ⟨_, mstep_of 15 (sub7 (bCode f) .leaf (bCont k) .leaf .leaf .leaf .leaf)
        (by simp [mL, pR, pKFix, pt1, pt4, pV, BPat.subst, sub7, cR, bCont, bList, t1, t4]) rfl, ?_⟩
      simpa [stepRet, mR, pR, pt1, pV, BPat.subst, sub7, cR, bList, t1] using R_sim k []
    | cons y v =>
      cases y with
      | zero =>
        refine ⟨_, mstep_of 16 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf .leaf .leaf)
          (by simp [mL, pR, pKFix, pCons, pt1, pt4, pV, BPat.subst, sub7, cR, bCont, bList, bNum, t1, t4]) rfl, ?_⟩
        simpa [stepRet, mR, pR, pt1, pV, BPat.subst, sub7, cR, t1] using R_sim k v
      | succ y =>
        refine ⟨_, mstep_of 17 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf (bNum y) .leaf)
          (by simp [mL, pR, pKFix, pCons, pSuc, pt1, pt4, pV, BPat.subst, sub7, cR, bCont, bList, bNum, t1, t4]) rfl, ?_⟩
        simpa [stepRet, mR, pN, pKFix, pt0, pt4, pV, BPat.subst, sub7, cN, bCont, t0, t4] using
          N_sim f (.fix f k) v

/-- `cR k v` differs from `cR .halt w` whenever `k ≠ .halt`. -/
private theorem cR_ne_halt {k : Cont} (hk : k ≠ .halt) (v w : List ℕ) :
    cR k v ≠ cR .halt w := by
  intro h
  simp only [cR, BTree.pair.injEq] at h
  cases k with
  | halt => exact hk rfl
  | cons₁ _ _ _ | cons₂ _ _ | comp _ _ | fix _ _ => simp [bCont, t0, t1, t2, t3, t4] at h

/-- Converse simulation from any `Cfg` by strong induction on `machine.next` steps. -/
private theorem cfgB_reach_halt_imp {w : List ℕ} :
    ∀ (n : ℕ) (a : Cfg), machine.next^[n] (cfgB a) = cR .halt w → Cfg.halt w ∈ eval step a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    cases a with
    | halt v =>
      have hfix : machine.next (cR .halt v) = cR .halt v :=
        System.next_of_stuck (fun y hy => no_succ_halt v y (machine_step_iff.mp hy))
      simp only [cfgB, System.iterate_fixed hfix] at hn
      have hvw : v = w := cR_halt_injective hn
      subst hvw
      exact mem_eval.mpr ⟨.refl, rfl⟩
    | ret k v =>
      by_cases hk : k = .halt
      · subst hk
        have hfix : machine.next (cR .halt v) = cR .halt v :=
          System.next_of_stuck (fun y hy => no_succ_halt v y (machine_step_iff.mp hy))
        simp only [cfgB, System.iterate_fixed hfix] at hn
        have hvw : v = w := cR_halt_injective hn
        subst hvw
        exact mem_eval.mpr ⟨.single rfl, rfl⟩
      · obtain ⟨y, hstep, hrun⟩ := R_sim_pos hk v
        obtain ⟨k1, hk1⟩ := mrun_pos_to_iterate hstep hrun
        have hne : cfgB (stepRet k v) ≠ cR .halt w ∨ cfgB (stepRet k v) = cR .halt w := ne_or_eq _ _
        rcases hne with hne | heq
        · obtain ⟨m, _, hm, hlt⟩ := iter_split_terminal (no_succ_halt w) hn hk1
          have hm_lt : m < n := hlt (Nat.succ_pos k1) hne
          have hrest : Cfg.halt w ∈ eval step (stepRet k v) := ih m hm_lt (stepRet k v) hm
          obtain ⟨hr, hterm⟩ := mem_eval.mp hrest
          exact mem_eval.mpr ⟨.head rfl hr, hterm⟩
        · -- `stepRet k v` already maps to `cR .halt w`, so it reaches `cR .halt w` in 0 steps.
          have h0 : machine.next^[0] (cfgB (stepRet k v)) = cR .halt w := heq
          have hn_pos : 0 < n := by
            cases n with
            | zero => exact absurd hn (cR_ne_halt hk v w)
            | succ _ => exact Nat.succ_pos _
          have hrest : Cfg.halt w ∈ eval step (stepRet k v) := ih 0 hn_pos (stepRet k v) h0
          obtain ⟨hr, hterm⟩ := mem_eval.mp hrest
          exact mem_eval.mpr ⟨.head rfl hr, hterm⟩

/-! ## Exact two-way reflection theorems -/

/-- **Exact two-way simulation reflection**: `machine` reaches `cR .halt w` from `cN c .halt v`
if and only if `c.eval v` outputs `w`. -/
theorem machine_reach_cR_halt_iff (c : Code) (v w : List ℕ) :
    machine.Reach (cN c .halt v) (cR .halt w) ↔ w ∈ c.eval v := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := mrun_to_iterate (N_sim c .halt v)
    obtain ⟨m, _, hm, _⟩ := iter_split_terminal (no_succ_halt w) hn hk
    have hev : Cfg.halt w ∈ eval step (stepNormal c .halt v) := cfgB_reach_halt_imp m _ hm
    rw [stepNormal_eval] at hev
    rcases hev with ⟨hdom, hget⟩
    have hw : (c.eval v).get hdom = w := Cfg.halt.inj hget
    exact ⟨hdom, hw⟩
  · intro hw
    apply machine_deterministic.reach_iff.mpr
    refine ReflTransGen.mono (fun _ _ => machine_step_iff.mpr) _ _ (halt_sim c v w ?_)
    rw [stepNormal_eval]
    exact Part.mem_map _ hw

theorem machine_reach_out0_iff (c : Code) (e : ℕ) :
    machine.Reach (query c e) machine.out0 ↔ [0] ∈ c.eval [e] := by
  unfold query
  rw [initTree_bNum]
  exact machine_reach_cR_halt_iff c [e] [0]

theorem machine_reach_out1_iff (c : Code) (e : ℕ) :
    machine.Reach (query c e) machine.out1 ↔ [1] ∈ c.eval [e] := by
  unfold query
  rw [initTree_bNum]
  exact machine_reach_cR_halt_iff c [e] [1]

/-! ## Two-argument initialization and exact halting-domain code -/

/-- Two-argument closed initial configuration for `c` on `(e, x)`. -/
def initTree2 (c : Code) (e x : BTree) : BTree :=
  .pair t0 (.pair (bCode c) (.pair t0 (.pair e (.pair x .leaf))))

theorem initTree2_bNum (c : Code) (e x : ℕ) :
    initTree2 c (bNum e) (bNum x) = cN c .halt [e, x] := rfl

/-- Two-argument pattern initializer with closed program `c`, closed parameter `e`, and variable `x`. -/
def initPat2 (c : Code) (e : BTree) (x : BPat) : BPat :=
  .pair pt0 (.pair (.ofTree (bCode c)) (.pair pt0 (.pair (.ofTree e) (.pair x .leaf))))

theorem initPat2_subst (c : Code) (e : BTree) (x : BPat) (θ : ℕ → BTree) :
    (initPat2 c e x).subst θ = initTree2 c e (x.subst θ) := by
  simp [initPat2, initTree2, pt0, t0, BPat.subst, BPat.ofTree_subst]

theorem initPat2_varsLt {M : ℕ} (c : Code) (e : BTree) {x : BPat} (hx : x.varsLt M = true) :
    (initPat2 c e x).varsLt M = true := by
  simp [initPat2, pt0, BPat.varsLt, hx, varsLt_tree]

theorem initPat2_occurs (c : Code) (e : BTree) (x : BPat) (n : ℕ) :
    (initPat2 c e x).occurs n = x.occurs n := by
  simp [initPat2, pt0, BPat.occurs, occurs_tree]

/-- The partial function returning `0` whenever `U e` halts, and diverging otherwise. -/
def haltZero (e : ℕ) : Part ℕ := (U e).map fun _ => 0

theorem haltZero_partrec : Partrec haltZero :=
  U_partrec.map (Computable.const 0).to₂

/-- There exists a fixed `Turing.ToPartrec.Code` whose `machine` runs from `query c e` reach
`machine.out0` **if and only if** `(U e).Dom`, and never reach `machine.out1`. -/
theorem exists_cHalt :
    ∃ c : Code, ∀ e : ℕ,
      (machine.Reach (query c e) machine.out0 ↔ (U e).Dom) ∧
        ¬ machine.Reach (query c e) machine.out1 := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr haltZero_partrec)
  refine ⟨c, fun e => ?_⟩
  have hev : c.eval [e] = (fun n => [n]) <$> haltZero e := hc ⟨[e], rfl⟩
  constructor
  · rw [machine_reach_out0_iff, hev]
    constructor
    · rintro ⟨hdom, _⟩
      exact hdom
    · intro hdom
      exact ⟨hdom, rfl⟩
  · rw [machine_reach_out1_iff, hev]
    rintro ⟨_, hget⟩
    cases hget

/-- Even no *recursively enumerable* predicate equals `{e | ¬ (U e).Dom}`. -/
theorem not_rePred_not_U_dom : ¬ REPred fun e => ¬ (U e).Dom := by
  intro h
  have hg : Partrec (fun e : ℕ => (Part.assert (¬ (U e).Dom) fun _ => Part.some ()).map fun _ => (0 : ℕ)) :=
    h.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  let e₀ := Encodable.encode c
  have hU : U e₀ = (Part.assert (¬ (U e₀).Dom) fun _ => Part.some ()).map fun _ => (0 : ℕ) := by
    have := congrFun hc e₀
    simpa [U, e₀, Denumerable.ofNat_encode] using this
  have hdom : (U e₀).Dom ↔ ¬ (U e₀).Dom :=
    (congrArg Part.Dom hU).to_iff.trans ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  tauto

/-- The halting complement `{e | ¬ (U e).Dom}` is not computable. -/
theorem not_computablePred_not_U_dom : ¬ ComputablePred fun e => ¬ (U e).Dom :=
  fun h => not_rePred_not_U_dom h.to_re

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.machine_reach_cR_halt_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.exists_cHalt
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.not_computablePred_not_U_dom
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.not_rePred_not_U_dom
