module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Gate
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.ColumnDiag

/-!
# Machines with restarts, and `Σ⁰₃`-completeness

A universal interpreter running on arbitrary configurations already has no computable model, even
when the designated program is trivial. To reduce an arbitrary `Σ⁰₃` predicate `Q` into the
recognition problem for computable models of **ground-saturated finite Horn equality theories**,
we place `machine` inside a 23-rule deterministic system `restartSystem c e`:

* `runSt a x k K`: executes `machine` on state `a` with fuel `k`, allowance `K`, and stored input `x`.
  Every `machine` step and both output rules require positive fuel `k = pair _ k'`.
* `reset` (`k = leaf`): discards the active state `a` (even if it is `machine.out0` at the
  boundary) and transitions to `valSt x leaf (pair leaf K)`.
* `valSt cur acc nextK`: two unary-numeral validator rules peel `pair leaf _` from `cur` onto `acc`.
  Malformed non-numeral trees get permanently stuck. Upon `cur = leaf`, rule 20 launches
  `runSt (initPat2 c (bNum e) acc) acc nextK nextK` — embedding the fixed program `c` and the
  closed parameter `bNum e` at **exactly one site**.
* Arbitrary initial states (`runSt` or `valSt` with arbitrary `a` or `acc`) can only reach an output
  before the first reset within `2 * treeCode s + 2` steps (decidable by bounded simulation), or
  after the first reset where `x` has been validated from `leaf` and `c` runs on `[e, n]`.

Main theorems:
* `restartSystem_check`: `(restartSystem c e).check 11 = true` for every `c` and `e`.
* `restartSystem_separable_iff`: `Separable (restartSystem c e) ↔ SeparableNat (fun x => [·] ∈ c.eval [e, x])`.
* `sigma3_complete_systems`: on coded clocked systems (uniform `Σ⁰₃` upper bound from `Sigma3.lean`
  + direct `Σ⁰₃` lower bound landing wholly in the ground-saturated family), `Separable` — and
  hence existence of a `ComputableModel` on the promised family — is **`Σ⁰₃`-complete**.
* `sigma3_complete_printed_template`: on a **primitive-recursively decidable** printed TPTP CNF
  template domain (`IsRestartTemplate c d`), every member meets the full ground-saturation and
  satisfiability promise, and recognizing existence of a `ComputableModel` is **`Σ⁰₃`-complete**
  (neither r.e., nor co-r.e., nor `Σ⁰₂`, nor `Π⁰₂`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (Clause SelSaturated)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses (T)
open Turing.ToPartrec
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Variable shift by 4 -/

/-- Shift every pattern variable index up by 4 (reserving `0..3` for fuel head, fuel tail,
allowance, and stored input). -/
def shift4 : BPat → BPat
  | .var n => .var (n + 4)
  | .leaf => .leaf
  | .pair a b => .pair (shift4 a) (shift4 b)

theorem shift4_subst (θ : ℕ → BTree) : ∀ p : BPat, (shift4 p).subst θ = p.subst fun n => θ (n + 4)
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by simp only [shift4, BPat.subst, shift4_subst θ a, shift4_subst θ b]

theorem shift4_clash : ∀ p q : BPat, (shift4 p).clash (shift4 q) = p.clash q
  | .pair a b, .pair c d => by simp only [shift4, BPat.clash, shift4_clash a c, shift4_clash b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf | .leaf, .var _ | .pair _ _, .var _ => rfl
  | .var _, _ => by simp only [shift4, BPat.clash]

theorem shift4_clash_tree : ∀ (p : BPat) (t : BTree), (shift4 p).clash (.ofTree t) = p.clash (.ofTree t)
  | .pair a b, .pair c d => by
      simp only [shift4, BPat.ofTree, BPat.clash, shift4_clash_tree a c, shift4_clash_tree b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf => rfl
  | .var _, _ => by simp only [shift4, BPat.clash]

theorem varsLt_shift4 {M : ℕ} : ∀ p : BPat, (shift4 p).varsLt (M + 4) = p.varsLt M
  | .var n => by simp [shift4, BPat.varsLt]
  | .leaf => rfl
  | .pair a b => by simp only [shift4, BPat.varsLt, varsLt_shift4 a, varsLt_shift4 b]

theorem occurs_shift4 (n : ℕ) : ∀ p : BPat, (shift4 p).occurs (n + 4) = p.occurs n
  | .var m => by simp [shift4, BPat.occurs]
  | .leaf => rfl
  | .pair a b => by simp only [shift4, BPat.occurs, occurs_shift4 n a, occurs_shift4 n b]

theorem occurs_shift4_lt {n : ℕ} (hn : n < 4) : ∀ p : BPat, (shift4 p).occurs n = false
  | .var m => by simp only [shift4, BPat.occurs, beq_eq_false_iff_ne]; omega
  | .leaf => rfl
  | .pair a b => by simp only [shift4, BPat.occurs, occurs_shift4_lt hn a, occurs_shift4_lt hn b, Bool.or_false]

/-! ## Unary numeral decoding and validation arithmetic -/

/-- Exact partial decoder of unary numerals `bNum n`. -/
def bNumOf : BTree → Option ℕ
  | .leaf => some 0
  | .pair .leaf r => (bNumOf r).map Nat.succ
  | .pair (.pair _ _) _ => none

theorem bNumOf_bNum : ∀ n : ℕ, bNumOf (bNum n) = some n
  | 0 => rfl
  | n + 1 => by simp [bNum, bNumOf, bNumOf_bNum n]

theorem bNumOf_eq_some_iff : ∀ {t : BTree} {n : ℕ}, bNumOf t = some n ↔ t = bNum n
  | .leaf, n => by
      cases n <;> simp [bNumOf, bNum]
  | .pair .leaf r, n => by
      cases n with
      | zero => simp [bNumOf, bNum]
      | succ m =>
        simp only [bNumOf, Option.map_eq_some_iff, bNum, BTree.pair.injEq, true_and]
        constructor
        · rintro ⟨k, hk, hkm⟩
          cases hkm
          exact bNumOf_eq_some_iff.mp hk
        · intro hr
          exact ⟨m, bNumOf_eq_some_iff.mpr hr, rfl⟩
  | .pair (.pair a b) r, n => by
      cases n <;> simp [bNumOf, bNum]

theorem primrec_bNumOf : Primrec bNumOf := by
  let step : List (Option ℕ) → Option ℕ := fun L =>
    Nat.casesOn L.length (some 0) fun n =>
      if n.unpair.1 = 0 then (L.getD n.unpair.2 none).map Nat.succ else none
  have hstep : Primrec step := by
    refine Primrec.nat_casesOn Primrec.list_length (Primrec.const (some 0)) ?_
    have hget : Primrec fun p : List (Option ℕ) × ℕ => p.1.getD p.2.unpair.2 none :=
      (Primrec.list_getD (none : Option ℕ)).comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    exact (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0))
      (Primrec.option_map hget (Primrec.succ.comp Primrec.snd).to₂)
      (Primrec.const (none : Option ℕ))).to₂
  have hF : Primrec₂ fun (_ : Unit) (n : ℕ) => bNumOf (codeTree n) := by
    refine Primrec.nat_strong_rec (fun _ n => bNumOf (codeTree n))
      (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    cases n with
    | zero => simp [step, codeTree, bNumOf]
    | succ n =>
      have hr := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      simp only [step, List.length_map, List.length_range, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      rw [codeTree]
      cases hl : n.unpair.1 with
      | zero =>
        have hleaf : codeTree 0 = .leaf := by rw [codeTree]
        simp [hleaf, bNumOf]
      | succ k =>
        have hpair : codeTree (k + 1) = .pair (codeTree k.unpair.1) (codeTree k.unpair.2) := by
          rw [codeTree]
        simp [hpair, bNumOf]
  exact (hF.comp (Primrec.const ()) primrec_treeCode).of_eq fun t => by
    show bNumOf (codeTree (treeCode t)) = bNumOf t
    rw [codeTree_treeCode]

/-- Accumulator result of peeling `m` unary `pair leaf _` layers onto `acc`. -/
def bNumAdd : ℕ → BTree → BTree
  | 0, acc => acc
  | m + 1, acc => bNumAdd m (.pair .leaf acc)

theorem bNumAdd_bNum (m : ℕ) : ∀ n : ℕ, bNumAdd m (bNum n) = bNum (m + n) := by
  induction m with
  | zero => intro n; simp [bNumAdd]
  | succ m ih =>
    intro n
    change bNumAdd m (bNum (n + 1)) = bNum (m + 1 + n)
    rw [ih (n + 1)]
    congr 1; omega

theorem bNumAdd_leaf (m : ℕ) : bNumAdd m .leaf = bNum m := by
  simpa [bNum] using bNumAdd_bNum m 0

theorem bNumAdd_eq_bNum_iff (m : ℕ) :
    ∀ acc : BTree, (∃ k, bNumAdd m acc = bNum k) ↔ ∃ n, acc = bNum n := by
  induction m with
  | zero => intro acc; rfl
  | succ m ih =>
    intro acc
    rw [bNumAdd, ih (.pair .leaf acc)]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => cases hn
      | succ n =>
        simp only [bNum, BTree.pair.injEq] at hn
        exact ⟨n, hn.2⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩

theorem depth_bNum : ∀ n : ℕ, depth (bNum n) = n
  | 0 => rfl
  | n + 1 => by simp [bNum, depth, depth_bNum n]

/-! ## State constructors and the 23-rule restart system -/

abbrev tagRun : BTree := .pair .leaf .leaf
abbrev pTagRun : BPat := .pair .leaf .leaf
abbrev tagVal : BTree := .pair (.pair .leaf .leaf) .leaf
abbrev pTagVal : BPat := .pair (.pair .leaf .leaf) .leaf

/-- Outputs of `restartSystem`: both pairs with left = `leaf`, pairwise distinct and clashing
with both `tagRun` and `tagVal`. -/
def fOut0 : BTree := .pair .leaf (.pair .leaf .leaf)
def fOut1 : BTree := .pair .leaf (.pair (.pair .leaf .leaf) .leaf)

def runSt (a x k K : BTree) : BTree := .pair tagRun (.pair a (.pair x (.pair k K)))
def pRunSt (a x k K : BPat) : BPat := .pair pTagRun (.pair a (.pair x (.pair k K)))
def valSt (cur acc nextK : BTree) : BTree := .pair tagVal (.pair cur (.pair acc nextK))
def pValSt (cur acc nextK : BPat) : BPat := .pair pTagVal (.pair cur (.pair acc nextK))

/-- Canonical starting configuration for testing `c` on `[e, x]`. -/
def restartStart (x : ℕ) : BTree := valSt (bNum x) .leaf .leaf

/-- **The system with restarts, 23 rules,** for program `c` and closed parameter `e`.
Rule 20 (`val_done`) is the **only** rule mentioning `c` or `e`. -/
def restartSystem (c : Code) (e : ℕ) : System where
  rules :=
    machine.rules.map (fun r =>
      (pRunSt (shift4 r.1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
       pRunSt (shift4 r.2) (.var 3) (.var 1) (.var 2))) ++
    [(pRunSt (.var 0) (.var 1) .leaf (.var 2),
        pValSt (.var 1) .leaf (.pair .leaf (.var 2))),
     (pValSt (.pair .leaf (.var 0)) (.var 1) (.var 2),
        pValSt (.var 0) (.pair .leaf (.var 1)) (.var 2)),
     (pValSt .leaf (.var 0) (.var 1),
        pRunSt (initPat2 c (bNum e) (.var 0)) (.var 0) (.var 1) (.var 1)),
     (pRunSt (.ofTree machine.out0) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
        .ofTree fOut0),
     (pRunSt (.ofTree machine.out1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
        .ofTree fOut1)]
  out0 := fOut0
  out1 := fOut1

theorem restartSystem_rule_count (c : Code) (e : ℕ) :
    (restartSystem c e).rules.length = 23 := by
  simp [restartSystem, machine]

theorem restartSystem_check (c : Code) (e : ℕ) : (restartSystem c e).check 11 = true := by
  have hm : machine.check 7 = true := by decide
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hm ⊢
  obtain ⟨⟨⟨hvars, hclash⟩, hout⟩, hne⟩ := hm
  have mem : ∀ r ∈ (restartSystem c e).rules,
      (∃ r₀ ∈ machine.rules,
        r = (pRunSt (shift4 r₀.1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
             pRunSt (shift4 r₀.2) (.var 3) (.var 1) (.var 2))) ∨
      r = (pRunSt (.var 0) (.var 1) .leaf (.var 2),
             pValSt (.var 1) .leaf (.pair .leaf (.var 2))) ∨
      r = (pValSt (.pair .leaf (.var 0)) (.var 1) (.var 2),
             pValSt (.var 0) (.pair .leaf (.var 1)) (.var 2)) ∨
      r = (pValSt .leaf (.var 0) (.var 1),
             pRunSt (initPat2 c (bNum e) (.var 0)) (.var 0) (.var 1) (.var 1)) ∨
      r = (pRunSt (.ofTree machine.out0) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
             .ofTree fOut0) ∨
      r = (pRunSt (.ofTree machine.out1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
             .ofTree fOut1) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
      exact Or.inl ⟨r₀, h₀, rfl⟩
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using Or.inr hr
  refine ⟨⟨⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩, fun r hr => ?_⟩, show fOut0 ≠ fOut1 by decide⟩
  · rcases mem r hr with ⟨r₀, h₀, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [pRunSt, pTagRun, BPat.varsLt, varsLt_shift4, (hvars r₀ h₀).1], fun x _ => ?_⟩
      rcases Nat.lt_or_ge x 4 with hx | hx
      · simp only [pRunSt, pTagRun, BPat.occurs, occurs_shift4_lt hx]
        interval_cases x <;> simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hx
        rcases Bool.eq_false_or_eq_true (r₀.2.occurs n) with ho | ho
        · refine Or.inr ?_
          rcases (hvars r₀ h₀).2 n (BPat.occurs_lt _ (hvars r₀ h₀).1 n ho) with h | h
          · rw [ho] at h; cases h
          · simp [pRunSt, pTagRun, BPat.occurs, occurs_shift4, h]
        · exact Or.inl (by simp [pRunSt, pTagRun, BPat.occurs, occurs_shift4, ho])
    · refine ⟨by decide, fun x _ => ?_⟩
      simp only [pRunSt, pValSt, pTagRun, pTagVal, BPat.occurs]
      by_cases h1 : (1 == x) = true
      · exact Or.inr (by simp [h1])
      · by_cases h2 : (2 == x) = true
        · exact Or.inr (by simp [h2])
        · exact Or.inl (by simp [h1, h2])
    · refine ⟨by decide, fun x _ => ?_⟩
      simp only [pValSt, pTagVal, BPat.occurs]
      by_cases h0 : (0 == x) = true
      · exact Or.inr (by simp [h0])
      · by_cases h1 : (1 == x) = true
        · exact Or.inr (by simp [h1])
        · by_cases h2 : (2 == x) = true
          · exact Or.inr (by simp [h2])
          · exact Or.inl (by simp [h0, h1, h2])
    · refine ⟨by simp [pRunSt, pTagRun, BPat.varsLt, initPat2_varsLt], fun x _ => ?_⟩
      simp only [pRunSt, pValSt, pTagRun, pTagVal, BPat.occurs, initPat2_occurs]
      by_cases h0 : (0 == x) = true
      · exact Or.inr (by simp [h0])
      · by_cases h1 : (1 == x) = true
        · exact Or.inr (by simp [h1])
        · exact Or.inl (by simp [h0, h1])
    · exact ⟨by decide, fun x _ => Or.inl (by simp [fOut0, BPat.ofTree, BPat.occurs])⟩
    · exact ⟨by decide, fun x _ => Or.inl (by simp [fOut1, BPat.ofTree, BPat.occurs])⟩
  · rcases mem r hr with ⟨r₀, h₀, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem r' hr' with ⟨r₁, h₁, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · rcases hclash r₀ h₀ r₁ h₁ with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [pRunSt, pTagRun, BPat.clash, shift4_clash, hc])
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (by decide)
      | (have := (hout r₀ h₀).1; have := (hout r₀ h₀).2; exact Or.inr (by simp [pRunSt, pValSt, pTagRun, pTagVal, BPat.clash, shift4_clash_tree, (hout r₀ h₀).1, (hout r₀ h₀).2]))
      | (have := (hout r₁ h₁).1; have := (hout r₁ h₁).2; exact Or.inr (by simp [pRunSt, pValSt, pTagRun, pTagVal, BPat.clash, clash_comm _ (shift4 _), shift4_clash_tree, (hout r₁ h₁).1, (hout r₁ h₁).2]))
      | exact Or.inr (by simp [pRunSt, pValSt, pTagRun, pTagVal, BPat.clash])
  · rcases mem r hr with ⟨r₀, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
      simp [restartSystem, fOut0, fOut1, pRunSt, pValSt, pTagRun, pTagVal, BPat.ofTree, BPat.clash]

theorem restartSystem_deterministic (c : Code) (e : ℕ) : (restartSystem c e).Deterministic :=
  System.deterministic_of_check (restartSystem_check c e)

/-! ## Step semantics and inversion -/

section RestartSemantics

variable {c : Code} {e : ℕ}

/-- Output correspondence between `machine` and `restartSystem c e`. -/
inductive FMatches : BTree → BTree → Prop
  | first : FMatches machine.out0 fOut0
  | second : FMatches machine.out1 fOut1

theorem FMatches.unique {o o' O : BTree} (h : FMatches o O) (h' : FMatches o' O) : o = o' := by
  generalize hO : O = O' at h'
  cases h <;> cases h' <;> first | rfl | simp [fOut0, fOut1] at hO

theorem FMatches.ne_runSt {o O : BTree} (h : FMatches o O) (a x k K : BTree) : runSt a x k K ≠ O := by
  cases h <;> simp [runSt, tagRun, fOut0, fOut1]

theorem FMatches.ne_valSt {o O : BTree} (h : FMatches o O) (cur acc nextK : BTree) :
    valSt cur acc nextK ≠ O := by
  cases h <;> simp [valSt, tagVal, fOut0, fOut1]

theorem FMatches.final {o O : BTree} (h : FMatches o O) : (restartSystem c e).next O = O := by
  cases h
  · exact System.next_of_stuck (restartSystem_deterministic c e).final0
  · exact System.next_of_stuck (restartSystem_deterministic c e).final1

theorem restart_step_machine {a b : BTree} (h : machine.Step a b) (x v k K : BTree) :
    (restartSystem c e).Step (runSt a x (.pair v k) K) (runSt b x k K) := by
  obtain ⟨r, hr, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩),
    fun | 0 => v | 1 => k | 2 => K | 3 => x | n + 4 => θ n, ?_, ?_⟩ <;>
    simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, shift4_subst]

theorem restart_step_reset (a x K : BTree) :
    (restartSystem c e).Step (runSt a x .leaf K) (valSt x .leaf (.pair .leaf K)) :=
  ⟨_, List.mem_append_right _ List.mem_cons_self,
    fun | 0 => a | 1 => x | _ => K, rfl, rfl⟩

theorem restart_step_val_peel (cur acc nextK : BTree) :
    (restartSystem c e).Step (valSt (.pair .leaf cur) acc nextK) (valSt cur (.pair .leaf acc) nextK) :=
  ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun | 0 => cur | 1 => acc | _ => nextK, rfl, rfl⟩

theorem restart_step_val_done (acc nextK : BTree) :
    (restartSystem c e).Step (valSt .leaf acc nextK)
      (runSt (initTree2 c (bNum e) acc) acc nextK nextK) :=
  ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun | 0 => acc | _ => nextK, rfl,
    by simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, initPat2_subst]⟩

theorem FMatches.step {o O : BTree} (h : FMatches o O) (x v k K : BTree) :
    (restartSystem c e).Step (runSt o x (.pair v k) K) O := by
  cases h
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))),
      fun | 0 => v | 1 => k | 2 => K | _ => x,
      by simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, BPat.ofTree_subst], rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
      fun | 0 => v | 1 => k | 2 => K | _ => x,
      by simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, BPat.ofTree_subst], rfl⟩

theorem restart_step_form {s y : BTree} (h : (restartSystem c e).Step s y) :
    (∃ a x k K, s = runSt a x k K) ∨ (∃ cur acc nextK, s = valSt cur acc nextK) := by
  obtain ⟨r, hr, θ, rfl, _⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
    exact Or.inl ⟨_, _, _, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, _, _, _, rfl⟩
    · exact Or.inr ⟨_, _, _, rfl⟩
    · exact Or.inr ⟨_, _, _, rfl⟩
    · exact Or.inl ⟨_, _, _, _, rfl⟩
    · exact Or.inl ⟨_, _, _, _, rfl⟩

theorem restart_runSt_cases {a x k K y : BTree}
    (h : (restartSystem c e).Step (runSt a x k K) y) :
    (k = .leaf ∧ y = valSt x .leaf (.pair .leaf K)) ∨
    ∃ v k', k = .pair v k' ∧
      ((∃ b, machine.Step a b ∧ y = runSt b x k' K) ∨
       (∃ o, a = o ∧ FMatches o y)) := by
  obtain ⟨r, hr, θ, hx, rfl⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
    simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, shift4_subst, BTree.pair.injEq] at hx
    obtain ⟨_, ha, hx1, hk, hK⟩ := hx
    exact Or.inr ⟨θ 0, θ 1, hk, Or.inl ⟨r₀.2.subst (fun n => θ (n + 4)),
      ⟨r₀, h₀, fun n => θ (n + 4), ha, rfl⟩,
      by simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, shift4_subst, ← hx1, ← hK]⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, BTree.pair.injEq] at hx
      obtain ⟨_, _, hx1, hk, hK⟩ := hx
      exact Or.inl ⟨hk, by simp only [pValSt, valSt, pTagVal, tagVal, BPat.subst, ← hx1, ← hK]⟩
    · simp [pValSt, runSt, pTagVal, tagRun, BPat.subst] at hx
    · simp [pValSt, runSt, pTagVal, tagRun, BPat.subst] at hx
    · simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
      obtain ⟨_, ha, _, hk, _⟩ := hx
      exact Or.inr ⟨θ 0, θ 1, hk, Or.inr ⟨machine.out0, ha, by simpa [BPat.ofTree_subst] using FMatches.first⟩⟩
    · simp only [pRunSt, runSt, pTagRun, tagRun, BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
      obtain ⟨_, ha, _, hk, _⟩ := hx
      exact Or.inr ⟨θ 0, θ 1, hk, Or.inr ⟨machine.out1, ha, by simpa [BPat.ofTree_subst] using FMatches.second⟩⟩

theorem restart_valSt_stuck_of_pair_left (u v r acc nextK y : BTree) :
    ¬ (restartSystem c e).Step (valSt (.pair (.pair u v) r) acc nextK) y := by
  rintro ⟨rl, hr, θ, hx, _⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
    simp [pRunSt, valSt, pTagRun, tagVal, BPat.subst] at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [pRunSt, pValSt, valSt, pTagRun, pTagVal, tagVal, BPat.subst] at hx

/-- Validation of a valid unary numeral `bNum m` finishes in `m + 1` steps. -/
theorem valSt_bNum_steps (m : ℕ) : ∀ (acc nextK : BTree),
    (restartSystem c e).next^[m + 1] (valSt (bNum m) acc nextK) =
      runSt (initTree2 c (bNum e) (bNumAdd m acc)) (bNumAdd m acc) nextK nextK := by
  induction m with
  | zero =>
    intro acc nextK
    rw [Function.iterate_one, bNum,
      (restartSystem_deterministic c e).next_of_step (restart_step_val_done acc nextK)]
    rfl
  | succ m ih =>
    intro acc nextK
    rw [Function.iterate_succ_apply, bNum,
      (restartSystem_deterministic c e).next_of_step (restart_step_val_peel (bNum m) acc nextK)]
    exact ih (.pair .leaf acc) nextK

/-- A non-numeral `cur` in `valSt cur acc nextK` gets permanently stuck before reaching `O`. -/
theorem valSt_not_bNum_no_reach {o O : BTree} (hO : FMatches o O) :
    ∀ (cur acc nextK : BTree), bNumOf cur = none →
      ¬ (restartSystem c e).Reach (valSt cur acc nextK) O := by
  intro cur
  induction cur with
  | leaf => intro _ _ h; simp [bNumOf] at h
  | pair l r _ ihr =>
    intro acc nextK h
    cases l with
    | leaf =>
      simp only [bNumOf, Option.map_eq_none_iff] at h
      rintro ⟨n, hn⟩
      cases n with
      | zero => exact hO.ne_valSt _ _ _ hn
      | succ n =>
        rw [Function.iterate_succ_apply,
          (restartSystem_deterministic c e).next_of_step (restart_step_val_peel r acc nextK)] at hn
        exact ihr (.pair .leaf acc) nextK h ⟨n, hn⟩
    | pair u v =>
      rintro ⟨n, hn⟩
      rw [System.iterate_fixed (System.next_of_stuck (restart_valSt_stuck_of_pair_left u v r acc nextK))] at hn
      exact hO.ne_valSt _ _ _ hn

/-- Forward bounded simulation inside `runSt` (analogous to `UniformExtraction.runs_out`). -/
theorem restart_runs_out {o O : BTree} (hO : FMatches o O) (x K : BTree) :
    ∀ (k a : BTree) (n : ℕ), machine.next^[n] a = o →
      ReflTransGen (restartSystem c e).Step (runSt a x k K) O ∨
      (depth k ≤ n ∧
        ReflTransGen (restartSystem c e).Step (runSt a x k K) (valSt x .leaf (.pair .leaf K)))
  | .leaf, a, n, _ => Or.inr ⟨Nat.zero_le n, .single (restart_step_reset a x K)⟩
  | .pair v k, a, n, h => by
    rcases System.step_or_stuck (S := machine) a with hs | hs
    · cases n with
      | zero =>
        obtain rfl : a = o := h
        exact Or.inl (.single (hO.step x v k K))
      | succ n =>
        rw [Function.iterate_succ_apply] at h
        exact (restart_runs_out hO x K k _ n h).imp (.head (restart_step_machine hs x v k K))
          fun ⟨h1, h2⟩ => ⟨Nat.succ_le_succ h1, .head (restart_step_machine hs x v k K) h2⟩
    · rw [System.iterate_fixed (System.next_of_stuck hs)] at h
      subst h
      exact Or.inl (.single (hO.step x v k K))

/-- If `machine` reaches `o` from `cN c .halt [e, m]`, then `restartSystem c e` reaches `O` from
`valSt (bNum m) .leaf K` for every initial allowance `K`. -/
theorem restart_reaches_of_val {o O : BTree} (hO : FMatches o O) {m n : ℕ}
    (h : machine.next^[n] (cN c .halt [e, m]) = o) :
    ∀ (d : ℕ) (K : BTree), n < depth K + d →
      ReflTransGen (restartSystem c e).Step (valSt (bNum m) .leaf K) O := by
  intro d
  induction d with
  | zero =>
    intro K hK
    have hval : ReflTransGen (restartSystem c e).Step (valSt (bNum m) .leaf K)
        (runSt (cN c .halt [e, m]) (bNum m) K K) := by
      have hst := valSt_bNum_steps (c := c) (e := e) m .leaf K
      rw [bNumAdd_leaf m, initTree2_bNum] at hst
      exact (restartSystem_deterministic c e).reach_iff.mp ⟨m + 1, hst⟩
    exact hval.trans ((restart_runs_out hO (bNum m) K K _ n h).elim id fun h => absurd h.1 (by omega))
  | succ d ih =>
    intro K hK
    have hval : ReflTransGen (restartSystem c e).Step (valSt (bNum m) .leaf K)
        (runSt (cN c .halt [e, m]) (bNum m) K K) := by
      have hst := valSt_bNum_steps (c := c) (e := e) m .leaf K
      rw [bNumAdd_leaf m, initTree2_bNum] at hst
      exact (restartSystem_deterministic c e).reach_iff.mp ⟨m + 1, hst⟩
    exact hval.trans ((restart_runs_out hO (bNum m) K K _ n h).elim id fun h =>
      h.2.trans (ih (.pair .leaf K) (by show n < depth K + 1 + d; omega)))

/-- **Canonical invariance**: once `runSt a (bNum m) k K` holds a state `a` reachable from
`cN c .halt [e, m]`, reaching `O` implies `machine.Reach (cN c .halt [e, m]) o`. -/
theorem restart_canonical_reach_imp {o O : BTree} (hO : FMatches o O) (m : ℕ) :
    ∀ (n : ℕ) (a k K : BTree),
      machine.Reach (cN c .halt [e, m]) a →
      (restartSystem c e).next^[n] (runSt a (bNum m) k K) = O →
      machine.Reach (cN c .halt [e, m]) o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a k K ha hn
    cases n with
    | zero => exact absurd hn (hO.ne_runSt a (bNum m) k K)
    | succ n =>
      rcases System.step_or_stuck (S := restartSystem c e) (runSt a (bNum m) k K) with hs | hs
      · rw [Function.iterate_succ_apply] at hn
        rcases restart_runSt_cases hs with ⟨rfl, hy⟩ | ⟨v, k', rfl, ⟨b, hstep, hy⟩ | ⟨o', rfl, ho'⟩⟩
        · rw [hy] at hn
          -- Wait `m + 1` steps for validation to finish:
          have hval := valSt_bNum_steps (c := c) (e := e) m .leaf (.pair .leaf K)
          rw [bNumAdd_leaf m, initTree2_bNum] at hval
          by_cases hle : m + 1 ≤ n
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hle
            rw [hr, Function.iterate_add_apply, hval] at hn
            exact ih r (by omega) _ _ _ ⟨0, rfl⟩ hn
          · -- If `n < m + 1`, after `n` steps of `valSt (bNum m)` we are still at a `valSt ≠ O`.
            have hstill : ∀ (j m' : ℕ) (acc' K' : BTree), j ≤ m' →
                ∃ cur' acc'', (restartSystem c e).next^[j] (valSt (bNum m') acc' K') = valSt cur' acc'' K' := by
              intro j
              induction j with
              | zero => intro m' acc' K' _; exact ⟨bNum m', acc', rfl⟩
              | succ j ihj =>
                intro m' acc' K' hj
                cases m' with
                | zero => omega
                | succ m' =>
                  rw [Function.iterate_succ_apply, bNum,
                    (restartSystem_deterministic c e).next_of_step (restart_step_val_peel (bNum m') acc' K')]
                  exact ihj m' (.pair .leaf acc') K' (by omega)
            obtain ⟨cur', acc'', hst⟩ := hstill n m .leaf (.pair .leaf K) (by omega)
            rw [hst] at hn
            exact absurd hn (hO.ne_valSt cur' acc'' (.pair .leaf K))
        · rw [hy] at hn
          obtain ⟨j, hj⟩ := ha
          have hb : machine.Reach (cN c .halt [e, m]) b :=
            ⟨j + 1, by rw [Function.iterate_succ_apply', hj, machine_deterministic.next_of_step hstep]⟩
          exact ih n (Nat.lt_succ_self n) b k' K hb hn
        · rw [System.iterate_fixed (ho'.final (c := c) (e := e))] at hn
          rw [hn] at ho'
          rw [ho'.unique hO] at ha
          exact ha
      · rw [System.iterate_fixed (System.next_of_stuck hs)] at hn
        exact absurd hn (hO.ne_runSt a (bNum m) k K)

/-- From any reset state `valSt x .leaf K`, reaching `O` forces `x = bNum m` and
`machine.Reach (cN c .halt [e, m]) o`. -/
theorem restart_reset_reach_imp {o O : BTree} (hO : FMatches o O) {x K : BTree}
    (h : (restartSystem c e).Reach (valSt x .leaf K) O) :
    ∃ m, x = bNum m ∧ machine.Reach (cN c .halt [e, m]) o := by
  cases hx : bNumOf x with
  | none => exact absurd h (valSt_not_bNum_no_reach hO x .leaf K hx)
  | some m =>
    have hxm : x = bNum m := bNumOf_eq_some_iff.mp hx
    subst hxm
    obtain ⟨n, hn⟩ := h
    have hval := valSt_bNum_steps (c := c) (e := e) m .leaf K
    rw [bNumAdd_leaf m, initTree2_bNum] at hval
    have hn_run : (restartSystem c e).next^[n] (runSt (cN c .halt [e, m]) (bNum m) K K) = O := by
      have htot : (restartSystem c e).next^[n + (m + 1)] (valSt (bNum m) .leaf K) = O := by
        rw [Nat.add_comm, Function.iterate_add_apply, hn, System.iterate_fixed (hO.final (c := c) (e := e))]
      rwa [Function.iterate_add_apply, hval] at htot
    exact ⟨m, rfl, restart_canonical_reach_imp hO m n _ K K ⟨0, rfl⟩ hn_run⟩

/-- Exact reflection on canonical starting states `restartStart x`. -/
theorem restart_start_reach_iff {o O : BTree} (hO : FMatches o O) (x : ℕ) :
    (restartSystem c e).Reach (restartStart x) O ↔ machine.Reach (cN c .halt [e, x]) o := by
  constructor
  · intro h
    obtain ⟨m, hm, hr⟩ := restart_reset_reach_imp hO h
    have hmx : x = m := bNum_injective hm
    subst hmx
    exact hr
  · rintro ⟨n, hn⟩
    exact (restartSystem_deterministic c e).reach_iff.mpr
      (restart_reaches_of_val hO hn (n + 1) .leaf (by omega))

/-- **Output classification for arbitrary `runSt a x k K`**:
either `O` is reached before the first reset (within `depth k + 1` steps), or `x = bNum m` and
`machine` reaches `o` from `cN c .halt [e, m]`. -/
theorem restart_runSt_output_cases {o O : BTree} (hO : FMatches o O) :
    ∀ (n : ℕ) (a x k K : BTree),
      (restartSystem c e).next^[n] (runSt a x k K) = O →
      (restartSystem c e).next^[depth k + 1] (runSt a x k K) = O ∨
        ∃ m, x = bNum m ∧ machine.Reach (cN c .halt [e, m]) o := by
  intro n
  induction n with
  | zero => intro a x k K h; exact absurd h (hO.ne_runSt a x k K)
  | succ n ih =>
    intro a x k K h
    rcases System.step_or_stuck (S := restartSystem c e) (runSt a x k K) with hs | hs
    · rw [Function.iterate_succ_apply] at h
      rcases restart_runSt_cases hs with ⟨rfl, hy⟩ | ⟨v, k', rfl, ⟨b, _, hy⟩ | ⟨o', rfl, ho'⟩⟩
      · rw [hy] at h
        exact Or.inr (restart_reset_reach_imp hO ⟨n, h⟩)
      · rw [hy] at h
        refine (ih b x k' K h).imp_left fun h1 => ?_
        rw [depth, Function.iterate_succ_apply, hy]
        exact h1
      · have hstep : (restartSystem c e).next (runSt a x (.pair v k') K) = O := by
          rwa [System.iterate_fixed (ho'.final (c := c) (e := e))] at h
        refine Or.inl ?_
        rw [Function.iterate_succ_apply, hstep, System.iterate_fixed (hO.final (c := c) (e := e))]
    · rw [System.iterate_fixed (System.next_of_stuck hs)] at h
      exact absurd h (hO.ne_runSt a x k K)

/-- **Output classification for arbitrary `valSt cur acc nextK`**:
if `O` is reached, then `cur = bNum m` and either `O` is reached within `m + 1 + depth nextK + 1`
steps, or `acc = bNum k` and `machine` reaches `o` from `cN c .halt [e, m + k]`. -/
theorem restart_valSt_output_cases {o O : BTree} (hO : FMatches o O) {cur acc nextK : BTree}
    (h : (restartSystem c e).Reach (valSt cur acc nextK) O) :
    ∃ m, cur = bNum m ∧
      ((restartSystem c e).next^[m + 1 + depth nextK + 1] (valSt cur acc nextK) = O ∨
        ∃ k, acc = bNum k ∧ machine.Reach (cN c .halt [e, m + k]) o) := by
  cases hcur : bNumOf cur with
  | none => exact absurd h (valSt_not_bNum_no_reach hO cur acc nextK hcur)
  | some m =>
    have hcm : cur = bNum m := bNumOf_eq_some_iff.mp hcur
    subst hcm
    refine ⟨m, rfl, ?_⟩
    obtain ⟨n, hn⟩ := h
    have hval := valSt_bNum_steps (c := c) (e := e) m acc nextK
    have hn_run : (restartSystem c e).next^[n]
        (runSt (initTree2 c (bNum e) (bNumAdd m acc)) (bNumAdd m acc) nextK nextK) = O := by
      have htot : (restartSystem c e).next^[n + (m + 1)] (valSt (bNum m) acc nextK) = O := by
        rw [Nat.add_comm, Function.iterate_add_apply, hn, System.iterate_fixed (hO.final (c := c) (e := e))]
      rwa [Function.iterate_add_apply, hval] at htot
    rcases restart_runSt_output_cases hO n _ _ nextK nextK hn_run with hfast | ⟨r, hr, hreach⟩
    · left
      have hadd : m + 1 + depth nextK + 1 = (depth nextK + 1) + (m + 1) := by omega
      rw [hadd, Function.iterate_add_apply, hval, hfast]
    · right
      obtain ⟨k, hk⟩ := (bNumAdd_eq_bNum_iff m acc).mp ⟨r, hr⟩
      subst hk
      rw [bNumAdd_bNum] at hr
      have hrk : m + k = r := bNum_injective hr
      subst hrk
      exact ⟨k, rfl, hreach⟩

/-- Size bound: `depth k + 1 ≤ 2 * treeCode (runSt a x k K) + 2`. -/
private theorem depth_le_runSt_bound (a x k K : BTree) :
    depth k + 1 ≤ 2 * treeCode (runSt a x k K) + 2 := by
  have h1 : depth k ≤ treeCode k := depth_le_code k
  have h2 : treeCode k ≤ treeCode (.pair k K) := (Nat.left_le_pair _ _).trans (Nat.le_succ _)
  have h3 : treeCode (.pair k K) ≤ treeCode (.pair x (.pair k K)) := (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  have h4 : treeCode (.pair x (.pair k K)) ≤ treeCode (.pair a (.pair x (.pair k K))) :=
    (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  have h5 : treeCode (.pair a (.pair x (.pair k K))) ≤ treeCode (runSt a x k K) :=
    (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  omega

/-- Size bound: `m + 1 + depth nextK + 1 ≤ 2 * treeCode (valSt (bNum m) acc nextK) + 2`. -/
private theorem depth_le_valSt_bound (m : ℕ) (acc nextK : BTree) :
    m + 1 + depth nextK + 1 ≤ 2 * treeCode (valSt (bNum m) acc nextK) + 2 := by
  have hm : m ≤ treeCode (bNum m) := by simpa [depth_bNum] using depth_le_code (bNum m)
  have h1 : treeCode (bNum m) ≤ treeCode (.pair (bNum m) (.pair acc nextK)) :=
    (Nat.left_le_pair _ _).trans (Nat.le_succ _)
  have h2 : treeCode (.pair (bNum m) (.pair acc nextK)) ≤ treeCode (valSt (bNum m) acc nextK) :=
    (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  have hK : depth nextK ≤ treeCode nextK := depth_le_code nextK
  have h3 : treeCode nextK ≤ treeCode (.pair acc nextK) := (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  have h4 : treeCode (.pair acc nextK) ≤ treeCode (.pair (bNum m) (.pair acc nextK)) :=
    (Nat.right_le_pair _ _).trans (Nat.le_succ _)
  omega

/-- **Exact separability equivalence for `restartSystem c e`**:
`Separable (restartSystem c e)` holds **if and only if** the `0` and `1` output fibers of
`fun x => c.eval [e, x]` (projected to singleton outputs) are computably separable. -/
theorem restartSystem_separable_iff :
    Separable (restartSystem c e) ↔
      SeparableNat (fun x => (c.eval [e, x]).bind fun l =>
        match l with | [v] => Part.some v | _ => Part.none) := by
  let S := restartSystem c e
  have hSd : S.Deterministic := restartSystem_deterministic c e
  have h0_mem : ∀ x, (0 : ℕ) ∈ ((c.eval [e, x]).bind fun l =>
      match l with | [v] => Part.some v | _ => Part.none) ↔ [0] ∈ c.eval [e, x] := fun x => by
    constructor
    · intro h
      obtain ⟨l, hl, h0⟩ := Part.mem_bind_iff.mp h
      cases l with
      | nil => cases h0.1
      | cons v l' =>
        cases l' with
        | nil =>
          have hv : 0 = v := Part.mem_some_iff.mp h0
          subst hv; exact hl
        | cons _ _ => cases h0.1
    · intro h
      exact Part.mem_bind_iff.mpr ⟨[0], h, Part.mem_some 0⟩
  have h1_mem : ∀ x, (1 : ℕ) ∈ ((c.eval [e, x]).bind fun l =>
      match l with | [v] => Part.some v | _ => Part.none) ↔ [1] ∈ c.eval [e, x] := fun x => by
    constructor
    · intro h
      obtain ⟨l, hl, h1⟩ := Part.mem_bind_iff.mp h
      cases l with
      | nil => cases h1.1
      | cons v l' =>
        cases l' with
        | nil =>
          have hv : 1 = v := Part.mem_some_iff.mp h1
          subst hv; exact hl
        | cons _ _ => cases h1.1
    · intro h
      exact Part.mem_bind_iff.mpr ⟨[1], h, Part.mem_some 1⟩
  constructor
  · -- Pull back a separator `P` of `restartSystem c e` along `restartStart : ℕ → BTree`.
    rintro ⟨P, hP, hP0, hP1⟩
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hP
    have hstart : Primrec restartStart :=
      primrec_pair.comp (Primrec.const tagVal)
        (primrec_pair.comp primrec_bNum (Primrec.const (BTree.pair .leaf .leaf)))
    refine ⟨fun x => P (restartStart x),
      ComputablePred.computable_iff.mpr ⟨fun x => f (restartStart x), hf.comp hstart.to_comp,
        funext fun x => congrFun hfe (restartStart x)⟩, ?_, ?_⟩
    · intro x hx
      have h0 : [0] ∈ c.eval [e, x] := (h0_mem x).mp hx
      have hm : machine.Reach (cN c .halt [e, x]) machine.out0 :=
        (machine_reach_cR_halt_iff c [e, x] [0]).mpr h0
      exact hP0 _ ((restart_start_reach_iff FMatches.first x).mpr hm)
    · intro x hx
      have h1 : [1] ∈ c.eval [e, x] := (h1_mem x).mp hx
      have hm : machine.Reach (cN c .halt [e, x]) machine.out1 :=
        (machine_reach_cR_halt_iff c [e, x] [1]).mpr h1
      exact hP1 _ ((restart_start_reach_iff FMatches.second x).mpr hm)
  · -- Build a total computable separator of `restartSystem c e` from a separator of `c.eval [e, ·]`.
    rintro ⟨P, hP, hP0, hP1⟩
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hP
    -- Bounded prefix simulation up to `2 * treeCode s + 2` steps, plus canonical post-reset query.
    let boundStep : BTree → BTree := fun s => S.next^[2 * treeCode s + 2] s
    have hbound : Primrec boundStep :=
      Primrec.nat_iterate
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_treeCode) (Primrec.const 2))
        Primrec.id
        (S.primrec_next.comp Primrec.snd).to₂
    let postResetInput : BTree → Option ℕ := fun s =>
      if left s = tagRun then
        bNumOf (left (right (right s)))
      else if left s = tagVal then
        match bNumOf (left (right s)), bNumOf (left (right (right s))) with
        | some m, some k => some (m + k)
        | _, _ => none
      else none
    have hpost : Primrec postResetInput := by
      have h1 : Primrec fun s : BTree => bNumOf (left (right (right s))) :=
        primrec_bNumOf.comp (primrec_left.comp (primrec_right.comp primrec_right))
      have h2 : Primrec fun s : BTree => bNumOf (left (right s)) :=
        primrec_bNumOf.comp (primrec_left.comp primrec_right)
      have hvalBranch : Primrec fun s : BTree =>
          match bNumOf (left (right s)), bNumOf (left (right (right s))) with
          | some m, some k => some (m + k)
          | _, _ => none := by
        have hinner : Primrec₂ fun (s : BTree) (m : ℕ) =>
            Option.map (fun k => m + k) (bNumOf (left (right (right s)))) :=
          (Primrec.option_map (h1.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
        refine (Primrec.option_casesOn h2 (Primrec.const (none : Option ℕ)) hinner).of_eq fun s => ?_
        cases bNumOf (left (right s)) with
        | none => rfl
        | some m => cases bNumOf (left (right (right s))) <;> rfl
      exact Primrec.ite (Primrec.eq.comp primrec_left (Primrec.const tagRun)) h1
        (Primrec.ite (Primrec.eq.comp primrec_left (Primrec.const tagVal)) hvalBranch
          (Primrec.const (none : Option ℕ)))
    let sep : BTree → Bool := fun s =>
      if boundStep s = fOut0 then true
      else if boundStep s = fOut1 then false
      else match postResetInput s with
        | some n => f n
        | none => false
    have hsep : Computable sep := by
      have hpostBranch : Computable fun s : BTree =>
          match postResetInput s with
          | some n => f n
          | none => false :=
        (Computable.option_casesOn hpost.to_comp (Computable.const false)
          (hf.comp Computable.snd).to₂).of_eq fun s => by
          cases postResetInput s <;> rfl
      have hcond2 := Computable.cond
        ((Primrec.eq.comp hbound (Primrec.const fOut1)).decide).to_comp
        (Computable.const false) hpostBranch
      have hcond1 := Computable.cond
        ((Primrec.eq.comp hbound (Primrec.const fOut0)).decide).to_comp
        (Computable.const true) hcond2
      refine hcond1.of_eq fun s => ?_
      simp only [sep]
      by_cases h0 : boundStep s = fOut0
      · simp [h0]
      · by_cases h1 : boundStep s = fOut1 <;> simp [h0, h1]
    have hmono : ∀ {o O : BTree} (hO : FMatches o O) {s : BTree} {j : ℕ},
        j ≤ 2 * treeCode s + 2 → S.next^[j] s = O → boundStep s = O := by
      intro o O hO s j hle hj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
      show S.next^[2 * treeCode s + 2] s = O
      rw [hd, Function.iterate_add_apply, hj, System.iterate_fixed (hO.final (c := c) (e := e))]
    refine ⟨fun s => sep s = true, ComputablePred.computable_iff.mpr ⟨sep, hsep, rfl⟩, ?_, ?_⟩
    · -- `S.Reach s fOut0 → sep s = true`
      intro s hreach
      by_cases hb0 : boundStep s = fOut0
      · simp [sep, hb0]
      · have hb1 : boundStep s ≠ fOut1 := fun h1 => hSd.not_both hreach ⟨_, h1⟩
        simp only [sep, hb0, hb1, ↓reduceIte]
        rcases System.step_or_stuck (S := S) s with hs | hs
        · rcases restart_step_form hs with ⟨a, x, k, K, rfl⟩ | ⟨cur, acc, nextK, rfl⟩
          · obtain ⟨n, hn⟩ := hreach
            rcases restart_runSt_output_cases FMatches.first n a x k K hn with hfast | ⟨m, rfl, hm⟩
            · exact absurd (hmono FMatches.first (depth_le_runSt_bound a x k K) hfast) hb0
            · have hp : postResetInput (runSt a (bNum m) k K) = some m := by
                simp [postResetInput, runSt, left, right, bNumOf_bNum]
              rw [hp]
              have h0m : [0] ∈ c.eval [e, m] := (machine_reach_cR_halt_iff c [e, m] [0]).mp hm
              have hPm : P m := hP0 m ((h0_mem m).mpr h0m)
              have hfe_m := congrFun hfe m
              exact of_eq_true (eq_true hPm ▸ hfe_m.symm)
          · obtain ⟨m, rfl, hcases⟩ := restart_valSt_output_cases FMatches.first hreach
            rcases hcases with hfast | ⟨k, rfl, hm⟩
            · exact absurd (hmono FMatches.first (depth_le_valSt_bound m acc nextK) hfast) hb0
            · have hp : postResetInput (valSt (bNum m) (bNum k) nextK) = some (m + k) := by
                have hne : tagVal ≠ tagRun := by decide
                simp [postResetInput, valSt, left, right, hne, bNumOf_bNum]
              rw [hp]
              have h0m : [0] ∈ c.eval [e, m + k] := (machine_reach_cR_halt_iff c [e, m + k] [0]).mp hm
              have hPm : P (m + k) := hP0 (m + k) ((h0_mem (m + k)).mpr h0m)
              have hfe_m := congrFun hfe (m + k)
              exact of_eq_true (eq_true hPm ▸ hfe_m.symm)
        · obtain ⟨n, hn⟩ := hreach
          rw [System.iterate_fixed (System.next_of_stuck hs)] at hn
          subst hn
          exact absurd (System.iterate_fixed (System.next_of_stuck hs) (2 * treeCode fOut0 + 2)) hb0
    · -- `S.Reach s fOut1 → sep s ≠ true`
      intro s hreach
      have hb0 : boundStep s ≠ fOut0 := fun h0 => hSd.not_both ⟨_, h0⟩ hreach
      by_cases hb1 : boundStep s = fOut1
      · have hne : fOut1 ≠ fOut0 := by decide
        simp [sep, hb1, hne]
      · simp only [sep, hb0, hb1, ↓reduceIte]
        rcases System.step_or_stuck (S := S) s with hs | hs
        · rcases restart_step_form hs with ⟨a, x, k, K, rfl⟩ | ⟨cur, acc, nextK, rfl⟩
          · obtain ⟨n, hn⟩ := hreach
            rcases restart_runSt_output_cases FMatches.second n a x k K hn with hfast | ⟨m, rfl, hm⟩
            · exact absurd (hmono FMatches.second (depth_le_runSt_bound a x k K) hfast) hb1
            · have hp : postResetInput (runSt a (bNum m) k K) = some m := by
                simp [postResetInput, runSt, left, right, bNumOf_bNum]
              rw [hp]
              have h1m : [1] ∈ c.eval [e, m] := (machine_reach_cR_halt_iff c [e, m] [1]).mp hm
              have hPm : ¬ P m := hP1 m ((h1_mem m).mpr h1m)
              intro hft
              exact hPm (by rw [congrFun hfe m]; exact hft)
          · obtain ⟨m, rfl, hcases⟩ := restart_valSt_output_cases FMatches.second hreach
            rcases hcases with hfast | ⟨k, rfl, hm⟩
            · exact absurd (hmono FMatches.second (depth_le_valSt_bound m acc nextK) hfast) hb1
            · have hp : postResetInput (valSt (bNum m) (bNum k) nextK) = some (m + k) := by
                have hne : tagVal ≠ tagRun := by decide
                simp [postResetInput, valSt, left, right, hne, bNumOf_bNum]
              rw [hp]
              have h1m : [1] ∈ c.eval [e, m + k] := (machine_reach_cR_halt_iff c [e, m + k] [1]).mp hm
              have hPm : ¬ P (m + k) := hP1 (m + k) ((h1_mem (m + k)).mpr h1m)
              intro hft
              exact hPm (by rw [congrFun hfe (m + k)]; exact hft)
        · obtain ⟨n, hn⟩ := hreach
          rw [System.iterate_fixed (System.next_of_stuck hs)] at hn
          subst hn
          exact absurd (System.iterate_fixed (System.next_of_stuck hs) (2 * treeCode fOut1 + 2)) hb1

end RestartSemantics

/-! ## Single-site occurrence, primitive-recursive printing, and decidable template domain -/

/-- Exact structural decomposition: `bNum e` occurs at **exactly one** rule site (rule 20). -/
theorem restartSystem_single_site (c : Code) :
    ∃ (pre suf : List (BPat × BPat)),
      ∀ e : ℕ,
        (restartSystem c e).rules =
          pre ++ [(pValSt .leaf (.var 0) (.var 1),
                   pRunSt (initPat2 c (bNum e) (.var 0)) (.var 0) (.var 1) (.var 1))] ++ suf ∧
        (restartSystem c e).rules.length = 23 := by
  refine ⟨machine.rules.map (fun r =>
      (pRunSt (shift4 r.1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
       pRunSt (shift4 r.2) (.var 3) (.var 1) (.var 2))) ++
      [(pRunSt (.var 0) (.var 1) .leaf (.var 2),
          pValSt (.var 1) .leaf (.pair .leaf (.var 2))),
       (pValSt (.pair .leaf (.var 0)) (.var 1) (.var 2),
          pValSt (.var 0) (.pair .leaf (.var 1)) (.var 2))],
    [(pRunSt (.ofTree machine.out0) (.var 3) (.pair (.var 0) (.var 1)) (.var 2), .ofTree fOut0),
     (pRunSt (.ofTree machine.out1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2), .ofTree fOut1)],
    fun e => ⟨by simp [restartSystem, List.append_assoc], restartSystem_rule_count c e⟩⟩

/-- Printed TPTP CNF character codes for `restartSystem c e`. -/
def printRestartCodes (c : Code) (d : Bool) (e : ℕ) : List ℕ :=
  (print (inputEntries (restartSystem c e) ⟨d, true, true⟩)).map Char.toNat

/-- Full promise satisfied by **every** member `restartSystem c e` (including `e` with no computable model). -/
theorem restartSystem_promise (c : Code) (e : ℕ) (d : Bool) :
    let S := restartSystem c e
    let P := inputEntries S ⟨d, true, true⟩
    let F := finalBodies S d
    (∀ M : Interp, M.satisfies P ↔ ∀ C ∈ F, valid M C) ∧
    SelSaturated (effectiveSel S) (groundSet F) ∧
    (0 : Clause T) ∉ groundSet F ∧
    (∃ M : Interp, M.satisfies P) ∧
    ((∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies P ∧ ComputableModel I) ↔
      Separable S) := by
  have hchk := restartSystem_check c e
  have horth := Clauses.orthogonal_of_check hchk
  have hdet := System.deterministic_of_check hchk
  have hsub : groundSet (finalBodies (restartSystem c e) d) ⊆ Clauses.final (restartSystem c e) := by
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

/-- Exact split of `printRestartCodes c d e` as `fullPre ++ printTreeCodes (bNum e) ++ fullSuf`. -/
theorem printRestartCodes_split (c : Code) (d : Bool) :
    ∃ (fullPre fullSuf : List ℕ),
      ∀ e : ℕ, printRestartCodes c d e = fullPre ++ printTreeCodes (bNum e) ++ fullSuf := by
  let preRules : List (BPat × BPat) :=
    machine.rules.map (fun r =>
      (pRunSt (shift4 r.1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2),
       pRunSt (shift4 r.2) (.var 3) (.var 1) (.var 2))) ++
    [(pRunSt (.var 0) (.var 1) .leaf (.var 2),
        pValSt (.var 1) .leaf (.pair .leaf (.var 2))),
     (pValSt (.pair .leaf (.var 0)) (.var 1) (.var 2),
        pValSt (.var 0) (.pair .leaf (.var 1)) (.var 2))]
  let sufRules : List (BPat × BPat) :=
    [(pRunSt (.ofTree machine.out0) (.var 3) (.pair (.var 0) (.var 1)) (.var 2), .ofTree fOut0),
     (pRunSt (.ofTree machine.out1) (.var 3) (.pair (.var 0) (.var 1)) (.var 2), .ofTree fOut1)]
  let preEntries : List Entry :=
    [⟨['r', 'u', 'n', '0'], .axiom_, [eqL (tRun tZ (.var vC)) (.var vC)]⟩,
     ⟨['r', 'u', 'n', 's'], .axiom_, [eqL (tRun (tS (.var vT)) (.var vC)) (tRun (.var vT) (tStep (.var vC)))]⟩,
     ⟨['r', 'u', 'n', 'h', '0'], .axiom_, [eqL (tRun (.var vT) t0) t0]⟩,
     ⟨['r', 'u', 'n', 'h', '1'], .axiom_, [eqL (tRun (.var vT) t1) t1]⟩,
     ⟨['s', 't', '0'], .axiom_, [eqL (tStep t0) t0]⟩,
     ⟨['s', 't', '1'], .axiom_, [eqL (tStep t1) t1]⟩] ++
    (preRules.zipIdx.map fun r =>
      ⟨'m' :: Nat.toDigits 10 r.2, .axiom_, [eqL (tStep (ofPat r.1.1)) (ofPat r.1.2)]⟩)
  let sufEntries : List Entry :=
    ((sufRules.zipIdx (preRules.length + 1)).map fun r =>
      ⟨'m' :: Nat.toDigits 10 r.2, .axiom_, [eqL (tStep (ofPat r.1.1)) (ofPat r.1.2)]⟩) ++
    [⟨['h', 'a', 'l', 't', '0'], .axiom_, [eqL (tStep (ofTree fOut0)) t0]⟩,
     ⟨['h', 'a', 'l', 't', '1'], .axiom_, [eqL (tStep (ofTree fOut1)) t1]⟩] ++
    (if d then [⟨['d', 'i', 's', 't'], .axiom_, [neL t0 t1]⟩] else []) ++
    [⟨['c', '1'], .axiom_, [neL (tRun (.var vT) (.var vC)) t0, sepL (.var vC)]⟩,
     ⟨['c', '2'], .axiom_, [neL (tRun (.var vT) (.var vC)) t1, nsepL (.var vC)]⟩]
  let valDoneBody (t : BTree) : List Literal :=
    [eqL (tStep (ofPat (pValSt .leaf (.var 0) (.var 1))))
      (ofPat (pRunSt (initPat2 c t (.var 0)) (.var 0) (.var 1) (.var 1)))]
  let midEntry (t : BTree) : Entry :=
    ⟨'m' :: Nat.toDigits 10 preRules.length, .axiom_, valDoneBody t⟩
  have hmid_eq : ∀ e : ℕ, inputEntries (restartSystem c e) ⟨d, true, true⟩ =
      preEntries ++ [midEntry (bNum e)] ++ sufEntries := fun e => by
    have hrules : (restartSystem c e).rules =
        preRules ++ [(pValSt .leaf (.var 0) (.var 1),
          pRunSt (initPat2 c (bNum e) (.var 0)) (.var 0) (.var 1) (.var 1))] ++ sufRules := by
      simp [restartSystem, preRules, sufRules, List.append_assoc]
    unfold inputEntries
    rw [hrules]
    simp [restartSystem, preEntries, sufEntries, midEntry, valDoneBody, List.zipIdx_append, List.zipIdx_cons]
  -- Split `midEntry t` around `(ofTree t).toks` (preceded by `.lpar` and followed by `.comma`).
  let pToks : List Tok :=
    [.lpar] ++ (ofPat (pValSt .leaf (.var 0) (.var 1))).toks ++ [.rpar, .eq] ++
    [.lower nP, .lpar] ++ (ofPat pTagRun).toks ++ [.comma, .lower nP, .lpar] ++
    [.lower nP, .lpar] ++ (ofPat pt0).toks ++ [.comma, .lower nP, .lpar] ++
    (ofTree (bCode c)).toks ++ [.comma, .lower nP, .lpar] ++ (ofPat pt0).toks ++
    [.comma, .lower nP, .lpar]
  let sToks : List Tok :=
    [.comma, .lower nP, .lpar, .upper (varName 0), .comma, .lower nL, .rpar,
     .rpar, .rpar, .rpar, .rpar,
     .comma, .lower nP, .lpar, .upper (varName 0), .comma,
     .lower nP, .lpar, .upper (varName 1), .comma, .upper (varName 1), .rpar,
     .rpar, .rpar, .rpar, .rpar, .dot]
  have hbody : ∀ t : BTree, bodyToks (valDoneBody t) ++ [.rpar, .dot] =
      .lower nStep :: (pToks ++ ((ofTree t).toks ++ sToks)) := fun t => by
    have hinit : (ofPat (initPat2 c t (.var 0))).toks =
        [.lower nP, .lpar] ++ (ofPat pt0).toks ++ [.comma, .lower nP, .lpar] ++
        (ofTree (bCode c)).toks ++ [.comma, .lower nP, .lpar] ++ (ofPat pt0).toks ++
        [.comma, .lower nP, .lpar] ++ (ofTree t).toks ++
        [.comma, .lower nP, .lpar, .upper (varName 0), .comma, .lower nL, .rpar,
         .rpar, .rpar, .rpar, .rpar] := by
      simp [initPat2, ofPat, ofTree, tP, tL, Tm.toks, argToks, moreToks, List.append_assoc]
    have hrun : (ofPat (pRunSt (initPat2 c t (.var 0)) (.var 0) (.var 1) (.var 1))).toks =
        [.lower nP, .lpar] ++ (ofPat pTagRun).toks ++ [.comma, .lower nP, .lpar] ++
        (ofPat (initPat2 c t (.var 0))).toks ++
        [.comma, .lower nP, .lpar, .upper (varName 0), .comma,
         .lower nP, .lpar, .upper (varName 1), .comma, .upper (varName 1), .rpar,
         .rpar, .rpar, .rpar] := by
      simp [pRunSt, ofPat, tP, Tm.toks, argToks, moreToks, List.append_assoc]
    have hstep : (tStep (ofPat (pValSt .leaf (.var 0) (.var 1)))).toks =
        .lower nStep :: .lpar :: ((ofPat (pValSt .leaf (.var 0) (.var 1))).toks ++ [.rpar]) := by
      simp [Tm.toks, argToks, moreToks]
    simp only [bodyToks, disjToks, Literal.toks, valDoneBody, hstep, hrun, hinit,
      pToks, sToks, List.append_assoc, List.cons_append, List.nil_append]
  have hlay_ofTree : ∀ (t : BTree) (prev : Tok) (rest : List Tok) (last : List Char),
      (∀ s, glue prev (.lower s) = []) →
      (∀ r, rest.head? = some r → glue (.lower nL) r = [] ∧ glue .rpar r = []) →
      layout (fillers prev ((ofTree t).toks ++ rest)) last =
        printTreeText t ++ layout (fillers .rpar rest) last := by
    intro t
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
  have hlay_app : ∀ (ps qs : List (List Char × Tok)) (last : List Char),
      layout (ps ++ qs) last = layout ps [] ++ layout qs last := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons p ps ih =>
      intro qs last; rcases p with ⟨f, tk⟩; simp [layout, ih, List.append_assoc]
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
  have hpne : pToks ≠ [] := by simp [pToks]
  have hplast : pToks.getLast hpne = .lpar := by simp [pToks]
  let rPre : List Char :=
    layout (([], .lpar) :: ([], .lower ('m' :: Nat.toDigits 10 preRules.length)) :: ([], .comma) ::
      ([], .lower Role.axiom_.name) :: ([], .comma) :: ([' '], .lower nStep) :: fillers (.lower nStep) pToks) []
  let rSuf : List Char := layout (fillers .rpar sToks) []
  have hmidLayout : ∀ t : BTree, layout (midEntry t).pieces [] = rPre ++ printTreeText t ++ rSuf := fun t => by
    unfold midEntry Entry.pieces
    rw [hbody t]
    change layout (([], .lpar) :: ([], .lower ('m' :: Nat.toDigits 10 preRules.length)) :: ([], .comma) ::
      ([], .lower Role.axiom_.name) :: ([], .comma) :: ([' '], .lower nStep) ::
      fillers (.lower nStep) (pToks ++ ((ofTree t).toks ++ sToks))) [] = _
    rw [hfill_app (.lower nStep) pToks _ hpne, hplast]
    have hcons6 : ∀ (a1 a2 a3 a4 a5 a6 : List Char × Tok) (xs ys : List (List Char × Tok)),
        layout (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: (xs ++ ys)) [] =
          layout (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: xs) [] ++ layout ys [] := fun a1 a2 a3 a4 a5 a6 xs ys =>
      hlay_app ([a1, a2, a3, a4, a5, a6] ++ xs) ys []
    rw [hcons6, hlay_ofTree t .lpar sToks [] (fun _ => rfl) (fun r hr => by cases hr; exact ⟨rfl, rfl⟩)]
    exact (List.append_assoc _ _ _).symm
  have hpre_ne : preEntries ≠ [] := by simp [preEntries]
  -- Reuse the exact layout decomposition directly.
  let fullPre : List ℕ :=
    (layout (piecesFrom [] preEntries) [] ++ ['\n'] ++ Tok.text (.lower cnfName) ++ rPre).map Char.toNat
  let fullSuf : List ℕ :=
    (rSuf ++ layout (piecesFrom ['\n'] sufEntries) ['\n']).map Char.toNat
  refine ⟨fullPre, fullSuf, fun e => ?_⟩
  unfold printRestartCodes
  rw [hmid_eq e]
  have hne_mid : preEntries ++ [midEntry (bNum e)] ≠ [] := by simp [hpre_ne]
  have hne_full : (preEntries ++ [midEntry (bNum e)] ++ sufEntries).isEmpty = false := by
    simp [preEntries]
  unfold print
  rw [hne_full]
  have hpf_app : ∀ (f : List Char) {A : List Entry} (_ : A ≠ []) (B : List Entry),
      piecesFrom f (A ++ B) = piecesFrom f A ++ piecesFrom ['\n'] B := by
    intro f A hA B
    induction A generalizing f with
    | nil => exact absurd rfl hA
    | cons a as ih =>
      cases as with
      | nil => simp [piecesFrom]
      | cons a' as' =>
        change (f, .lower cnfName) :: (a.pieces ++ piecesFrom ['\n'] ((a' :: as') ++ B)) =
          (f, .lower cnfName) :: ((a.pieces ++ piecesFrom ['\n'] (a' :: as')) ++ piecesFrom ['\n'] B)
        rw [ih ['\n'] (by simp), List.append_assoc]
  change (layout (piecesFrom [] (preEntries ++ [midEntry (bNum e)] ++ sufEntries)) ['\n']).map Char.toNat =
    fullPre ++ printTreeCodes (bNum e) ++ fullSuf
  rw [hpf_app [] hne_mid sufEntries, hpf_app [] hpre_ne [midEntry (bNum e)],
    hlay_app, hlay_app]
  have hpiece : layout (piecesFrom ['\n'] [midEntry (bNum e)]) [] =
      ['\n'] ++ Tok.text (.lower cnfName) ++ (rPre ++ printTreeText (bNum e) ++ rSuf) := by
    simp only [piecesFrom, List.append_nil, layout, hmidLayout (bNum e), List.append_assoc]
  rw [hpiece]
  simp only [fullPre, fullSuf, printTreeCodes, List.map_append, List.append_assoc]

theorem primrec_printRestartCodes (c : Code) (d : Bool) : Primrec (printRestartCodes c d) := by
  obtain ⟨fullPre, fullSuf, hsplit⟩ := printRestartCodes_split c d
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const fullPre) (primrec_printTreeCodes.comp primrec_bNum))
    (Primrec.const fullSuf)).of_eq fun e => (hsplit e).symm

theorem printTreeCodes_bNum_length : ∀ e : ℕ, (printTreeCodes (bNum e)).length = 5 * e + 1
  | 0 => rfl
  | e + 1 => by
      simp only [bNum, printTreeCodes, printTreeText, List.map_append, List.length_append] at *
      have ih := printTreeCodes_bNum_length e
      simp only [printTreeCodes] at ih
      simp [ih]; omega

theorem printRestartCodes_injective (c : Code) (d : Bool) :
    Function.Injective (printRestartCodes c d) := by
  obtain ⟨fullPre, fullSuf, hsplit⟩ := printRestartCodes_split c d
  intro e₁ e₂ h
  rw [hsplit e₁, hsplit e₂] at h
  have hlen := congrArg List.length h
  simp only [List.length_append, printTreeCodes_bNum_length] at hlen
  omega

/-- **Decidably checkable finite-TPTP template domain**: `txt : List ℕ` is the exact printed
character-code text of `inputEntries (restartSystem c e) ⟨d, true, true⟩` for some `e : ℕ`. -/
def IsRestartTemplate (c : Code) (d : Bool) (txt : List ℕ) : Prop :=
  ∃ e : ℕ, printRestartCodes c d e = txt

/-- Membership in `IsRestartTemplate c d` is **primitive recursive** (no semantic promise oracle). -/
theorem primrecPred_isRestartTemplate (c : Code) (d : Bool) :
    PrimrecPred (IsRestartTemplate c d) := by
  obtain ⟨fullPre, fullSuf, hsplit⟩ := printRestartCodes_split c d
  have hdec : Primrec fun txt : List ℕ =>
      (List.range (txt.length + 1)).any fun e => decide (printRestartCodes c d e = txt) := by
    have htest : Primrec₂ fun (txt : List ℕ) (e : ℕ) => decide (printRestartCodes c d e = txt) :=
      (Primrec.eq.comp ((primrec_printRestartCodes c d).comp Primrec.snd) Primrec.fst).decide.to₂
    refine (Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
      (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (htest.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun txt => ?_
    have hfold : ∀ (l : List ℕ) (init : Bool),
        l.foldl (fun acc e => acc || decide (printRestartCodes c d e = txt)) init =
          (init || l.any fun e => decide (printRestartCodes c d e = txt)) := by
      intro l; induction l with
      | nil => intro init; simp
      | cons hd tl ih => intro init; simp [ih, Bool.or_assoc]
    simpa using hfold (List.range (txt.length + 1)) false
  refine (Primrec.eq.comp hdec (Primrec.const true)).of_eq fun txt => ?_
  simp only [IsRestartTemplate, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨e, _, he⟩; exact ⟨e, he⟩
  · rintro ⟨e, rfl⟩
    refine ⟨e, ?_, rfl⟩
    rw [hsplit e]
    simp only [List.length_append, printTreeCodes_bNum_length]
    omega

/-- Primitive-recursive decoder from `txt` to the unique parameter `e` when `IsRestartTemplate c d txt`. -/
def decodeRestartParam (c : Code) (d : Bool) (txt : List ℕ) : Option ℕ :=
  (List.range (txt.length + 1)).find? fun e => decide (printRestartCodes c d e = txt)

theorem decodeRestartParam_print (c : Code) (d : Bool) (e : ℕ) :
    decodeRestartParam c d (printRestartCodes c d e) = some e := by
  obtain ⟨fullPre, fullSuf, hsplit⟩ := printRestartCodes_split c d
  unfold decodeRestartParam
  cases hf : (List.range ((printRestartCodes c d e).length + 1)).find?
      (fun e' => decide (printRestartCodes c d e' = printRestartCodes c d e)) with
  | none =>
    have hmem : e ∈ List.range ((printRestartCodes c d e).length + 1) := by
      rw [List.mem_range, hsplit e]
      simp only [List.length_append, printTreeCodes_bNum_length]; omega
    have hnone := List.find?_eq_none.mp hf e hmem
    simp at hnone
  | some e' =>
    have hsat := List.find?_some hf
    simp only [decide_eq_true_eq] at hsat
    exact congrArg some (printRestartCodes_injective c d hsat)

theorem decodeRestartParam_eq_some_iff (c : Code) (d : Bool) (txt : List ℕ) (e : ℕ) :
    decodeRestartParam c d txt = some e ↔ printRestartCodes c d e = txt := by
  constructor
  · intro h
    have hsat := List.find?_some h
    simpa using hsat
  · rintro rfl
    exact decodeRestartParam_print c d e

/-! ## Universal `Σ⁰₃` predicate and completeness theorems -/

/-- For every `Σ⁰₃` predicate `Q : ℕ → Prop`, there exists a fixed `Turing.ToPartrec.Code` `cQ`
such that `Q e ↔ Separable (restartSystem cQ e)` for every `e : ℕ`. -/
theorem exists_restart_reduction {Q : ℕ → Prop} (hQ : Sigma3Pred Q) :
    ∃ cQ : Code, ∀ e : ℕ, Q e ↔ Separable (restartSystem cQ e) := by
  obtain ⟨R, hR, hQiff⟩ := hQ
  have hpart : Partrec fun p : ℕ => diagF R p := partrec_diagF R hR
  have hbin : Partrec₂ fun (e x : ℕ) => diagF R (Nat.pair e x) :=
    hpart.comp (Primrec₂.natPair.to_comp)
  obtain ⟨cQ, hcQ⟩ := Code.exists_code (Nat.Partrec'.part_iff₂.mpr hbin)
  refine ⟨cQ, fun e => ?_⟩
  rw [hQiff e, sigma3_iff_separableNat_diagF R hR e, restartSystem_separable_iff]
  have heq : (fun x => diagF R (Nat.pair e x)) =
      (fun x => (cQ.eval [e, x]).bind fun l => match l with | [v] => Part.some v | _ => Part.none) := by
    funext x
    have hc : cQ.eval [e, x] = Part.map (fun n => [n]) (diagF R (Nat.pair e x)) := hcQ ⟨[e, x], rfl⟩
    rw [hc]
    ext v
    simp only [Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · intro hv
      exact ⟨[v], ⟨v, hv, rfl⟩, Part.mem_some v⟩
    · rintro ⟨l, ⟨w, hw, rfl⟩, hvw⟩
      have : v = w := Part.mem_some_iff.mp hvw
      rwa [this]
  rw [heq]
  exact Iff.rfl

/-- **Exact `Σ⁰₃`-completeness on coded clocked systems**:
The predicate `Separable : System → Prop` (which coincides identically with existence of a
`ComputableModel` for the ground-saturated finite Horn theory of `S` whenever `S.check M = true`)
is **`Σ⁰₃`-complete**:
1. Uniform `Σ⁰₃` upper bound across all coded `System`s (`separable_is_sigma3`), and
2. `Σ⁰₃`-hardness landing **wholly inside** the promised ground-saturated, satisfiable family
   `restartSystem c e` (23 rules, 34/33 input clauses, 43/42 final clauses, variables `< 11`,
   one closed parameter site). -/
theorem sigma3_complete_systems :
    Sigma3Complete (fun S : System => Separable S) ∧
    (∀ (Q : ℕ → Prop), Sigma3Pred Q →
      ∃ cQ : Code, ∀ d : Bool,
        (Primrec fun e : ℕ => restartSystem cQ e) ∧
        (∀ e : ℕ,
          let S := restartSystem cQ e
          let P := inputEntries S ⟨d, true, true⟩
          let F := finalBodies S d
          (∀ M : Interp, M.satisfies P ↔ ∀ C ∈ F, valid M C) ∧
          SelSaturated (effectiveSel S) (groundSet F) ∧
          (0 : Clause T) ∉ groundSet F ∧
          (∃ M : Interp, M.satisfies P) ∧
          (Q e ↔ ∃ (I : Structure) (_ : Primcodable I.D),
            (ofClocked I).satisfies P ∧ ComputableModel I))) := by
  have hprim_sys : ∀ c : Code, Primrec fun e : ℕ => restartSystem c e := fun c => by
    have hinit : Primrec fun e : ℕ => initPat2 c (bNum e) (.var 0) := by
      have hpOfTree : Primrec BPat.ofTree := by
        let step : List BPat → BPat := fun L =>
          Nat.casesOn L.length .leaf fun n => .pair (L.getD n.unpair.1 .leaf) (L.getD n.unpair.2 .leaf)
        have hstep : Primrec step := by
          refine Primrec.nat_casesOn Primrec.list_length (Primrec.const BPat.leaf) ?_
          have hpairPat : Primrec₂ BPat.pair :=
            (primrec_codePat.comp (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.succ.comp (Primrec₂.natPair.comp (primrec_patCode.comp Primrec.fst)
                (primrec_patCode.comp Primrec.snd))))).of_eq (fun p => by
                  show codePat (patCode (.pair p.1 p.2)) = .pair p.1 p.2
                  exact codePat_patCode (.pair p.1 p.2)) |>.to₂
          exact (hpairPat.comp
            ((Primrec.list_getD BPat.leaf).comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
            ((Primrec.list_getD BPat.leaf).comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂
        have hF : Primrec₂ fun (_ : Unit) (n : ℕ) => BPat.ofTree (codeTree n) := by
          refine Primrec.nat_strong_rec (fun _ n => BPat.ofTree (codeTree n))
            (g := fun _ L => some (step L))
            (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ ?_
          intro _ n
          congr 1
          cases n with
          | zero => simp [step, codeTree, BPat.ofTree]
          | succ n =>
            have hl := Nat.lt_succ_of_le (Nat.unpair_left_le n)
            have hr := Nat.lt_succ_of_le (Nat.unpair_right_le n)
            simp only [step, List.length_map, List.length_range, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
              Option.map_some, Option.getD_some]
            rw [codeTree]; rfl
        exact (hF.comp (Primrec.const ()) primrec_treeCode).of_eq fun t => by
          show BPat.ofTree (codeTree (treeCode t)) = BPat.ofTree t
          rw [codeTree_treeCode]
      have hpairPat : Primrec₂ BPat.pair :=
        (primrec_codePat.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.succ.comp (Primrec₂.natPair.comp (primrec_patCode.comp Primrec.fst)
            (primrec_patCode.comp Primrec.snd))))).of_eq (fun p => by
              show codePat (patCode (.pair p.1 p.2)) = .pair p.1 p.2
              exact codePat_patCode (.pair p.1 p.2)) |>.to₂
      have h1 : Primrec fun e : ℕ => BPat.pair (BPat.ofTree (bNum e)) (BPat.pair (.var 0) .leaf) :=
        hpairPat.comp (hpOfTree.comp primrec_bNum) (Primrec.const _)
      have h2 := hpairPat.comp (Primrec.const pt0) h1
      have h3 := hpairPat.comp (Primrec.const (BPat.ofTree (bCode c))) h2
      exact hpairPat.comp (Primrec.const pt0) h3
    obtain ⟨pre, suf, hsplit⟩ := restartSystem_single_site c
    have hpairPat : Primrec₂ BPat.pair :=
      (primrec_codePat.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec₂.natPair.comp (primrec_patCode.comp Primrec.fst)
          (primrec_patCode.comp Primrec.snd))))).of_eq (fun p => by
            show codePat (patCode (.pair p.1 p.2)) = .pair p.1 p.2
            exact codePat_patCode (.pair p.1 p.2)) |>.to₂
    have hrhs : Primrec fun e : ℕ => pRunSt (initPat2 c (bNum e) (.var 0)) (.var 0) (.var 1) (.var 1) :=
      hpairPat.comp (Primrec.const pTagRun) (hpairPat.comp hinit (Primrec.const _))
    have hrules : Primrec fun e : ℕ => (restartSystem c e).rules :=
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const pre)
          (Primrec.list_cons.comp ((Primrec.const (pValSt .leaf (.var 0) (.var 1))).pair hrhs)
            (Primrec.const [])))
        (Primrec.const suf)).of_eq fun e => (hsplit e).1.symm
    exact (Primrec.of_equiv_symm (e := sysEquiv)).comp
      (hrules.pair (Primrec.const (fOut0, fOut1)))
  constructor
  · refine ⟨separable_is_sigma3, fun Q hQ => ?_⟩
    obtain ⟨cQ, hcQ⟩ := exists_restart_reduction hQ
    exact ⟨fun e => restartSystem cQ e, (hprim_sys cQ).to_comp, hcQ⟩
  · intro Q hQ
    obtain ⟨cQ, hcQ⟩ := exists_restart_reduction hQ
    refine ⟨cQ, fun d => ⟨hprim_sys cQ, fun e => ?_⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := restartSystem_promise cQ e d
    exact ⟨h1, h2, h3, h4, (hcQ e).trans h5.symm⟩

/-- **Universal `Σ⁰₃` predicate on `ℕ`**: `U3 e` holds iff the program coded by `e.unpair.1`
satisfies `∃ a, ∀ b, (eval (ofNat Code e.unpair.1) (Nat.pair e.unpair.2 (Nat.pair a b))).Dom`. -/
def U3 (e : ℕ) : Prop :=
  ∃ a, ∀ b, ∃ c,
    (Nat.Partrec.Code.evaln c (Denumerable.ofNat Nat.Partrec.Code e.unpair.1)
      (Nat.pair e.unpair.2 (Nat.pair a b))).isSome = true

theorem U3_sigma3 : Sigma3Pred U3 := by
  let R : ℕ → ℕ → ℕ → ℕ → Bool := fun e a b c =>
    (Nat.Partrec.Code.evaln c (Denumerable.ofNat Nat.Partrec.Code e.unpair.1)
      (Nat.pair e.unpair.2 (Nat.pair a b))).isSome
  have hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2 :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))).pair
        (Primrec₂.natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))))
  exact ⟨R, hR, fun _ => Iff.rfl⟩

/-- Every `Σ⁰₃` predicate `Q : ℕ → Prop` reduces primitive-recursively to `U3`. -/
theorem U3_sigma3Hard : Sigma3Hard U3 := by
  intro Q hQ
  obtain ⟨R, hR, hQiff⟩ := hQ
  let g : ℕ → Part ℕ := fun p =>
    Nat.rfind fun c => Part.some (R p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 c)
  have hg : Partrec g :=
    Partrec.rfind (hR.comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).pair
        ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))).pair
          Primrec.snd))).to_comp.partrec
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  let red : ℕ → ℕ := fun x => Nat.pair (Encodable.encode code) x
  have hred : Computable red :=
    (Primrec₂.natPair.comp (Primrec.const (Encodable.encode code)) Primrec.id).to_comp
  refine ⟨red, hred, fun x => (hQiff x).trans ?_⟩
  unfold U3 red
  simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
  refine exists_congr fun a => forall_congr' fun b => ?_
  have hg_dom : (g (Nat.pair x (Nat.pair a b))).Dom ↔ ∃ c, R x a b c = true := by
    have h := @Nat.rfind_dom (fun c => Part.some (R x a b c))
    simpa [g, Nat.unpair_pair] using h
  rw [← hg_dom, ← hcode]
  constructor
  · intro hdom
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem hdom)
    rw [Option.mem_def] at hc
    exact ⟨c, by simp [hc]⟩
  · rintro ⟨c, hc⟩
    cases he : Nat.Partrec.Code.evaln c code (Nat.pair x (Nat.pair a b)) with
    | none => simp [he] at hc
    | some v => exact (Nat.Partrec.Code.evaln_sound he).1

/-- A single fixed `Turing.ToPartrec.Code` whose restart family recognizes `U3`. -/
theorem exists_cU3 :
    ∃ cU3 : Code, ∀ e : ℕ, U3 e ↔ Separable (restartSystem cU3 e) :=
  exists_restart_reduction U3_sigma3

/-- **Exact `Σ⁰₃`-completeness on a decidably checkable printed finite TPTP
CNF template domain**:
There exists one fixed `cU3 : Code` such that for each `d : Bool`:
1. The printed template domain `IsRestartTemplate cU3 d : List ℕ → Prop` is **primitive recursive**
   (membership is decidable purely syntactically from the finite TPTP text, with no semantic oracle).
2. **Every** text `txt` in `IsRestartTemplate cU3 d` is the exact printed finite Horn equality
   presentation (34/33 clauses, 23 rules, vars `< 11`, one closed numeral site) of a satisfiable
   theory whose 43/42 final clauses have a ground-saturated ground instance set under the fixed
   LPO order and explicit computable selection `effectiveSel`.
3. Defining `HasComputableModelInTemplate cU3 d txt` as:
   `IsRestartTemplate cU3 d txt ∧ ∃ P, parse (txt.map Char.ofNat) = some P ∧ ∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies P ∧ ComputableModel I`
   (or equivalently on the template parameter), this recognition predicate on finite printed TPTP
   texts is **`Σ⁰₃`-complete** — hence neither computable, nor r.e., nor co-r.e., nor `Σ⁰₂`,
   nor `Π⁰₂`. -/
def HasComputableModelOnRestartTemplate (c : Code) (d : Bool) (txt : List ℕ) : Prop :=
  ∃ e : ℕ, printRestartCodes c d e = txt ∧
    ∃ (I : Structure) (_ : Primcodable I.D),
      (ofClocked I).satisfies (inputEntries (restartSystem c e) ⟨d, true, true⟩) ∧
        ComputableModel I

theorem sigma3_complete_printed_template :
    ∃ cU3 : Code, ∀ d : Bool,
      PrimrecPred (IsRestartTemplate cU3 d) ∧
      (∀ e : ℕ,
        let S := restartSystem cU3 e
        let P := inputEntries S ⟨d, true, true⟩
        let F := finalBodies S d
        (∀ M : Interp, M.satisfies P ↔ ∀ C ∈ F, valid M C) ∧
        SelSaturated (effectiveSel S) (groundSet F) ∧
        (0 : Clause T) ∉ groundSet F ∧
        (∃ M : Interp, M.satisfies P) ∧
        (HasComputableModelOnRestartTemplate cU3 d (printRestartCodes cU3 d e) ↔
          ∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies P ∧ ComputableModel I)) ∧
      Sigma3Complete (HasComputableModelOnRestartTemplate cU3 d) ∧
      ¬ REPred (HasComputableModelOnRestartTemplate cU3 d) ∧
      ¬ REPred (fun txt => ¬ HasComputableModelOnRestartTemplate cU3 d txt) ∧
      ¬ Sigma2Pred (HasComputableModelOnRestartTemplate cU3 d) ∧
      ¬ Pi2Pred (HasComputableModelOnRestartTemplate cU3 d) := by
  obtain ⟨cU3, hcU3⟩ := exists_cU3
  refine ⟨cU3, fun d => ?_⟩
  have hprim_dec : Primrec (decodeRestartParam cU3 d) := by
    have htest : Primrec₂ fun (txt : List ℕ) (e : ℕ) => decide (printRestartCodes cU3 d e = txt) :=
      (Primrec.eq.comp ((primrec_printRestartCodes cU3 d).comp Primrec.snd) Primrec.fst).decide.to₂
    have hopt_step : Primrec₂ fun (txt : List ℕ) (p : Option ℕ × ℕ) =>
        Option.casesOn (motive := fun _ => Option ℕ) p.1
          (if decide (printRestartCodes cU3 d p.2 = txt) = true then some p.2 else none) some :=
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
        (Primrec.ite (Primrec.eq.comp (htest.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
          (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const (none : Option ℕ)))
        (Primrec.option_some.comp Primrec.snd).to₂).to₂
    refine (Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
      (Primrec.const (none : Option ℕ)) hopt_step).of_eq fun txt => ?_
    have hfold : ∀ (xs : List ℕ) (init : Option ℕ),
        xs.foldl (fun acc e => Option.casesOn acc
          (if decide (printRestartCodes cU3 d e = txt) = true then some e else none) some) init =
          match init with
          | some v => some v
          | none => xs.find? fun e => decide (printRestartCodes cU3 d e = txt) := by
      intro xs
      induction xs with
      | nil => intro init; cases init <;> rfl
      | cons hd tl ih =>
        intro init
        cases init with
        | some v => exact ih (some v)
        | none =>
          simp only [List.foldl_cons, List.find?]
          cases h : decide (printRestartCodes cU3 d hd = txt) with
          | false => simpa [h] using ih none
          | true => simpa [h] using ih (some hd)
    simpa [decodeRestartParam] using hfold (List.range (txt.length + 1)) none
  -- Upper bound: reduce `HasComputableModelOnRestartTemplate cU3 d` to `Option System` / `Separable` via `decodeRestartParam`.
  have hiff_U3 : ∀ txt : List ℕ,
      HasComputableModelOnRestartTemplate cU3 d txt ↔
        match decodeRestartParam cU3 d txt with
        | some e => U3 e
        | none => False := fun txt => by
    cases hd : decodeRestartParam cU3 d txt with
    | none =>
      simp only [HasComputableModelOnRestartTemplate, iff_false, not_exists, not_and]
      intro e he
      rw [(decodeRestartParam_eq_some_iff cU3 d txt e).mpr he] at hd
      cases hd
    | some e =>
      have heq : printRestartCodes cU3 d e = txt := (decodeRestartParam_eq_some_iff cU3 d txt e).mp hd
      simp only [HasComputableModelOnRestartTemplate]
      constructor
      · rintro ⟨e', he', hmod⟩
        have hee : e' = e := printRestartCodes_injective cU3 d (he'.trans heq.symm)
        subst hee
        exact (hcU3 e').mpr ((restartSystem_promise cU3 e' d).2.2.2.2.mp hmod)
      · intro hu3
        exact ⟨e, heq, (restartSystem_promise cU3 e d).2.2.2.2.mpr ((hcU3 e).mp hu3)⟩
  have hsig3 : Sigma3Pred (HasComputableModelOnRestartTemplate cU3 d) := by
    obtain ⟨RU3, hRU3, hRU3iff⟩ := U3_sigma3
    let RT : List ℕ → ℕ → ℕ → ℕ → Bool := fun txt a b c =>
      match decodeRestartParam cU3 d txt with
      | some e => RU3 e a b c
      | none => false
    have hRT : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ) => RT p.1.1 p.1.2 p.2.1 p.2.2 := by
      have hsome : Primrec₂ fun (p : (List ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ) => RU3 e p.1.2 p.2.1 p.2.2 :=
        (hRU3.comp ((Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst))).to₂
      refine (Primrec.option_casesOn (hprim_dec.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const false) hsome).of_eq fun p => ?_
      simp only [RT]
      cases decodeRestartParam cU3 d p.1.1 <;> rfl
    refine ⟨RT, hRT, fun txt => (hiff_U3 txt).trans ?_⟩
    cases hd : decodeRestartParam cU3 d txt with
    | none => simp [RT, hd]
    | some e => simp [RT, hd, hRU3iff e]
  -- Lower bound: every `Σ⁰₃` predicate `Q` reduces to `U3`, hence via `printRestartCodes cU3 d` to `HasComputableModelOnRestartTemplate cU3 d`.
  have hhard : Sigma3Hard (HasComputableModelOnRestartTemplate cU3 d) := by
    intro Q hQ
    obtain ⟨f, hf, hiff⟩ := U3_sigma3Hard Q hQ
    refine ⟨fun x => printRestartCodes cU3 d (f x),
      (primrec_printRestartCodes cU3 d).to_comp.comp hf, fun x => (hiff x).trans ?_⟩
    rw [hiff_U3 (printRestartCodes cU3 d (f x)), decodeRestartParam_print]
  have hcomp : Sigma3Complete (HasComputableModelOnRestartTemplate cU3 d) := ⟨hsig3, hhard⟩
  refine ⟨primrecPred_isRestartTemplate cU3 d, fun e => ?_, hcomp,
    hhard.not_rePred, hhard.not_coREPred, hhard.not_sigma2, hhard.not_pi2⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := restartSystem_promise cU3 e d
  refine ⟨h1, h2, h3, h4, ?_⟩
  constructor
  · rintro ⟨e', he', hmod⟩
    have hee : e' = e := printRestartCodes_injective cU3 d he'
    subst hee; exact hmod
  · intro hmod
    exact ⟨e, rfl, hmod⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.restartSystem_check
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.restartSystem_separable_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.sigma3_complete_systems
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.sigma3_complete_printed_template
