module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedControls
public import Mathlib.Algebra.Ring.Hom.Defs
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Mathlib.Data.Multiset.Defs

/-! # Incremental guard repair, monotone tell pruning, and semiring-weighted addressed choices
Extends `GuardedAddressedEdits` with incremental and weighted clients:
1. Exact per-root exposed-part delta law (`exposedCount_set_eq`, `deltaCount_exact`)
   avoiding full-store scans after a single-root addressed edit;
2. Exact incremental guard-eligibility mask repair (`patchGuardMask_exact`), preserving
   rule order and catching absent-key births (`guardAffected`);
3. Monotone tell unsolvability (`unsolvable_monotone`): once `k ++ r.tell` is unsolvable,
   no subsequent tell extension can re-enable `r`;
4. Semiring-weighted addressed choice totals over any `[CommSemiring K]` (`totalWeight`,
   `map_totalWeight`, `totalWeight_one`, `totalWeight_root_delta`). -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedRepair
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Logic.LP
open RulePositions Publication AddressedCriticalPairs StableCountGuards GuardedAddressedEdits
open FiniteOpeningObservation (FO)
open OneFrame (frames)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

/-! ## Per-root exposed-part decomposition and exact delta count law -/

def rootExposed (mu : Map) (t : Tree) : List Tree :=
  (addresses (replacementMap mu) t).sort.filterMap fun p =>
    probe (replacementMap mu) t p

private theorem exposedParts_eq_flatMap (mu : Map) (xs : List Tree) :
    exposedParts mu xs = xs.flatMap (rootExposed mu) := by
  unfold exposedParts rootExposed
  have hAux : ∀ (n : Nat) (l : List Tree), l.length = n →
      (List.range n).flatMap (fun o =>
        match l[o]? with
        | none => []
        | some t => (addresses (replacementMap mu) t).sort.filterMap fun p => probe (replacementMap mu) t p) =
      l.flatMap (fun t => (addresses (replacementMap mu) t).sort.filterMap fun p => probe (replacementMap mu) t p) := by
    intro n
    induction n with
    | zero =>
      intro l hl; cases l with
      | nil => rfl
      | cons _ _ => cases hl
    | succ n ih =>
      intro l hl
      cases l with
      | nil => cases hl
      | cons x xs =>
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact congrArg (_ ++ ·) (ih xs (Nat.succ.inj hl))
  exact hAux xs.length xs rfl

private theorem count_flatMap {α β : Type} [DecidableEq β] (f : α → List β) (xs : List α) (b : β) :
    (xs.flatMap f).count b = (xs.map fun x => (f x).count b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem sum_set_add {α : Type} (f : α → Nat) (xs : List α) (o : Nat) (old new_ : α)
    (hget : xs[o]? = some old) :
    ((xs.set o new_).map f).sum + f old = (xs.map f).sum + f new_ := by
  induction xs generalizing o with
  | nil => simp at hget
  | cons x xs ih =>
    cases o with
    | zero =>
      cases hget
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ o =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have h := ih o hget
      omega

/-- Exact incremental exposed-part count identity for editing root `o`
from `oldTree` to `newTree`. -/
theorem exposedCount_set_eq (mu : Map) (xs : List Tree) (o : Nat) (oldTree newTree t : Tree)
    (hget : xs[o]? = some oldTree) :
    exposedCount mu (xs.set o newTree) t + (rootExposed mu oldTree).count t =
      exposedCount mu xs t + (rootExposed mu newTree).count t := by
  simp only [exposedCount, exposedParts_eq_flatMap, count_flatMap]
  exact sum_set_add (fun r => (rootExposed mu r).count t) xs o oldTree newTree hget

/-- Compute the updated exposed count at `t` from `oldCount` using only the
edited root's before/after subtrees. -/
def deltaCount (mu : Map) (oldCount : Tree → Nat) (oldTree newTree t : Tree) : Nat :=
  oldCount t + (rootExposed mu newTree).count t - (rootExposed mu oldTree).count t

theorem deltaCount_exact (mu : Map) (xs : List Tree) (o : Nat) (oldTree newTree t : Tree)
    (hget : xs[o]? = some oldTree) :
    deltaCount mu (exposedCount mu xs) oldTree newTree t = exposedCount mu (xs.set o newTree) t := by
  have h := exposedCount_set_eq mu xs o oldTree newTree t hget
  unfold deltaCount
  omega

/-! ## Incremental guard-eligibility mask repair -/

section GuardRepair
variable {σ : LPSignature}

def guardMask (mu : Map) (xs : List Tree) (rs : List (TellRule σ)) : List Bool :=
  rs.map fun r => r.guard.eval (exposedCount mu xs)

/-- A rule's guard is affected by editing `oldTree ↦ newTree` only when some key
named by the guard changes exposed multiplicity (including absent keys becoming
present or present keys disappearing). -/
def guardAffected (mu : Map) (oldTree newTree : Tree) (r : TellRule σ) : Bool :=
  r.guard.keys.any fun k => decide ((rootExposed mu oldTree).count k ≠ (rootExposed mu newTree).count k)

theorem guardAffected_iff (mu : Map) (oldTree newTree : Tree) (r : TellRule σ) :
    guardAffected mu oldTree newTree r = true ↔
      ∃ k ∈ r.guard.keys, (rootExposed mu oldTree).count k ≠ (rootExposed mu newTree).count k := by
  simp [guardAffected]

theorem guard_untouched (mu : Map) (xs : List Tree) (o : Nat) (oldTree newTree : Tree)
    (hget : xs[o]? = some oldTree) (r : TellRule σ)
    (hno : guardAffected mu oldTree newTree r = false) :
    r.guard.eval (exposedCount mu (xs.set o newTree)) = r.guard.eval (exposedCount mu xs) := by
  apply Guard.eval_congr
  intro k hk
  have hfalse := List.any_eq_false.mp hno k hk
  have hEq : (rootExposed mu oldTree).count k = (rootExposed mu newTree).count k := by
    by_contra hne
    have htrue : decide ((rootExposed mu oldTree).count k ≠ (rootExposed mu newTree).count k) = true :=
      decide_eq_true hne
    exact hfalse htrue
  have hDelta := exposedCount_set_eq mu xs o oldTree newTree k hget
  omega

/-- Repair a guard-eligibility mask in place after editing `oldTree ↦ newTree`,
re-evaluating only affected rules and declining length-mismatched masks. -/
def patchGuardMask (mu : Map) (newCount : Tree → Nat) (oldTree newTree : Tree) :
    List (TellRule σ) → List Bool → Option (List Bool)
  | [], [] => some []
  | r :: rs, b :: bs =>
    (patchGuardMask mu newCount oldTree newTree rs bs).map fun rest =>
      (if guardAffected mu oldTree newTree r then r.guard.eval newCount else b) :: rest
  | _, _ => none

/-- Exact count of rules whose guards must be re-evaluated after `oldTree ↦ newTree`. -/
def recheckedCount (mu : Map) (oldTree newTree : Tree) (rs : List (TellRule σ)) : Nat :=
  (rs.filter (guardAffected mu oldTree newTree)).length

theorem recheckedCount_le (mu : Map) (oldTree newTree : Tree) (rs : List (TellRule σ)) :
    recheckedCount mu oldTree newTree rs ≤ rs.length :=
  List.length_filter_le _ _

theorem recheckedCount_eq_zero_iff (mu : Map) (oldTree newTree : Tree) (rs : List (TellRule σ)) :
    recheckedCount mu oldTree newTree rs = 0 ↔ ∀ r ∈ rs, guardAffected mu oldTree newTree r = false := by
  unfold recheckedCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h r hr
    cases haff : guardAffected mu oldTree newTree r with
    | false => rfl
    | true => exact False.elim (h r hr haff)
  · intro h r hr htrue
    have hfalse := h r hr
    rw [hfalse] at htrue
    cases htrue

theorem patchGuardMask_exact (mu : Map) (xs : List Tree) (o : Nat) (oldTree newTree : Tree)
    (hget : xs[o]? = some oldTree) (rs : List (TellRule σ)) :
    patchGuardMask mu (deltaCount mu (exposedCount mu xs) oldTree newTree) oldTree newTree
        rs (guardMask mu xs rs) =
      some (guardMask mu (xs.set o newTree) rs) := by
  unfold guardMask
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, patchGuardMask, ih, Option.map_some, Option.some.injEq,
      List.cons.injEq, and_true]
    cases haff : guardAffected mu oldTree newTree r with
    | true =>
      simp only [ite_true]
      exact Guard.eval_congr _ fun k _ => deltaCount_exact mu xs o oldTree newTree k hget
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact (guard_untouched mu xs o oldTree newTree hget r haff).symm

theorem patchGuardMask_shape (mu : Map) (newCount : Tree → Nat) (oldTree newTree : Tree)
    (rs : List (TellRule σ)) (bs : List Bool) :
    (patchGuardMask mu newCount oldTree newTree rs bs).isSome = true ↔ rs.length = bs.length := by
  induction rs generalizing bs with
  | nil => cases bs <;> simp [patchGuardMask]
  | cons r rs ih => cases bs <;> simp [patchGuardMask, ih]

end GuardRepair

/-! ## Monotone tell unsolvability (permanent pruning under tell extensions) -/

section TellPruning
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Once `k ++ tell` has no solution, extending `k` with arbitrary additional
tells `extra` can never make `(k ++ extra) ++ tell` solvable. -/
theorem unsolvable_monotone (k extra tell : EquationStore (Term σ))
    (hNo : FreshExchangeAdmission.solves (k ++ tell) = false) :
    FreshExchangeAdmission.solves ((k ++ extra) ++ tell) = false := by
  apply Bool.eq_false_iff.mpr
  intro hYes
  obtain ⟨b, θ, hMod⟩ := (FreshExchangeAdmission.solves_exact _).mp hYes
  have h12 := (Interface.Frames.models_append (X := frames (FO σ)) θ (k ++ extra) tell).mp hMod
  have h1 := (Interface.Frames.models_append (X := frames (FO σ)) θ k extra).mp h12.1
  have hOrig : (frames (FO σ)).Solvable (a := PUnit.unit) (k ++ tell) :=
    ⟨b, θ, (Interface.Frames.models_append (X := frames (FO σ)) θ k tell).mpr ⟨h1.1, h12.2⟩⟩
  have hTrue := (FreshExchangeAdmission.solves_exact _).mpr hOrig
  rw [hNo] at hTrue; cases hTrue

end TellPruning

/-! ## Semiring-weighted addressed choice client and per-root incremental weight delta -/

section WeightedClient
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {K L : Type} [CommSemiring K] [CommSemiring L]

/-- Per-root enabled choice enumeration (one root `o` with payload `t`). -/
def rootChoices (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (c : Config σ) (o : Nat) (t : Tree) : List (Nat × Path × TellRule σ × Config σ) :=
  (addresses (replacementMap mu) t).sort.flatMap fun p =>
    rs.filterMap fun r =>
      if probe (replacementMap mu) t p = some r.lhs ∧
          perm c.roots (.put (o, p) r.rhs) = true ∧
          r.guard.eval (exposedCount mu c.roots) = true ∧
          FreshExchangeAdmission.solves (c.knowledge ++ r.tell) = true then
        (replace? t p r.rhs).map fun v =>
          (o, p, r, ⟨c.roots.set o v, c.knowledge ++ r.tell⟩)
      else none

def rootWeight (w : Nat → Path → TellRule σ → K) (mu : Map) (perm : LivePerm)
    (rs : List (TellRule σ)) (c : Config σ) (o : Nat) (t : Tree) : K :=
  ((rootChoices mu perm rs c o t).map fun x => w x.1 x.2.1 x.2.2.1).sum

def totalWeight (w : Nat → Path → TellRule σ → K) (mu : Map) (perm : LivePerm)
    (rs : List (TellRule σ)) (c : Config σ) : K :=
  ((choices mu perm rs c).map fun x => w x.1 x.2.1 x.2.2.1).sum

theorem map_totalWeight (φ : K →+* L) (w : Nat → Path → TellRule σ → K)
    (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    φ (totalWeight w mu perm rs c) =
      totalWeight (fun o p r => φ (w o p r)) mu perm rs c := by
  simp only [totalWeight, map_list_sum, List.map_map, Function.comp_def]

theorem totalWeight_one (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    totalWeight (fun _ _ _ => (1 : Nat)) mu perm rs c = (choices mu perm rs c).length := by
  simp [totalWeight]

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem totalWeight_decompose_roots (w : Nat → Path → TellRule σ → K)
    (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    totalWeight w mu perm rs c =
      ((List.range c.roots.length).map fun o =>
        match c.roots[o]? with
        | none => 0
        | some t => rootWeight w mu perm rs c o t).sum := by
  unfold totalWeight GuardedAddressedEdits.choices
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro o _
  cases h : c.roots[o]? with
  | none => simp
  | some t => rfl

private theorem rootWeight_congr (w : Nat → Path → TellRule σ → K)
    (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (c₁ c₂ : Config σ) (o : Nat) (t : Tree)
    (hPerm : ∀ (p : Path) (r : TellRule σ), perm c₁.roots (.put (o, p) r.rhs) = perm c₂.roots (.put (o, p) r.rhs))
    (hGuard : ∀ r ∈ rs, r.guard.eval (exposedCount mu c₁.roots) = r.guard.eval (exposedCount mu c₂.roots))
    (hKnow : c₁.knowledge = c₂.knowledge) :
    rootWeight w mu perm rs c₁ o t = rootWeight w mu perm rs c₂ o t := by
  unfold rootWeight rootChoices
  rw [List.map_flatMap, list_sum_flatMap, List.map_flatMap, list_sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  have hFlt : ∀ l : List (TellRule σ), (∀ r ∈ l, r ∈ rs) →
      (l.filterMap fun r =>
        if probe (replacementMap mu) t p = some r.lhs ∧
            perm c₁.roots (.put (o, p) r.rhs) = true ∧
            r.guard.eval (exposedCount mu c₁.roots) = true ∧
            FreshExchangeAdmission.solves (c₁.knowledge ++ r.tell) = true then
          (replace? t p r.rhs).map fun v => (o, p, r, Config.mk (c₁.roots.set o v) (c₁.knowledge ++ r.tell))
        else none).map (fun x => w x.1 x.2.1 x.2.2.1) =
      (l.filterMap fun r =>
        if probe (replacementMap mu) t p = some r.lhs ∧
            perm c₂.roots (.put (o, p) r.rhs) = true ∧
            r.guard.eval (exposedCount mu c₂.roots) = true ∧
            FreshExchangeAdmission.solves (c₂.knowledge ++ r.tell) = true then
          (replace? t p r.rhs).map fun v => (o, p, r, Config.mk (c₂.roots.set o v) (c₂.knowledge ++ r.tell))
        else none).map (fun x => w x.1 x.2.1 x.2.2.1) := by
    intro l hl
    rw [hKnow]
    induction l with
    | nil => rfl
    | cons r ls ih =>
      have hr := hl r List.mem_cons_self
      simp only [List.filterMap_cons, hPerm p r, hGuard r hr]
      split_ifs with hc
      · cases hrep : replace? t p r.rhs with
        | none => simpa [hrep] using ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        | some v =>
          simp only [Option.map_some, List.map_cons]
          exact congrArg (_ :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact hFlt rs fun _ h => h

private theorem list_sum_replace_index {n : Nat} (f g : Nat → K) (o : Nat) (ho : o < n)
    (hOther : ∀ i < n, i ≠ o → f i = g i) :
    ((List.range n).map g).sum + f o = ((List.range n).map f).sum + g o := by
  induction n with
  | zero => cases ho
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, add_zero]
    by_cases heq : o = n
    · subst heq
      have hSame : (List.range o).map g = (List.range o).map f := by
        apply List.map_congr_left
        intro i hi
        have hlt := List.mem_range.mp hi
        exact (hOther i (Nat.lt_succ_of_lt hlt) (Nat.ne_of_lt hlt)).symm
      rw [hSame, add_right_comm]
    · have hlt : o < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ho) heq
      have hlast : f n = g n := hOther n (Nat.lt_succ_self n) (Ne.symm heq)
      have hih := ih hlt fun i hi hne => hOther i (Nat.lt_succ_of_lt hi) hne
      rw [hlast]
      calc ((List.range n).map g).sum + g n + f o
          = ((List.range n).map g).sum + f o + g n := by ac_rfl
        _ = ((List.range n).map f).sum + g o + g n := by rw [hih]
        _ = ((List.range n).map f).sum + g n + g o := by ac_rfl

/-- **Exact $O(1)$-root incremental semiring weight-update law:**
When editing root `o` from `oldTree` to `newTree` preserves the guard-eligibility
mask and permissions on all other roots (with unchanged knowledge), the total
weighted firing contribution changes ONLY by the delta at root `o`. -/
theorem totalWeight_root_delta (w : Nat → Path → TellRule σ → K)
    (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (c : Config σ) (o : Nat) (oldTree newTree : Tree) (hget : c.roots[o]? = some oldTree)
    (hOtherPerm : ∀ i < c.roots.length, i ≠ o →
      ∀ (p : Path) (r : TellRule σ), perm c.roots (.put (i, p) r.rhs) = perm (c.roots.set o newTree) (.put (i, p) r.rhs))
    (hGuards : ∀ r ∈ rs, r.guard.eval (exposedCount mu c.roots) =
      r.guard.eval (exposedCount mu (c.roots.set o newTree))) :
    let c' : Config σ := ⟨c.roots.set o newTree, c.knowledge⟩
    totalWeight w mu perm rs c' + rootWeight w mu perm rs c o oldTree =
      totalWeight w mu perm rs c + rootWeight w mu perm rs c' o newTree := by
  intro c'
  have hlt : o < c.roots.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [totalWeight_decompose_roots, totalWeight_decompose_roots]
  have hLen : c'.roots.length = c.roots.length := List.length_set
  rw [hLen]
  let f : Nat → K := fun i => match c.roots[i]? with | none => 0 | some t => rootWeight w mu perm rs c i t
  let g : Nat → K := fun i => match c'.roots[i]? with | none => 0 | some t => rootWeight w mu perm rs c' i t
  have hfo : f o = rootWeight w mu perm rs c o oldTree := by simp [f, hget]
  have hgo : g o = rootWeight w mu perm rs c' o newTree := by simp [g, c', List.getElem?_set_self hlt]
  rw [← hfo, ← hgo]
  apply list_sum_replace_index f g o hlt
  intro i hi hne
  have hget' : c'.roots[i]? = c.roots[i]? := List.getElem?_set_ne (Ne.symm hne)
  simp only [f, g, hget']
  cases h : c.roots[i]? with
  | none => rfl
  | some t => exact rootWeight_congr w mu perm rs c c' i t (hOtherPerm i hi hne) hGuards rfl

/-- Composed incremental qualification law: when `recheckedCount = 0`, no guard in
`rs` changes across the edit, so `totalWeight` updates in O(1)-root delta form
without scanning any other root or re-evaluating any guard. -/
theorem totalWeight_root_delta_of_zero_recheck (w : Nat → Path → TellRule σ → K)
    (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (c : Config σ) (o : Nat) (oldTree newTree : Tree) (hget : c.roots[o]? = some oldTree)
    (hZero : recheckedCount mu oldTree newTree rs = 0)
    (hOtherPerm : ∀ i < c.roots.length, i ≠ o →
      ∀ (p : Path) (r : TellRule σ), perm c.roots (.put (i, p) r.rhs) = perm (c.roots.set o newTree) (.put (i, p) r.rhs)) :
    let c' : Config σ := ⟨c.roots.set o newTree, c.knowledge⟩
    totalWeight w mu perm rs c' + rootWeight w mu perm rs c o oldTree =
      totalWeight w mu perm rs c + rootWeight w mu perm rs c' o newTree := by
  have hNone := (recheckedCount_eq_zero_iff mu oldTree newTree rs).mp hZero
  exact totalWeight_root_delta w mu perm rs c o oldTree newTree hget hOtherPerm
    (fun r hr => (guard_untouched mu c.roots o oldTree newTree hget r (hNone r hr)).symm)

end WeightedClient

/-! ## Positive and negative controls -/

section Controls
open GuardedAddressedControls

def repairRules : List (TellRule Sig) :=
  [ mkRule tA tB (.exactly tA 1),
    mkRule tC tD (.exactly tAlarm 0),
    mkRule tUnlocked tLocked (.atLeast tUnlocked 1),
    mkRule tA tC (.exactly tD 0) ]

/-- Positive control 1: editing root 0 (`tA ↦ tB`) affects only 1 of 4 rules
(`recheckedCount = 1 < 4`) and `patchGuardMask` matches fresh evaluation. -/
theorem incremental_repair_skips_unrelated_guards :
    recheckedCount muAll tA tB repairRules = 1 ∧
    patchGuardMask muAll (deltaCount muAll (exposedCount muAll [tA, tC, tUnlocked]) tA tB) tA tB
        repairRules (guardMask muAll [tA, tC, tUnlocked] repairRules) =
      some (guardMask muAll [tB, tC, tUnlocked] repairRules) := by
  refine ⟨by decide_cbv, ?_⟩
  exact patchGuardMask_exact muAll [tA, tC, tUnlocked] 0 tA tB rfl repairRules

/-- Negative control: an absent-key birth (`tC ↦ tD` when rule 3 guards `(none tD)`)
IS detected by `guardAffected = true`, flipping rule 3's eligibility from `true` to `false`. -/
theorem absent_key_birth_triggers_repair :
    guardAffected muAll tC tD (mkRule tA tC (.exactly tD 0)) = true ∧
    (mkRule tA tC (.exactly tD 0)).guard.eval (exposedCount muAll [tA, tC]) = true ∧
    (mkRule tA tC (.exactly tD 0)).guard.eval (exposedCount muAll [tA, tD]) = false := by
  exact ⟨by decide_cbv, by decide_cbv, by decide_cbv⟩

/-- Positive control 2: once `[x = 100]` prunes a rule telling `[x = 200]`,
extending knowledge with `[y = 300]` keeps it permanently unsolvable. -/
theorem monotone_unsolvable_prunes_permanently :
    FreshExchangeAdmission.solves ([eqVC 0 100] ++ [eqVC 0 200]) = false ∧
    FreshExchangeAdmission.solves (([eqVC 0 100] ++ [eqVC 1 300]) ++ [eqVC 0 200]) = false := by
  have hBase : FreshExchangeAdmission.solves ([eqVC 0 100] ++ [eqVC 0 200]) = false := by decide_cbv
  exact ⟨hBase, unsolvable_monotone [eqVC 0 100] [eqVC 1 300] [eqVC 0 200] hBase⟩

/-- Positive control 3: semiring-weighted choice total obeys exact per-root
delta updates and agrees with choice cardinality under constant weight `1`. -/
theorem semiring_weight_delta_control :
    let rs := [mkRule tA tB, mkRule tC tD]
    let w : Nat → Path → TellRule Sig → Nat := fun o _ _ => o + 2
    let c : Config Sig := ⟨[tA, tC, tA], []⟩
    let c' : Config Sig := ⟨[tB, tC, tA], []⟩
    totalWeight (fun _ _ _ => (1 : Nat)) muAll permAll rs c = 3 ∧
    totalWeight w muAll permAll rs c = 9 ∧
    totalWeight w muAll permAll rs c' = 7 ∧
    totalWeight w muAll permAll rs c' + rootWeight w muAll permAll rs c 0 tA =
      totalWeight w muAll permAll rs c + rootWeight w muAll permAll rs c' 0 tB := by
  refine ⟨by decide_cbv, by decide_cbv, by decide_cbv, ?_⟩
  exact totalWeight_root_delta_of_zero_recheck (fun o _ _ => o + 2) muAll permAll
    [mkRule tA tB, mkRule tC tD] ⟨[tA, tC, tA], []⟩ 0 tA tB rfl (by decide_cbv)
    (fun _ _ _ _ _ => rfl)

/-- Negative control 2: length-mismatched guard masks are cleanly declined (`none`). -/
theorem patchGuardMask_rejects_length_mismatch :
    patchGuardMask muAll (exposedCount muAll [tB, tC, tUnlocked]) tA tB repairRules [true, false] = none := by
  decide_cbv

/-- Negative control 3: when editing root 0 flips a guard protecting a rule on
root 1 (`tC ↦ tD` flips `.exactly tD 0`), naive single-root delta fails (`recheckedCount = 1`
and `totalWeight c' + rootWeight c 0 tC ≠ totalWeight c + rootWeight c' 0 tD`). -/
theorem guard_flip_breaks_naive_root_delta :
    let rs := [mkRule tA tB (.exactly tD 0)]
    let w : Nat → Path → TellRule Sig → Nat := fun o _ _ => o + 2
    let c : Config Sig := ⟨[tC, tA], []⟩
    let c' : Config Sig := ⟨[tD, tA], []⟩
    recheckedCount muAll tC tD rs = 1 ∧
    totalWeight w muAll permAll rs c = 3 ∧
    totalWeight w muAll permAll rs c' = 0 ∧
    totalWeight w muAll permAll rs c' + rootWeight w muAll permAll rs c 0 tC ≠
      totalWeight w muAll permAll rs c + rootWeight w muAll permAll rs c' 0 tD := by
  refine ⟨by decide_cbv, by decide_cbv, by decide_cbv, ?_⟩
  decide_cbv

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedRepair
