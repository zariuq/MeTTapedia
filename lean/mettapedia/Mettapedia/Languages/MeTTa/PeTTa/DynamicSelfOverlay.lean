module

public import Mathlib.Data.List.Basic

/-!
# Soundness and zero-tax fast path for dynamic `&self` equation overlays

Models a PeTTa program compiled against a static set of `&self` equations
together with a live dynamic overlay updated by `add-atom`, `remove-atom`,
and `transaction` commit/rollback.

Key laws:
1. **O(1) inactive fast path**: when no dynamic equation addition or static
   equation removal has occurred (`ov.isActive = false`), the live effective
   equation set equals the static compiled set verbatim and guarded dispatch
   avoids scanning the overlay completely.
2. **Arity widening over static `Excess`**: adding a wider equation for `f`
   upgrades a statically `Excess` or `Absent` call to `Exact` and recovers
   its answers under guarded dispatch.
3. **Static equation removal & re-addition**: removing a statically compiled
   equation masks only matching static rules while keeping sibling static
   and added rules active; re-adding restores membership.
4. **Transaction rollback boundary**: aborting a transaction restores the
   equation overlay (including its inactive guard) while preserving
   non-backtrackable state cells (`change-state!`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.DynamicSelfOverlay

/-- A simplified equation record keyed by head symbol, arity, and payload tag. -/
structure EqRule (H Body : Type) where
  head : H
  arity : Nat
  body : Body
deriving DecidableEq, Repr

/-- Live mutation overlay over a statically compiled `&self` equation table. -/
structure Overlay (H Body : Type) where
  added : List (EqRule H Body) := []
  removed : List (EqRule H Body) := []
deriving DecidableEq, Repr

/-- O(1) guard bit tracking whether any live equation mutation is active. -/
def Overlay.isActive {H Body : Type} (ov : Overlay H Body) : Bool :=
  !ov.added.isEmpty || !ov.removed.isEmpty

/-- Arity classification of a call `(f, n)` against a rule table. -/
inductive ArityClass where
  | exact
  | underApplied
  | excess
  | absent
deriving DecidableEq, Repr

section Operations

variable {H Body V S : Type} [DecidableEq H] [DecidableEq Body]

/-- Effective live equations: surviving static equations followed by dynamically added ones. -/
def effectiveRules (static : List (EqRule H Body)) (ov : Overlay H Body) : List (EqRule H Body) :=
  static.filter (fun r => decide (r ∉ ov.removed)) ++ ov.added

/-- Add an equation to the live overlay (`add-atom &self (= ...)`). -/
def addRule (ov : Overlay H Body) (r : EqRule H Body) : Overlay H Body :=
  { ov with added := ov.added ++ [r] }

/-- Remove all matching occurrences of an equation (`remove-atom &self (= ...)`).
Drops matching copies from `added` and records `r` in `removed` so any static copy is masked. -/
def removeRule (ov : Overlay H Body) (r : EqRule H Body) : Overlay H Body :=
  { added := ov.added.filter (fun x => decide (x ≠ r))
    removed := if r ∈ ov.removed then ov.removed else r :: ov.removed }

/-- Classify a call `(f, n)` against a rule table. -/
def arityClass (rules : List (EqRule H Body)) (f : H) (n : Nat) : ArityClass :=
  if rules.any (fun r => decide (r.head = f ∧ r.arity = n)) then .exact
  else if rules.any (fun r => decide (r.head = f ∧ n < r.arity)) then .underApplied
  else if rules.any (fun r => decide (r.head = f)) then .excess
  else .absent

/-- Reference semantics: evaluate every matching rule of `(f, n)` in `rules`. -/
def referenceDispatch (rules : List (EqRule H Body)) (f : H) (n : Nat)
    (eval : EqRule H Body → List V) : List V :=
  (rules.filter (fun r => decide (r.head = f ∧ r.arity = n))).flatMap eval

/-- Guarded two-tier dispatch: O(1) static fast path when `!ov.isActive`,
otherwise full effective-rule dispatch over surviving static + added rules. -/
def guardedDispatch (static : List (EqRule H Body)) (ov : Overlay H Body) (f : H) (n : Nat)
    (eval : EqRule H Body → List V) : List V :=
  if ov.isActive then
    referenceDispatch (effectiveRules static ov) f n eval
  else
    referenceDispatch static f n eval

/-- Number of overlay entries inspected by `guardedDispatch` (0 on the static fast path). -/
def overlayWork (ov : Overlay H Body) : Nat :=
  if ov.isActive then ov.added.length + ov.removed.length else 0

/-- World state pairing backtrackable `&self` equation overlay with non-backtrackable state cells. -/
structure World (H Body S : Type) where
  overlay : Overlay H Body
  state : S
deriving DecidableEq, Repr

/-- Transaction boundary: commit keeps both overlay and state; rollback restores the
equation overlay while preserving non-backtrackable state mutations. -/
def withTransaction (commit : Bool) (body : World H Body S → World H Body S)
    (w : World H Body S) : World H Body S :=
  let next := body w
  if commit then next else { overlay := w.overlay, state := next.state }

/-! ## Core Soundness & Efficiency Theorems -/

omit [DecidableEq H] [DecidableEq Body] in
theorem inactive_iff (ov : Overlay H Body) :
    ov.isActive = false ↔ ov.added = [] ∧ ov.removed = [] := by
  cases ov with
  | mk added removed =>
    cases added <;> cases removed <;> simp [Overlay.isActive]

theorem effectiveRules_of_inactive (static : List (EqRule H Body)) {ov : Overlay H Body}
    (h : ov.isActive = false) :
    effectiveRules static ov = static := by
  obtain ⟨hadd, hrem⟩ := (inactive_iff ov).mp h
  simp [effectiveRules, hadd, hrem]

theorem inactive_fast_path_exact (static : List (EqRule H Body)) {ov : Overlay H Body}
    (h : ov.isActive = false) (f : H) (n : Nat) (eval : EqRule H Body → List V) :
    guardedDispatch static ov f n eval = referenceDispatch static f n eval ∧
    effectiveRules static ov = static ∧
    arityClass (effectiveRules static ov) f n = arityClass static f n ∧
    overlayWork ov = 0 := by
  have heff := effectiveRules_of_inactive static h
  refine ⟨by simp [guardedDispatch, h], heff, by rw [heff], by simp [overlayWork, h]⟩

theorem guardedDispatch_sound (static : List (EqRule H Body)) (ov : Overlay H Body)
    (f : H) (n : Nat) (eval : EqRule H Body → List V) :
    guardedDispatch static ov f n eval =
      referenceDispatch (effectiveRules static ov) f n eval := by
  cases h : ov.isActive with
  | true => simp [guardedDispatch, h]
  | false =>
    simp [guardedDispatch, h, effectiveRules_of_inactive static h]

theorem mem_effectiveRules_iff (static : List (EqRule H Body)) (ov : Overlay H Body)
    (r : EqRule H Body) :
    r ∈ effectiveRules static ov ↔ (r ∈ static ∧ r ∉ ov.removed) ∨ r ∈ ov.added := by
  simp [effectiveRules]

theorem removeRule_masks_target (static : List (EqRule H Body)) (ov : Overlay H Body)
    (target : EqRule H Body) :
    target ∉ effectiveRules static (removeRule ov target) := by
  rw [mem_effectiveRules_iff]
  simp only [removeRule, List.mem_filter, decide_eq_true_eq, ne_eq, not_true_eq_false,
    and_false, or_false, not_and, not_not]
  intro _
  split_ifs with h
  · exact h
  · exact List.mem_cons_self

theorem removeRule_preserves_other (static : List (EqRule H Body)) (ov : Overlay H Body)
    {target other : EqRule H Body} (hne : other ≠ target) :
    other ∈ effectiveRules static (removeRule ov target) ↔
      other ∈ effectiveRules static ov := by
  rw [mem_effectiveRules_iff, mem_effectiveRules_iff]
  simp only [removeRule, List.mem_filter, decide_eq_true_eq]
  split_ifs <;> simp [hne]

theorem addRule_after_remove_restores (static : List (EqRule H Body)) (ov : Overlay H Body)
    (r : EqRule H Body) :
    r ∈ effectiveRules static (addRule (removeRule ov r) r) := by
  rw [mem_effectiveRules_iff]
  right
  simp [addRule]

theorem add_then_remove_annihilates_fresh (static : List (EqRule H Body))
    (ov : Overlay H Body) {r : EqRule H Body} (hnotStatic : r ∉ static)
    (hnotAdded : r ∉ ov.added) :
    effectiveRules static (removeRule (addRule ov r) r) = effectiveRules static ov := by
  unfold effectiveRules removeRule addRule
  have hstatic :
      static.filter (fun x => decide (x ∉ if r ∈ ov.removed then ov.removed else r :: ov.removed)) =
        static.filter (fun x => decide (x ∉ ov.removed)) := by
    apply List.filter_congr
    intro x hx
    have hxr : x ≠ r := fun heq => hnotStatic (heq ▸ hx)
    split_ifs <;> simp [hxr]
  have hadded :
      (ov.added ++ [r]).filter (fun x => decide (x ≠ r)) = ov.added := by
    rw [List.filter_append]
    have h1 : ov.added.filter (fun x => decide (x ≠ r)) = ov.added :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (fun heq => hnotAdded (heq ▸ hx))
    rw [h1]
    simp
  rw [hstatic, hadded]

theorem arity_widening_recovers_exact (static : List (EqRule H Body)) (ov : Overlay H Body)
    (r : EqRule H Body) :
    arityClass (effectiveRules static (addRule ov r)) r.head r.arity = .exact := by
  unfold arityClass
  have hmem : r ∈ effectiveRules static (addRule ov r) := by
    rw [mem_effectiveRules_iff]
    right
    simp [addRule]
  have hany : (effectiveRules static (addRule ov r)).any
      (fun x => decide (x.head = r.head ∧ x.arity = r.arity)) = true :=
    List.any_eq_true.mpr ⟨r, hmem, by simp⟩
  rw [hany]
  rfl

theorem arity_widening_emits_added_answers (static : List (EqRule H Body)) (ov : Overlay H Body)
    (r : EqRule H Body) (eval : EqRule H Body → List V) (v : V) (hv : v ∈ eval r) :
    v ∈ guardedDispatch static (addRule ov r) r.head r.arity eval := by
  rw [guardedDispatch_sound]
  unfold referenceDispatch
  rw [List.mem_flatMap]
  refine ⟨r, ?_, hv⟩
  rw [List.mem_filter]
  refine ⟨?_, by simp⟩
  rw [mem_effectiveRules_iff]
  right
  simp [addRule]

theorem transaction_rollback_restores_overlay_keeps_state
    (static : List (EqRule H Body)) (body : World H Body S → World H Body S)
    (w : World H Body S) (f : H) (n : Nat) (eval : EqRule H Body → List V) :
    let rolled := withTransaction false body w
    rolled.overlay = w.overlay ∧
    rolled.state = (body w).state ∧
    effectiveRules static rolled.overlay = effectiveRules static w.overlay ∧
    guardedDispatch static rolled.overlay f n eval = guardedDispatch static w.overlay f n eval := by
  simp [withTransaction]

/-- Transaction outcome matching `Spaces.TransactionOf` + `Errors.TransactionWithErrorsOf`:
first-answer commit (`hit`), empty rollback (`empty`), or raised-error rollback (`stopped`). -/
inductive TxOutcome (V E : Type) where
  | hit (v : V)
  | empty
  | stopped (err : E)
deriving DecidableEq, Repr

/-- Transaction boundary with error rollback: commits only on `hit v`, rolls back
the equation overlay on both `empty` and `stopped err` (re-raising `stopped err`),
while always preserving non-backtrackable state mutations. -/
def runTransaction {E : Type}
    (body : World H Body S → TxOutcome V E × World H Body S)
    (w : World H Body S) : TxOutcome V E × World H Body S :=
  let (res, next) := body w
  match res with
  | .hit v => (.hit v, next)
  | .empty => (.empty, { overlay := w.overlay, state := next.state })
  | .stopped err => (.stopped err, { overlay := w.overlay, state := next.state })

theorem transaction_stopped_rolls_back_and_reraises {E : Type}
    (static : List (EqRule H Body))
    (body : World H Body S → TxOutcome V E × World H Body S)
    (w : World H Body S) (err : E) (next : World H Body S)
    (hstop : body w = (.stopped err, next))
    (f : H) (n : Nat) (eval : EqRule H Body → List V) :
    let (res, after) := runTransaction body w
    res = .stopped err ∧
    after.overlay = w.overlay ∧
    after.state = next.state ∧
    effectiveRules static after.overlay = effectiveRules static w.overlay ∧
    guardedDispatch static after.overlay f n eval = guardedDispatch static w.overlay f n eval := by
  simp [runTransaction, hstop]

end Operations

section Controls

abbrev SampleRule := EqRule String Nat
def evalBody (r : SampleRule) : List Nat := [r.body]

/-- Positive + negative control for dynamic arity widening over static `Excess`:
static `(= (f $x) 10)` classifies `(f 1 2)` as `.excess` (0 answers); adding
`(= (f $x $y) 20)` upgrades arity 2 to `.exact` and emits `[20]`, whereas a
static-only fallback returns `[] ≠ [20]`. -/
theorem arity_widening_control :
    let f1 : SampleRule := ⟨"f", 1, 10⟩
    let f2 : SampleRule := ⟨"f", 2, 20⟩
    let static : List SampleRule := [f1]
    let ov := addRule ({} : Overlay String Nat) f2
    arityClass static "f" 2 = .excess ∧
      arityClass (effectiveRules static ov) "f" 2 = .exact ∧
      guardedDispatch static ov "f" 2 evalBody = [20] ∧
      referenceDispatch static "f" 2 evalBody = [] := by
  decide

/-- Positive + negative control for static equation removal:
removing static `(= (f 1) 10)` masks `10` while keeping sibling `(= (f 2) 20)`
and newly added `(= (f 1) 30)` active; ignoring the removal mask leaks stale `10`. -/
theorem static_removal_control :
    let r1 : SampleRule := ⟨"f", 1, 10⟩
    let r2 : SampleRule := ⟨"f", 2, 20⟩
    let r1New : SampleRule := ⟨"f", 1, 30⟩
    let static : List SampleRule := [r1, r2]
    let ov := addRule (removeRule ({} : Overlay String Nat) r1) r1New
    guardedDispatch static ov "f" 1 evalBody = [30] ∧
      guardedDispatch static ov "f" 2 evalBody = [20] ∧
      referenceDispatch (static ++ ov.added) "f" 1 evalBody = [10, 30] := by
  decide

/-- Positive + negative control for transaction rollback + non-backtrackable state:
inside an aborted transaction that adds `(= (g 1) 99)` and updates state `0 -> 42`,
rollback restores `isActive = false` (0 overlay work, `[]` answers) while keeping `state = 42`. -/
theorem transaction_rollback_control :
    let g1 : SampleRule := ⟨"g", 1, 99⟩
    let static : List SampleRule := []
    let w0 : World String Nat Nat := ⟨{}, 0⟩
    let body : World String Nat Nat → World String Nat Nat :=
      fun w => ⟨addRule w.overlay g1, 42⟩
    let committed := withTransaction true body w0
    let rolled := withTransaction false body w0
    committed.overlay.isActive = true ∧
      guardedDispatch static committed.overlay "g" 1 evalBody = [99] ∧
      rolled.overlay.isActive = false ∧
      overlayWork rolled.overlay = 0 ∧
      guardedDispatch static rolled.overlay "g" 1 evalBody = [] ∧
      rolled.state = 42 := by
  decide

/-- Positive + negative control for raised-error transaction rollback:
a failing `(/ 1 0)` error after adding `(= (g 1) 99)` rolls back the overlay
(`isActive = false`, `[]` answers), preserves non-backtrackable state `42`,
and re-raises `.stopped "zero_divisor"` (unlike a naive commit-or-ignore path
that leaks `(= (g 1) 99)`). -/
theorem transaction_error_rollback_control :
    let g1 : SampleRule := ⟨"g", 1, 99⟩
    let static : List SampleRule := []
    let w0 : World String Nat Nat := ⟨{}, 0⟩
    let body : World String Nat Nat → TxOutcome Nat String × World String Nat Nat :=
      fun w => (.stopped "zero_divisor", ⟨addRule w.overlay g1, 42⟩)
    let (res, after) := runTransaction body w0
    res = .stopped "zero_divisor" ∧
      after.overlay.isActive = false ∧
      overlayWork after.overlay = 0 ∧
      guardedDispatch static after.overlay "g" 1 evalBody = [] ∧
      after.state = 42 ∧
      guardedDispatch static (body w0).2.overlay "g" 1 evalBody = [99] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.DynamicSelfOverlay
