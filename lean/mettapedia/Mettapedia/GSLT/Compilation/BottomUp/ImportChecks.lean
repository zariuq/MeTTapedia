module

public import Mettapedia.GSLT.Compilation.BottomUp.ImportViews
public import Mathlib.Basic.Nontrivial.Defs

/-!
# The cost of exact import validation

The algorithm probes each distinct requested name and each distinct
resolved target at most once. Under independent changes to these cells,
any sound adaptive validator accepting a view must probe at least these
locations. The target of validation is equality of all observed import
replies. If a reader only cares about part of the text, this may be
stronger than preserving its result.

We count accesses to a snapshot, excluding the cost of preparing the
index and comparing individual texts. A trusted aggregate revision stamp
changes the oracle and is outside this lower bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ImportViews

open Mettapedia.GSLT.Memo

variable {P K T A : Type}

abbrev Test (P K T : Type) := Calls (Location P K) (Reply K T) Bool

section Check
variable [DecidableEq K] [DecidableEq T] (old now : View P K T)

def check : List (Location P K) → Test P K T
  | [] => .pure true
  | i::rest => .call i fun answer =>
      if answer = old.observe i then check rest else .pure false

theorem checks (xs : List (Location P K)) :
    (check old xs).run now.observe = true ↔ ∀ i ∈ xs, now.observe i = old.observe i := by
  induction xs with
  | nil => simp [check,Calls.run]
  | cons i rest ih =>
    rw [check,Calls.run]
    by_cases same : now.observe i = old.observe i <;> simp [same,ih,Calls.run]

theorem check_length (xs : List (Location P K)) : (check old xs).AtMost xs.length := by
  induction xs with
  | nil => exact .pure _ _
  | cons i rest ih =>
    apply Calls.AtMost.call
    intro answer
    split
    · exact ih
    · exact .pure _ _

variable [DecidableEq P]

def validate (ps : List P) := check old (locations old ps).dedup

theorem validates (ps : List P) :
    (validate old ps).run now.observe = true ↔ Same old now ps := by
  simp [validate,checks,same_iff]

theorem run_again (s : Source P K T A)
    (passed : (validate old (s.trace old.lookup)).run now.observe = true) :
    s.run now.lookup = s.run old.lookup ∧ footprint s now = footprint s old := by
  have good := (same_iff ..).mp ((validates old now _).mp passed)
  have eq := reuse s old now good
  exact ⟨eq.1,eq.2.2⟩

end Check

section Lower
variable [DecidableEq P] [DecidableEq K] [Nonempty K] [Nontrivial T]

private theorem change (v : View P K T) (i : Location P K) :
    ∃ w : View P K T, w.observe i ≠ v.observe i ∧
      ∀ j, j ≠ i → w.observe j = v.observe j := by
  cases i with
  | inl p =>
    obtain ⟨key⟩ := ‹Nonempty K›
    let fresh := if (v.resolve p).isSome then none else some key
    refine ⟨{v with resolve := Function.update v.resolve p fresh},?_,?_⟩
    · simp [View.observe,fresh]
      cases v.resolve p <;> simp
    · rintro (q|k) ne
      · simp [View.observe,Function.update_of_ne (by simpa using ne : q ≠ p)]
      · rfl
  | inr k =>
    obtain ⟨other,ne⟩ := exists_ne (v.load k)
    refine ⟨{v with load := Function.update v.load k other},by simp [View.observe,ne],?_⟩
    rintro (p|j) diff
    · rfl
    · simp [View.observe,Function.update_of_ne (by simpa using diff : j ≠ k)]

/-- A skipped address can change while the entire decision tree takes
the same path. The changed answer violates the specified observation. -/
theorem required (old now : View P K T) (ps : List P) (t : Test P K T)
    (sound : ∀ v, t.run v.observe = true → Same old v ps)
    (accepted : t.run now.observe = true) :
    (locations old ps).dedup.Subperm (t.trace now.observe) := by
  apply (List.nodup_dedup _).subperm
  intro i hi
  by_contra miss
  obtain ⟨w,ne,others⟩ := change now i
  have rerun : t.run w.observe = t.run now.observe :=
    t.run_congr fun j hj => others j (by rintro rfl; exact miss hj)
  have h := List.mem_dedup.mp hi
  exact ne (((same_iff ..).mp (sound w (rerun.trans accepted)) i h).trans
    ((same_iff ..).mp (sound now accepted) i h).symm)

theorem optimal [DecidableEq T] (old now : View P K T) (ps : List P)
    (unchanged : Same old now ps) :
    ((validate old ps).trace now.observe).length = (locations old ps).dedup.length ∧
    ∀ t : Test P K T, (∀ v, t.run v.observe = true → Same old v ps) →
      t.run now.observe = true →
      ((validate old ps).trace now.observe).length ≤ (t.trace now.observe).length := by
  have lower := (required old now ps (validate old ps)
    (fun v => (validates old v ps).mp) ((validates old now ps).mpr unchanged)).length_le
  have upper := (check_length old (locations old ps).dedup).length_trace_le now.observe
  exact ⟨le_antisymm upper lower, fun t sound ok =>
    upper.trans (required old now ps t sound ok).length_le⟩

end Lower

namespace Examples

def choose : Source Bool Bool Nat Nat :=
  .call false fun
    | some (_,x) => .pure x
    | none => .call true fun y => .pure ((y.map Prod.snd).getD 0)

def before : View Bool Bool Nat := ⟨fun p => if p then some true else none,
  fun k => if k then 3 else 7⟩

def after : View Bool Bool Nat := {before with resolve := some}

theorem miss_changes_selection :
    before.lookup true = after.lookup true ∧
    choose.run before.lookup = 3 ∧ choose.run after.lookup = 7 ∧
    (validate before (choose.trace before.lookup)).run after.observe = false := by decide

def aliasing : View Bool Bool Nat := {before with resolve := fun _ => some true}

/-- Same two names, same text check shared, even when requested again. -/
theorem shared :
    ((validate aliasing [true,false,true]).trace aliasing.observe).length = 3 ∧
    (validate aliasing [true,false,true]).run after.observe = false := by decide

/-- Recording a new version after reusing an old body can make the
subsequent validation succeed indefinitely on a stale value. -/
theorem relabel :
    let source := choose
    let changed := {before with load := fun _ => 9}
    let ps := source.trace before.lookup
    (validate before ps).run changed.observe = false ∧
    (validate changed ps).run changed.observe = true ∧
    source.run before.lookup ≠ source.run changed.lookup := by decide

end Examples
end Mettapedia.GSLT.Compilation.BottomUp.ImportViews
