module

public import Mettapedia.OSLF.MeTTaIL.PassageAnalysis

/-!
# An exact finite comparison for two passages

The two least accepted ranges test the ambient conditions. One
sufficiently high variable determines both actions beyond their finite
local parts. Pairing this variable with each earlier one exposes that
slot even when the passage refuses a smaller ambient range.

Failure supplies a particular pattern on which one side refuses or the
two results differ. Success applies to every pattern, under arbitrary
binders, without requiring the same representation of the two passages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax ReferenceStep

namespace Analysis

variable (a b : Analysis)

def leastInput : Pattern :=
  if a.threshold = 0 then .collection .vec [] none else .bvar (a.threshold - 1)

theorem least_range : a.leastInput.looseBVarRange = a.threshold := by
  rw [leastInput]
  split <;> simp only [Pattern.looseBVarRange, Pattern.looseBVarRangeList] <;> omega

theorem least_success : ∃ q, a.act a.leastInput = some q := by
  rw [act, least_range, ite_eq_left (le_refl _), leastInput]
  split
  · exact ⟨.collection .vec [] none, rfl⟩
  · have := a.enough
    exact ⟨_, a.ambient _ (by omega)⟩

theorem threshold_le (h : a.act a.leastInput = b.act a.leastInput) : b.threshold ≤ a.threshold := by
  obtain ⟨q, ok⟩ := a.least_success
  rw [h, act, least_range] at ok
  split at ok
  · assumption
  · contradiction

/-- An ambient variable can also carry a local observation into the
common admissible range, without binding or changing its index. -/
def pair (n i : ℕ) : Pattern := .collection .vec [.bvar n, .bvar i] none

def high (n : ℕ) : Pattern := .bvar (a.target + (n - a.source))

theorem high_act {n : ℕ} (above : a.source ≤ n) (ok : a.threshold ≤ n) :
    a.act (.bvar n) = some (a.high n) := by
  rw [act, ite_eq_left (show a.threshold ≤ (Pattern.bvar n).looseBVarRange from Nat.le_succ_of_le ok)]
  exact a.ambient _ above

theorem pair_act {n : ℕ} (above : a.source ≤ n) (ok : a.threshold ≤ n) (i : ℕ) :
    a.act (pair n i) = (a.action.act (.bvar i)).map
      (fun p => .collection .vec [a.high n, p] none) := by
  have room : a.threshold ≤ (pair n i).looseBVarRange := by
    simp only [pair, Pattern.looseBVarRange, Pattern.looseBVarRangeList]
    omega
  rw [act, ite_eq_left room, pair, PartialAssignment.collection]
  rw [List.mapM_cons, a.ambient n above]
  cases h : a.action.act (.bvar i) <;> simp [h, high]

def width : ℕ := max a.source b.source
def anchor : ℕ := max (a.width b) (max a.threshold b.threshold)

def probes : List Pattern :=
  [a.leastInput, b.leastInput, .bvar (a.anchor b)] ++
    (List.range (a.width b)).map (pair (a.anchor b))

theorem probes_length : (a.probes b).length = a.width b + 3 := by
  simp [probes]

/-- Every sample is scoped in one explicitly known context. -/
theorem probes_scoped (p : Pattern) (h : p ∈ a.probes b) :
    p.isWellScopedAt (a.anchor b + 1) = true := by
  rw [Pattern.isWellScopedAt_iff_looseBVarRange_le]
  simp only [probes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at h
  rcases h with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · rw [least_range]
    unfold anchor
    omega
  · rw [least_range]
    unfold anchor
    omega
  · exact le_refl _
  · simp only [pair, Pattern.looseBVarRange, Pattern.looseBVarRangeList]
    unfold anchor
    omega

theorem exact_of_probes (agrees : ∀ p ∈ a.probes b, a.act p = b.act p) : a.act = b.act := by
  have same := Nat.le_antisymm (b.threshold_le a (agrees _ (by simp [probes])).symm)
    (a.threshold_le b (agrees _ (by simp [probes])))
  let n := a.anchor b
  have largeA : a.source ≤ n := by unfold n anchor width; omega
  have largeB : b.source ≤ n := by unfold n anchor width; omega
  have okA : a.threshold ≤ n := by unfold n anchor; omega
  have okB : b.threshold ≤ n := by unfold n anchor; omega
  have highEq := agrees (.bvar n) (by simp [probes, n])
  rw [a.high_act largeA okA, b.high_act largeB okB, Option.some.injEq] at highEq
  have pointwise : a.action.act = b.action.act := by
    apply (PartialAssignment.extensional_iff _ _).mpr
    intro i
    by_cases small : i < a.width b
    · have eq := agrees (pair n i) (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)))
      rw [a.pair_act largeA okA, b.pair_act largeB okB, highEq] at eq
      cases ha : a.action.act (.bvar i) <;> cases hb : b.action.act (.bvar i) <;>
        simp [ha, hb] at eq ⊢
      exact eq
    · unfold width at small
      rw [a.ambient _ (by omega), b.ambient _ (by omega)]
      have e := Pattern.bvar.inj highEq
      congr 2
      omega
  funext p
  rw [act, act, same, pointwise]

end Analysis

def probes : Option Analysis → Option Analysis → List Pattern
  | none, none => []
  | some a, none | none, some a => [a.leastInput]
  | some a, some b => a.probes b

theorem probes_exact (a b : Option Analysis) :
    (∀ p ∈ probes a b, run a p = run b p) ↔ run a = run b := by
  refine ⟨?_, fun same p _ => congrFun same p⟩
  intro agrees
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      obtain ⟨q, yes⟩ := b.least_success
      have eq : none = b.act b.leastInput := agrees _ List.mem_cons_self
      rw [yes] at eq
      contradiction
  | some a =>
    cases b with
    | none =>
      obtain ⟨q, yes⟩ := a.least_success
      have eq : a.act a.leastInput = none := agrees _ List.mem_cons_self
      rw [yes] at eq
      contradiction
    | some b => exact a.exact_of_probes b agrees

def difference (p q : Passage) : Option Pattern :=
  let a := analyse p
  let b := analyse q
  (probes a b).find? fun t => decide (run a t ≠ run b t)

theorem difference_none (p q : Passage) :
    difference p q = none ↔ p.act = q.act := by
  rw [difference, List.find?_eq_none]
  simp only [decide_eq_true_eq, not_not, analyse_exact]
  simpa only [funext_iff, analyse_exact] using probes_exact (analyse p) (analyse q)

theorem difference_some {p q : Passage} {t : Pattern} (h : difference p q = some t) :
    p.act t ≠ q.act t := by
  unfold difference at h
  have test := List.find?_some h
  simpa only [decide_eq_true_eq, analyse_exact] using test

theorem difference_witness {p q : Passage} {t : Pattern} {a b : Analysis}
    (pa : analyse p = some a) (qb : analyse q = some b)
    (h : difference p q = some t) :
    t.isWellScopedAt (a.anchor b + 1) = true ∧ p.act t ≠ q.act t := by
  refine ⟨a.probes_scoped b t ?_, difference_some h⟩
  unfold difference at h
  have mem := List.mem_of_find?_eq_some h
  rw [pa, qb] at mem
  exact mem

/-- A direct decision for replacing a passage by capture and movement. -/
def transports (p : Passage) (origin use : ℕ) : Bool :=
  (difference p (.move origin use)).isNone

theorem transports_iff (p : Passage) (origin use : ℕ) :
    transports p origin use ↔ ∀ t, p.act t = moveBVars origin use t := by
  rw [transports, Option.isNone_iff_eq_none, difference_none, funext_iff]
  rfl

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
