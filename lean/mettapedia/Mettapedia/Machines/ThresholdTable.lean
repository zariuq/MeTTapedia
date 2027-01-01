module

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fintype.Card

/-!
# Exact keys for a table selected by a numeric threshold

Each row either has a last eligible threshold or remains available forever.
Observations are ordered lists with repetitions. Rows need not have distinct
payloads. For a fixed table with d distinct finite limits, d+1 keys are
necessary and sufficient to recover the entire selected list. This bound
concerns the result of dispatch, before running any selected operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ThresholdTable

structure Entry (α : Type) where
  limit : Option Nat
  value : α
  deriving DecidableEq, Repr

variable {α β : Type}

def eligible (p : Nat) : Option Nat → Bool
  | none => true
  | some k => decide (p ≤ k)

def select (rows : List (Entry α)) (p : Nat) : List α :=
  (rows.filter fun r => eligible p r.limit).map Entry.value

def limits (rows : List (Entry α)) : List Nat :=
  (rows.filterMap Entry.limit).dedup

private theorem agrees_of_length {xs : List β} {f g : β → Bool}
    (weaker : ∀ x, g x = true → f x = true)
    (same : (xs.filter f).length = (xs.filter g).length) :
    ∀ x ∈ xs, f x = g x := by
  have sub : (xs.filter g).Sublist (xs.filter f) := by
    have nested : (xs.filter f).filter g = xs.filter g := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      cases h : g x with
      | false => rfl
      | true => simp [weaker x h]
    rw [← nested]
    exact List.filter_sublist
  have eq := sub.eq_of_length same.symm
  intro x mem
  exact Bool.eq_iff_iff.mpr ⟨fun h => (List.mem_filter.mp (eq ▸
    (show x ∈ xs.filter f from List.mem_filter.mpr ⟨mem,h⟩) : x ∈ xs.filter g)).2, weaker x⟩

private theorem cut_iff (xs : List β) (bound : β → Option Nat) (p q : Nat) :
    (xs.filter fun x => eligible p (bound x)).length =
      (xs.filter fun x => eligible q (bound x)).length ↔
      ∀ x ∈ xs, eligible p (bound x) = eligible q (bound x) := by
  refine ⟨fun same => ?_, fun h => congrArg List.length (List.filter_congr h)⟩
  rcases Nat.le_total p q with le | le
  · exact agrees_of_length (fun x => by
      cases bound x <;> simp [eligible]
      omega) same
  · intro x mem
    exact (agrees_of_length (fun x => by
      cases bound x <;> simp [eligible]
      omega) same.symm x mem).symm

theorem same_iff (rows : List (Entry α)) (p q : Nat) :
    select rows p = select rows q ↔ ∀ k ∈ limits rows, (p ≤ k ↔ q ≤ k) := by
  have cuts : (∀ k ∈ limits rows, (p ≤ k ↔ q ≤ k)) ↔
      ∀ r ∈ rows, eligible p r.limit = eligible q r.limit := by
    simp only [limits, List.mem_dedup, List.forall_mem_filterMap]
    constructor
    · intro h r mem
      cases lim : r.limit with
      | none => rfl
      | some k => simp [eligible, h r mem k lim]
    · intro h r mem k lim
      have eq := Bool.eq_iff_iff.mp (h r mem)
      simpa [lim, eligible] using eq
  rw [cuts]
  constructor
  · intro h
    apply (cut_iff rows Entry.limit p q).mp
    simpa only [select, List.length_map] using congrArg List.length h
  · exact fun h => congrArg (List.map Entry.value) (List.filter_congr h)

/-- A finite rank, independent of the largest threshold in the table. -/
def key (rows : List (Entry α)) (p : Nat) : Fin ((limits rows).length + 1) :=
  ⟨((limits rows).filter fun k => decide (p ≤ k)).length,
   Nat.lt_succ_of_le (List.length_filter_le _ _)⟩

theorem key_exact (rows : List (Entry α)) (p q : Nat) :
    key rows p = key rows q ↔ select rows p = select rows q := by
  rw [Fin.ext_iff, same_iff]
  have steps (k : Nat) :
      eligible p (some k) = eligible q (some k) ↔ (p ≤ k ↔ q ≤ k) := by
    rw [Bool.eq_iff_iff]
    simp [eligible]
  have eq := cut_iff (limits rows) some p q
  simp only [steps] at eq
  exact eq

/-- Zero and each first excluded position realize pairwise different answers. -/
def probes (rows : List (Entry α)) : List Nat :=
  0 :: (limits rows).map Nat.succ

theorem separates {rows : List (Entry α)} {p q : Nat} (hp : p ∈ probes rows)
    (hq : q ∈ probes rows) (same : select rows p = select rows q) : p = q := by
  have cuts := (same_iff rows p q).mp same
  simp only [probes, List.mem_cons, List.mem_map] at hp hq
  apply Nat.le_antisymm
  · rcases hp with rfl | ⟨k, hk, rfl⟩
    · exact Nat.zero_le _
    · have h := cuts k hk
      omega
  · rcases hq with rfl | ⟨k, hk, rfl⟩
    · exact Nat.zero_le _
    · have h := cuts k hk
      omega

/-- Each bucket has a representative in the finite set of probes. -/
theorem represented (rows : List (Entry α)) (p : Nat) :
    ∃ r ∈ probes rows, key rows r = key rows p := by
  induction p with
  | zero => exact ⟨0, by simp [probes], rfl⟩
  | succ p ih =>
    by_cases hit : p ∈ limits rows
    · exact ⟨p.succ, by simp [probes, hit], rfl⟩
    obtain ⟨r, mem, eq⟩ := ih
    refine ⟨r, mem, eq.trans ?_⟩
    rw [key_exact, same_iff]
    intro k hk
    have ne : p ≠ k := fun he => hit (he.symm ▸ hk)
    omega

/-- This decoder establishes attainability. The list of answers can also
be prepared once by evaluating the probes in advance. -/
def decode (rows : List (Entry α)) (code : Fin ((limits rows).length + 1)) : List α :=
  match (probes rows).find? fun r => key rows r == code with
  | none => []
  | some p => select rows p

theorem recover (rows : List (Entry α)) (p : Nat) :
    decode rows (key rows p) = select rows p := by
  unfold decode
  split
  next miss =>
    obtain ⟨r, mem, eq⟩ := represented rows p
    exact absurd (beq_iff_eq.mpr eq) (List.find?_eq_none.mp miss r mem)
  next r hit =>
    have eq := List.find?_some hit
    exact (key_exact rows r p).mp (beq_iff_eq.mp eq)

/-- Applies to every finite representation through which the ordered
answer factors, including ones chosen after inspecting the entire table. -/
theorem least [Fintype β] (rows : List (Entry α)) (encode : Nat → β)
    (decode : β → List α) (correct : ∀ p, decode (encode p) = select rows p) :
    (limits rows).length + 1 ≤ Fintype.card β := by
  have distinct : (probes rows).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp, (List.nodup_dedup _).map Nat.succ_injective⟩
  have codes : ((probes rows).map encode).Nodup := by
    apply distinct.map_on
    intro p hp q hq h
    apply separates hp hq
    rw [← correct p, ← correct q, h]
  simpa [probes] using codes.length_le_card

end Mettapedia.Machines.ThresholdTable
