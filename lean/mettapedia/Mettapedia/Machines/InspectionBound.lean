module

public import Mettapedia.Machines.VariableCells.Costs
public import Mettapedia.Machines.ReadOnlyQuerySupport
public import Mathlib.Data.Finset.Card

/-!
# The information required by a verifier on an individual input

The legal stores need not vary independently. A finite set of addresses
certifies an answer precisely when it meets every legal edit that would
change the answer. This gives a pointwise lower bound for all adaptive
queries, even when the allowed edits have to change many cells at once.

Conversely, test the saved values on the certificate, reusing a prior
correct answer on a hit and the ordinary query otherwise. At the saved
input this attains the bound. Different inputs can require incompatible
first probes, so this need not give one globally optimal verifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Inspection

open VariableCells (answer addresses answer_congr answer_read addresses_read)

variable {Key Word Answer : Type} {legal : Set (Key → Word)}
    {judge : (Key → Word) → Answer} {source : Key → Word}
    {program : Program Key Word Answer} {cut : Finset Key}

def Correct (legal : Set (Key → Word)) (judge : (Key → Word) → Answer)
    (program : Program Key Word Answer) :=
  ∀ input ∈ legal, answer input program = judge input

def Protects (legal : Set (Key → Word)) (judge : (Key → Word) → Answer)
    (source : Key → Word) (cut : Finset Key) :=
  ∀ other ∈ legal, (∀ i ∈ cut, source i = other i) → judge source = judge other

theorem hits_iff :
    Protects legal judge source cut ↔
      ∀ other ∈ legal, judge source ≠ judge other → ∃ k ∈ cut, source k ≠ other k := by
  constructor
  · intro enough other allowed ne
    by_contra absent
    push Not at absent
    exact ne (enough other allowed absent)
  · intro hits other allowed same
    by_contra ne
    obtain ⟨k, present, changed⟩ := hits other allowed ne
    exact changed (same k present)

def Sensitive (legal : Set (Key → Word)) (judge : (Key → Word) → Answer)
    (source : Key → Word) (k : Key) :=
  ∃ other ∈ legal, (∀ j, j ≠ k → source j = other j) ∧ judge source ≠ judge other

theorem required (enough : Protects legal judge source cut) {k : Key}
    (sensitive : Sensitive legal judge source k) : k ∈ cut := by
  obtain ⟨edit, allowed, other, different⟩ := sensitive
  obtain ⟨j, inCut, altered⟩ := hits_iff.mp enough edit allowed different
  obtain rfl : j = k := by by_contra neq; exact altered (other j neq)
  exact inCut

variable [DecidableEq Key]

theorem reads_protect (ok : Correct legal judge program) (allowed : source ∈ legal) :
    Protects legal judge source (addresses source program).toFinset := by
  intro other legal' agree
  rw [← ok source allowed, ← ok other legal']
  exact answer_congr program fun i used => agree i (List.mem_toFinset.mpr used)

theorem sensitive_lower (ok : Correct legal judge program) (allowed : source ∈ legal)
    (critical : Finset Key) (witness : ∀ i ∈ critical, Sensitive legal judge source i) :
    critical.card ≤ (addresses source program).length := by
  have sub : critical ⊆ (addresses source program).toFinset :=
    fun i hi => required (reads_protect ok allowed) (witness i hi)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

section Retained

variable [DecidableEq Word]

/-- A mismatch executes the actual fallback query on the new store.
The retained answer is computed by the original verifier. -/
def reuse (baseline : Key → Word) (fallback : Program Key Word Answer) :
    List Key → Program Key Word Answer
  | [] => .pure (answer baseline fallback)
  | i :: rest => .read i fun w =>
    if w = baseline i then reuse baseline fallback rest else fallback

omit [DecidableEq Key] in
theorem reuse_hit {other : Key → Word} (ks : List Key) (same : ∀ i ∈ ks, source i = other i) :
    answer other (reuse source program ks) = answer source program ∧
    addresses other (reuse source program ks) = ks := by
  induction ks with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    rw [reuse, answer_read, addresses_read, ite_eq_left (same i List.mem_cons_self).symm]
    have ok := ih fun j h => same j (List.mem_cons_of_mem _ h)
    exact ⟨ok.1, congrArg (List.cons i) ok.2⟩

omit [DecidableEq Key] in
theorem reuse_miss {other : Key → Word} (ks : List Key) (changed : ∃ i ∈ ks, source i ≠ other i) :
    answer other (reuse source program ks) = answer other program := by
  induction ks with
  | nil => simp at changed
  | cons i rest ih =>
    rw [reuse, answer_read]
    split
    · rename_i here
      obtain ⟨j, seen, ne⟩ := changed
      apply ih
      rcases List.mem_cons.mp seen with rfl | later
      · exact (ne here.symm).elim
      · exact ⟨j, later, ne⟩
    · rfl

omit [DecidableEq Key] in
theorem cached (ok : Correct legal judge program) (allowed : source ∈ legal)
    (enough : Protects legal judge source cut) :
    Correct legal judge (reuse source program cut.toList) := by
  intro other valid
  by_cases same : ∀ i ∈ cut.toList, source i = other i
  · rw [(reuse_hit cut.toList same).1, ok _ allowed]
    exact enough _ valid (by simpa using same)
  · push Not at same
    rw [reuse_miss cut.toList same, ok _ valid]

/-- Exact certificate complexity. The upper bound is constructive given
a chosen cut and a correct baseline query. No assumption of independence
of the individual edits or uniform bound over other stores is used. -/
theorem achievable_iff (ok : Correct legal judge program) (allowed : source ∈ legal) (n : Nat) :
    (∃ q, Correct legal judge q ∧ (addresses source q).length ≤ n) ↔
      ∃ keys : Finset Key, Protects legal judge source keys ∧ keys.card ≤ n := by
  constructor
  · rintro ⟨q, correct, bound⟩
    exact ⟨_, reads_protect correct allowed, (List.toFinset_card_le _).trans bound⟩
  · rintro ⟨keys, enough, size⟩
    refine ⟨_, cached ok allowed enough, ?_⟩
    rw [(reuse_hit keys.toList (other := source) (fun _ _ => rfl)).2, Finset.length_toList]
    exact size

end Retained

end Mettapedia.Machines.ReadOnlyQuery.Inspection
