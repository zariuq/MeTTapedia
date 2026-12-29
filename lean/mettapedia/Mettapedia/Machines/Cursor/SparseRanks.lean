module

public import Mettapedia.Machines.Cursor.SampledPrefix

/-!
# From a live ordinal to a physical occurrence

An immutable interval plus sparse erasures represents a sequence. Its erasures
are kept by increasing physical address. Subtract the index of each erasure
from its address and the answers are weakly increasing. One binary search in
these shifted addresses suffices for random access, even if a run of erased
occurrences crosses the requested ordinal. No payload equality is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.SparseRanks

/-- Only indices below `count` are read. -/
structure Holes where
  size : Nat
  count : Nat
  slot : Nat → Nat
  ordered : ∀ i j, i < j → j < count → slot i < slot j
  bounded : ∀ i, i < count → slot i < size

def live (h : Holes) (x : Nat) : Prop :=
  x < h.size ∧ ∀ i, i < h.count → h.slot i ≠ x

def covers (h : Holes) (k i : Nat) : Prop := h.slot i ≤ k + i

instance (h : Holes) (k i : Nat) : Decidable (covers h k i) := by
  unfold covers
  infer_instance

theorem gaps (h : Holes) (i j : Nat) (le : i ≤ j) (bound : j < h.count) :
    h.slot i + j ≤ h.slot j + i := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases same : i = j+1
    · simp [same]
    have := ih (by omega) (by omega)
    have := h.ordered j (j+1) (by omega) bound
    omega

theorem initial (h : Holes) (k i j : Nat) (le : i ≤ j)
    (bound : j < h.count) (p : covers h k j) : covers h k i := by
  have := gaps h i j le bound
  unfold covers at *
  omega

/-- First index failing the shifted comparison. -/
def split (h : Holes) (k lo hi : Nat) : Nat :=
  SampledPrefix.boundary (covers h k) lo hi

theorem split_correct (h : Holes) (k lo hi : Nat) (a : lo ≤ hi) (b : hi ≤ h.count) :
    lo ≤ split h k lo hi ∧ split h k lo hi ≤ hi ∧
    ∀ i, lo ≤ i → i < hi → (i < split h k lo hi ↔ covers h k i) :=
  SampledPrefix.correct _ (initial h k) lo hi a b

def select (h : Holes) (k : Nat) : Nat := k + split h k 0 h.count

/-- The selected row is live. The returned split counts exactly the
erasures strictly before that row. -/
theorem select_correct (h : Holes) (k : Nat) (valid : k < h.size - h.count) :
    live h (select h k) ∧
    ∀ i, i < h.count → (h.slot i < select h k ↔ i < split h k 0 h.count) := by
  obtain ⟨_,upper,cut⟩ := split_correct h k 0 h.count (Nat.zero_le _) le_rfl
  unfold live select
  refine ⟨⟨by omega,?_⟩,?_⟩ <;> intro i hi <;>
    have hcut := cut i (Nat.zero_le _) hi <;> unfold covers at hcut <;> omega

/-- A rank consists of a physical address and the number of earlier
holes, independent of how that number was obtained. -/
def Rank (h : Holes) (x k : Nat) : Prop :=
  live h x ∧ ∃ n, n ≤ h.count ∧ x = k + n ∧
    ∀ i, i < h.count → (h.slot i < x ↔ i < n)

theorem rank_select (h : Holes) (k : Nat) (valid : k < h.size - h.count) :
    Rank h (select h k) k := by
  obtain ⟨ok,cut⟩ := select_correct h k valid
  exact ⟨ok, _, (split_correct h k 0 h.count (Nat.zero_le _) le_rfl).2.1, rfl, cut⟩

theorem select_rank (h : Holes) (x k : Nat) (rank : Rank h x k) :
    select h k = x := by
  obtain ⟨⟨_,liveAt⟩,n,hn,eq,cut⟩ := rank
  obtain ⟨_,upper,found⟩ := split_correct h k 0 h.count (Nat.zero_le _) le_rfl
  unfold select
  rcases Nat.lt_trichotomy n (split h k 0 h.count) with lt | same | gt
  · have ni : n < h.count := by omega
    have := (found n (Nat.zero_le _) ni).mp lt
    have := cut n ni
    have := liveAt n ni
    unfold covers at *
    omega
  · omega
  · let i := split h k 0 h.count
    have hi : i < h.count := by omega
    have hbefore := (cut i hi).mpr gt
    have hafter := (found i (Nat.zero_le _) hi).not.mp (Nat.lt_irrefl _)
    have step := gaps h i (n-1) (by omega) (by omega)
    have := (cut (n-1) (by omega)).mpr (by omega)
    unfold covers at hafter
    omega

/-- The survivor at a physical row has a well-defined ordinal.
This uses only the ordered holes, not the contents of any record. -/
theorem ordinal (h : Holes) (x : Nat) (ok : live h x) :
    ∃ k < h.size - h.count, Rank h x k := by
  obtain ⟨hb,ha⟩ := ok
  have cut : ∀ n ≤ h.count, ∃ m ≤ n, ∀ i, i < n → (h.slot i < x ↔ i < m) := by
    intro n within
    induction n with
    | zero => exact ⟨0,le_rfl,fun _ e => by omega⟩
    | succ n ih =>
      by_cases last : h.slot n < x
      · refine ⟨n+1,le_rfl,?_⟩
        intro i ii
        refine iff_of_true ?_ ii
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ii) with rfl | lt
        · exact last
        · exact lt_trans (h.ordered i n lt within) last
      · obtain ⟨m,hm,part⟩ := ih (by omega)
        refine ⟨m,by omega,?_⟩
        intro i ii
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ii) with rfl | lt
        · omega
        · exact part i lt
  obtain ⟨n,hn,part⟩ := cut h.count le_rfl
  have before : n ≤ x := by
    by_cases zero : n = 0
    · omega
    have := (part (n-1) (by omega)).mpr (by omega)
    have := gaps h 0 (n-1) (Nat.zero_le _) (by omega)
    omega
  have after : x + h.count < h.size + n := by
    by_cases last : n = h.count
    · omega
    have := part n (by omega)
    have := ha n (by omega)
    have := gaps h n (h.count-1) (by omega) (by omega)
    have := h.bounded (h.count-1) (by omega)
    omega
  exact ⟨x-n, by omega, ⟨hb,ha⟩, n,hn,by omega,part⟩

theorem select_strict (h : Holes) (k l : Nat) (lt : k < l) :
    select h k < select h l := by
  obtain ⟨_,upper,first⟩ := split_correct h k 0 h.count (Nat.zero_le _) le_rfl
  obtain ⟨_,_,second⟩ := split_correct h l 0 h.count (Nat.zero_le _) le_rfl
  unfold select
  by_contra bad
  let i := split h l 0 h.count
  have ii : i < split h k 0 h.count := by omega
  have p := (first i (Nat.zero_le _) (by omega)).mp ii
  have q := (second i (Nat.zero_le _) (by omega)).not.mp (Nat.lt_irrefl _)
  unfold covers at p q
  omega

/-- The single search enumerates exactly the retained physical positions,
in their original order, also when several consecutive positions disappear. -/
theorem live_iff (h : Holes) (x : Nat) :
    live h x ↔ ∃ k < h.size - h.count, select h k = x := by
  constructor
  · intro hx
    obtain ⟨k,valid,rank⟩ := ordinal h x hx
    exact ⟨k,valid,select_rank h x k rank⟩
  · rintro ⟨k,valid,rfl⟩
    exact (select_correct h k valid).1

section Controls

private def interval : Holes :=
  ⟨9,4,fun i => if i < 3 then i+2 else 7,
    by intro i j ij b; split_ifs <;> omega,
    by intro i hi; split <;> omega⟩

example : select interval 2 = 5 := by
  apply select_rank
  unfold Rank live interval
  refine ⟨⟨by decide,?_⟩,3,by decide,by decide,?_⟩ <;>
    intro i hi <;> dsimp at * <;> split <;> omega
example : ¬live interval 4 := by
  intro l
  exact l.2 2 (by decide) rfl

end Controls

end Mettapedia.Machines.Cursor.SparseRanks
