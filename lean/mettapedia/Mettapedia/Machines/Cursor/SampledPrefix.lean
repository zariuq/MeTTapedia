module

public import Mettapedia.Machines.SpaceFileRuns

/-!
# Sparse positions in an ordered stream

The same partition search works over shifted erasure indices and over
the keys sampled from a sorted store. The samples let an ordered cursor
recover global ordinals from prefix queries without a directory entry for
every record. Physical rank is important when an equal value occurs in
several stores or a later publication reuses a spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.SampledPrefix

/-- An initial segment of the domain on which access is defined. -/
def Initial (test : Nat → Prop) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → test j → test i

variable (p : Nat → Prop) [DecidablePred p]

/-- First index failing the comparison. -/
def boundary (lo hi : Nat) : Nat :=
  if lo < hi then
    let m := lo + (hi - lo) / 2
    if p m then boundary (m+1) hi else boundary lo m
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem correct {n : Nat} (ordered : Initial p n)
    (lo hi : Nat) (a : lo ≤ hi) (b : hi ≤ n) :
    lo ≤ boundary p lo hi ∧ boundary p lo hi ≤ hi ∧
    ∀ i, lo ≤ i → i < hi → (i < boundary p lo hi ↔ p i) := by
  rw [boundary]
  dsimp only
  split_ifs with go left
  · let m := lo + (hi - lo) / 2
    have low : lo ≤ m := by unfold m; omega
    have high : m < hi := by unfold m; omega
    obtain ⟨hl,hu,rest⟩ := correct ordered (m+1) hi high b
    refine ⟨le_trans (Nat.le_succ_of_le low) hl,hu,?_⟩
    intro i _ iu
    by_cases ii : i ≤ m
    · exact iff_of_true (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ii) hl)
        (ordered i m ii (by omega) left)
    · exact rest i (by omega) iu
  · let m := lo + (hi - lo) / 2
    have low : lo ≤ m := by unfold m; omega
    have high : m < hi := by unfold m; omega
    obtain ⟨hl,hu,rest⟩ := correct ordered lo m low (by omega)
    refine ⟨hl,le_trans hu (Nat.le_of_lt high),?_⟩
    intro i il iu
    by_cases ii : i < m
    · exact rest i il ii
    · exact iff_of_false (Nat.not_lt.mpr (le_trans hu (Nat.le_of_not_gt ii)))
        fun ok => left (ordered m i (by omega) (by omega) ok)
  · exact ⟨le_rfl, a, fun i il iu => by omega⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- The ceiling of `n / w`. There is no sample of an empty file. -/
def blocks (n w : Nat) : Nat := if n = 0 then 0 else (n-1) / w + 1

theorem sample_in_bounds {n w j : Nat} (hw : 0 < w) :
    j < blocks n w ↔ j * w < n := by
  by_cases hn : n = 0
  · simp [hn,blocks]
  simp only [blocks, hn, ↓reduceIte, Nat.lt_succ_iff]
  rw [Nat.le_div_iff_mul_le hw]
  omega

def samples (n w : Nat) : Nat :=
  boundary (fun i => p (i*w)) 0 (blocks n w)

/-- The last passing sample, or the start if none passed. -/
def start (n w : Nat) : Nat := (samples p n w - 1) * w

theorem bracket {n w : Nat} (ordered : Initial p n) (hw : 0 < w) :
    start p n w ≤ boundary p 0 n ∧ boundary p 0 n ≤ start p n w + w := by
  have sampled : Initial (fun i => p (i*w)) (blocks n w) :=
    fun i j le within hj => ordered _ _ (Nat.mul_le_mul_right w le)
      ((sample_in_bounds hw).mp within) hj
  let k := samples p n w
  have inSamples : k ≤ blocks n w :=
    (correct _ sampled 0 _ (Nat.zero_le _) le_rfl).2.1
  have classify : ∀ i, i < blocks n w → (i < k ↔ p (i*w)) :=
    fun i hi => (correct _ sampled 0 _ (Nat.zero_le _) le_rfl).2.2 i (Nat.zero_le _) hi
  obtain ⟨_,last,full⟩ := correct _ ordered 0 _ (Nat.zero_le _) le_rfl
  change (k - 1) * w ≤ _ ∧ _ ≤ (k - 1) * w + w
  constructor
  · by_cases z : k = 0
    · simp [z]
    have prev : k-1 < blocks n w := by omega
    have below := (classify _ prev).mp (by omega)
    exact Nat.le_of_lt ((full _ (Nat.zero_le _) ((sample_in_bounds hw).mp prev)).mpr below)
  · have limit : boundary p 0 n ≤ k*w := by
      by_cases endFile : k*w < n
      · have falseAt := (classify _ ((sample_in_bounds hw).mpr endFile)).not.mp (Nat.lt_irrefl _)
        exact Nat.le_of_not_gt fun h => falseAt ((full _ (Nat.zero_le _) endFile).mp h)
      · omega
    rw [← Nat.succ_mul]
    exact le_trans limit (Nat.mul_le_mul_right w (by omega))

/-- The skipped window is counted by a forward scan of at most one block. -/
def scan (i : Nat) : Nat → Nat
  | 0 => i
  | fuel+1 => if p i then scan (i+1) fuel else i

theorem scan_correct {n : Nat} (ordered : Initial p n) (i fuel : Nat)
    (low : i ≤ boundary p 0 n) (high : boundary p 0 n ≤ i + fuel)
    (bounded : i + fuel ≤ n) : scan p i fuel = boundary p 0 n := by
  induction fuel generalizing i with
  | zero => rw [scan]; omega
  | succ f ih =>
    have eq := (correct p ordered 0 n (Nat.zero_le _) le_rfl).2.2 i (Nat.zero_le _) (by omega)
    rw [scan]
    split
    · rename_i pass
      have := eq.mpr pass
      apply ih <;> omega
    · rename_i miss
      have := eq.not.mpr miss
      omega

theorem one_block {n w : Nat} (ordered : Initial p n) (hw : 0 < w) :
    scan p (start p n w) (min w (n - start p n w)) = boundary p 0 n := by
  obtain ⟨low, high⟩ := bracket p ordered hw
  have endFile := (correct p ordered 0 n (Nat.zero_le _) le_rfl).2.1
  apply scan_correct p ordered <;> omega

/-- A byte-prefix lower bound on an ordered stream is such a search. -/
theorem lexical (keys : Nat → List Nat) (n : Nat)
    (ordered : ∀ i j, i ≤ j → j < n → SpaceFileRuns.lexLE (keys i) (keys j) = true)
    (query : List Nat) :
    Initial (fun i => SpaceFileRuns.lexLT (keys i) query = true) n := by
  intro i j ij endJ below
  simp only [SpaceFileRuns.lexLT, Bool.not_eq_true'] at *
  apply Bool.eq_false_iff.mpr
  intro above
  have := SpaceFileRuns.lexLE_trans _ _ _ above (ordered i j ij endJ)
  simp [below] at this

/-- The window consists exactly of the ranks between the two computed
boundaries. It can be counted without enumerating its rows. -/
theorem window {n w : Nat} {q : Nat → Prop} [DecidablePred q]
    (low : Initial p n) (high : Initial q n) (hw : 0 < w)
    (i : Nat) (hi : i < n) :
    (scan p (start p n w) (min w (n - start p n w)) ≤ i ∧
     i < scan q (start q n w) (min w (n - start q n w))) ↔ (¬p i ∧ q i) := by
  rw [one_block p low hw, one_block q high hw, ← Nat.not_lt,
      (correct p low 0 n (Nat.zero_le n) le_rfl).2.2 i (Nat.zero_le _) hi,
      (correct q high 0 n (Nat.zero_le n) le_rfl).2.2 i (Nat.zero_le _) hi]

theorem within_block (w i : Nat) (hw : 0 < w) :
    i / w * w + i % w = i ∧ i % w < w := by
  exact ⟨by rw [Nat.mul_comm, Nat.div_add_mod], Nat.mod_lt _ hw⟩

/-- A position is not a rank if the input is not ordered. -/
example : ¬Initial (fun i => [4,1,7][i]?.getD 0 < 3) 3 := by
  intro ordered
  have bad := ordered 0 1 (by decide) (by decide) (by decide)
  exact (by decide : ¬([4,1,7][0]?.getD 0 < 3)) bad

end Mettapedia.Machines.Cursor.SampledPrefix
