module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteJointObservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise

/-!
# Exact finite panels for an open stream space

One fixed scan of finite descriptions is optimal simultaneously at
every prefix length. Starting one position later keeps all these
guarantees and changes which reports can be asked together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Search

open JointObservation Set

def bits (n : ℕ) : Tape := n.testBit
def positive (n : ℕ) : Tape := bits (n+1)

/-- A common batch before the user chooses the test. -/
def sufficient (scan : ℕ → Tape) (d cuts : ℕ) :=
  ∀ x, ∃ i < cuts, depth d (scan i) = depth d x

theorem lower_bound {scan : ℕ → Tape} {d cuts : ℕ} (h : sufficient scan d cuts) :
    2^d ≤ cuts := by
  let f (i : Fin cuts) := depth d (scan i)
  have covers : Function.Surjective f := by
    intro w
    obtain ⟨i,lt,hit⟩ := h (splice w silent)
    exact ⟨⟨i,lt⟩,hit.trans (depth_splice ..)⟩
  simpa [Fintype.card_pi_const] using Fintype.card_le_of_surjective f covers

theorem table (d : ℕ) :
    Function.Bijective (fun i : Fin (2^d) => depth d (bits i.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  rcases lt_or_ge k d with before|after
  · exact depth_eq_depth_iff.mp h k before
  · have le : 2^d ≤ 2^k := Nat.pow_le_pow_right (by decide) after
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le le),
      Nat.testBit_eq_false_of_lt (j.isLt.trans_le le)]

theorem zero_first (d : ℕ) : sufficient bits d (2^d) := by
  intro x
  obtain ⟨i,eq⟩ := (table d).2 (depth d x)
  exact ⟨_,i.isLt,eq⟩

/-- Rotating the prefix of length 2^d preserves every depth-d pattern.
The zero pattern is now furnished by the bit at position d. -/
theorem one_first (d : ℕ) : sufficient positive d (2^d) := by
  intro x
  obtain ⟨i,lt,hit⟩ := zero_first d x
  cases i with
  | succ i => exact ⟨i,by omega,hit⟩
  | zero =>
    refine ⟨2^d - 1,by omega,Eq.trans ?_ hit⟩
    rw [positive,Nat.sub_add_cancel lt]
    exact depth_eq_depth_iff.mpr fun k hk => by
      simp [bits,ne_of_gt hk]

theorem complete_of_exact {scan : ℕ → Tape} (h : ∀ d, sufficient scan d (2^d)) :
    complete (range scan) := by
  intro n x
  obtain ⟨i,_,same⟩ := h n x
  exact ⟨scan i,mem_range_self _,same⟩

theorem attained : silent ∈ range bits :=
  ⟨0,funext fun i => Nat.zero_testBit i⟩

theorem omitted : silent ∉ range positive := by
  rintro ⟨i,h⟩
  have wrong : i + 1 = 0 := Nat.zero_of_testBit_eq_false fun j => congrFun h j
  omega

theorem contrast :
    let pair := fun x => (accepts false x,accepts true x)
    covers pair (range bits) ∧ ¬ covers pair (range positive) :=
  ⟨(include_silence (complete_of_exact zero_first)).mpr attained,
    fun h => omitted ((include_silence (complete_of_exact one_first)).mp h)⟩

/-- The scan need know only the reach of a finite observer. It need
not know the sequence of queries on any particular branch. -/
theorem obtain_reply {W : Type*} (d : DecisionTree W) {scan : ℕ → Tape}
    (h : sufficient scan d.reach (2^d.reach)) (x : Tape) :
    ∃ i < 2^d.reach, d.run (scan i) = d.run x := by
  obtain ⟨i,lt,hit⟩ := h x
  exact ⟨i,lt,d.run_eq_of_agree (depth_eq_depth_iff.mp hit)⟩

/-- A finite observation. No signal so far is not a verdict about
permanent silence. -/
def listen (start : ℕ) : ℕ → DecisionTree (Option ℕ)
  | 0 => .answer none
  | d+1 => .query start (listen (start+1) d) (.answer (some start))

theorem heard (x : Tape) (d start : ℕ) :
    match (listen start d).run x with
    | none => ∀ j, start ≤ j → j < start+d → x j = false
    | some i => start ≤ i ∧ i < start+d ∧ x i = true ∧
        ∀ j, start ≤ j → j < i → x j = false := by
  induction d generalizing start with
  | zero =>
    change ∀ j, start ≤ j → j < start+0 → x j = false
    intro j ge lt
    omega
  | succ d ih =>
    cases h : x start
    · simp only [listen,DecisionTree.run,h, Bool.cond_false]
      specialize ih (start+1)
      cases eq : (listen (start+1) d).run x <;> rw [eq] at ih
      · intro j ge lt
        by_cases e : j = start
        · exact e.symm ▸ h
        exact ih j (by omega) (by omega)
      · refine ⟨by omega,by omega,ih.2.2.1,?_⟩
        intro j ge lt
        by_cases e : j = start
        · exact e.symm ▸ h
        exact ih.2.2.2 j (by omega) lt
    · rw [listen,DecisionTree.run,h,Bool.cond_true,DecisionTree.run]
      exact ⟨le_rfl,by omega,h,fun _ l u => (Nat.not_lt_of_le l u).elim⟩

/-- A bound on the support is input evidence, not an observed timeout. -/
def Bounded (d : ℕ) := {x : Tape // ∀ j ≥ d, x j = false}

def reply {d : ℕ} (x : Bounded d) (odd : Bool) : Bool :=
  match (listen 0 d).run x.val with
  | none => true
  | some i => decide (i%2 = odd.toNat)

theorem correct {d : ℕ} (x : Bounded d) (b : Bool) :
    reply x b = accepts b x.val := by
  have h := heard x.val d 0
  apply Bool.eq_iff_iff.mpr
  rw [reply,accepts_iff]
  cases eq : (listen 0 d).run x.val <;> rw [eq] at h
  · have zero : x.val = silent := by
      funext i
      rcases lt_or_ge i d with before|after
      · exact h i (Nat.zero_le _) (by omega)
      exact x.property i after
    exact iff_of_true rfl (.inr zero)
  · rename_i i
    have fst : first i x.val := ⟨h.2.2.1,fun j late => h.2.2.2 j (Nat.zero_le _) late⟩
    refine ⟨fun q => .inl ⟨i,fst,of_decide_eq_true q⟩,?_⟩
    rintro (⟨j,p,side⟩|zero)
    · rw [unique_first fst p]
      exact decide_eq_true side
    · have eq := fst.1
      rw [zero] at eq
      contradiction

def code (n : ℕ) : Bounded (n.log2+1) :=
  ⟨bits n,fun _ le => Nat.testBit_eq_false_of_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) le))⟩

theorem quiet_prefix (x : Tape) (d : ℕ) :
    (listen 0 d).run x = none ↔ ∀ i < d, x i = false := by
  have facts := heard x d 0
  cases h : (listen 0 d).run x <;> rw [h] at facts
  · exact iff_of_true rfl (fun i lt => facts i (Nat.zero_le _) (by omega))
  · rename_i i
    exact iff_of_false (by simp) (fun silent =>
      Bool.false_ne_true ((silent i (by omega)).symm.trans facts.2.2.1))

theorem late_signal (d : ℕ) :
    (listen 0 d).run silent = none ∧ (listen 0 d).run (bits (2^d)) = none ∧
      (reply (code 0) false,reply (code 0) true) = (true,true) ∧
      (reply (code (2^d)) false,reply (code (2^d)) true) ≠ (true,true) := by
  refine ⟨(quiet_prefix ..).mpr (fun _ _ => rfl),
    (quiet_prefix ..).mpr (fun i lt => by simp [bits,ne_of_gt lt]),rfl,?_⟩
  rw [correct,correct,Ne,together]
  intro eq
  have bad : (2^d : ℕ) = 0 := Nat.zero_of_testBit_eq_false fun i => congrFun eq i
  exact (Nat.two_pow_pos _).ne' bad

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Search
