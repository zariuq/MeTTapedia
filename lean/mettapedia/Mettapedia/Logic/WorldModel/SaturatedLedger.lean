module

public import Mettapedia.Logic.WorldModel.QuestionLedger
public import Mathlib.Data.Multiset.Dedup
public import Mathlib.Data.Multiset.UnionInter

/-!
# Bounded copies with a decreasing right to withdraw

Store at most B+1 copies of each key. An addition can saturate;
one withdrawal spends one unit of the future budget. The observer
may still inspect support after spending the last unit. Equality of
counts capped at the *remaining* budget plus one is the invariant,
not stability of the original cap under removal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.SaturatedLedger

open QuestionLedger
variable {S : Type*} [DecidableEq S]

def clip (B : ℕ) (L : Multiset S) := L ∩ (B+1) • L.dedup

theorem count_clip (B : ℕ) (L : Multiset S) (x : S) :
    (clip B L).count x = capped B L x := by
  have copies (k : ℕ) : (k • L.dedup).count x = k * L.dedup.count x := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,Multiset.count_add,ih,Nat.succ_mul]
  rw [clip,Multiset.count_inter,copies,Multiset.count_dedup,capped]
  split
  · simp
  rename_i h
  simp [Multiset.count_eq_zero_of_notMem h]

def Fits (B : ℕ) (L : Multiset S) := ∀ p, L.count p ≤ B + 1

/-- A fixed capacity B+1 is not the same as the number b of
    withdrawals still to come. -/
structure Tracks (B b : ℕ) (L small : Multiset S) : Prop where
  budget : b ≤ B
  fits : Fits B small
  equal : capped b L = capped b small

variable {B b k : ℕ} {L small : Multiset S}

theorem init (B : ℕ) (L : Multiset S) : Tracks B B L (clip B L) := by
  refine ⟨le_rfl,fun x => ?_,?_⟩
  · rw [count_clip,capped]
    omega
  funext x
  rw [capped,capped,count_clip,capped]
  omega

theorem Tracks.restrict (h : Tracks B b L small) (le : k ≤ b) : Tracks B k L small := by
  refine ⟨le.trans h.budget,h.fits,?_⟩
  funext x
  have eq := congrFun h.equal x
  simp only [capped] at *
  omega

theorem Tracks.mem (h : Tracks B b L small) (x : S) : x ∈ L ↔ x ∈ small := by
  have eq := congrFun h.equal x
  rw [← Multiset.count_pos,← Multiset.count_pos]
  simp only [capped] at eq
  omega

/-- Only the addressed counter needs inspecting on a single addition. -/
def insert (B : ℕ) (x : S) (L : Multiset S) :=
  if L.count x < B+1 then L + {x} else L

theorem Tracks.add (h : Tracks B b L small) (x : S) :
    Tracks B b (L + {x}) (insert B x small) := by
  have hb := h.budget
  refine ⟨hb,?_,?_⟩
  · intro p
    have le := h.fits p
    unfold insert
    split
    · by_cases eq : p = x
      · subst p
        rw [Multiset.count_add,Multiset.count_singleton_self]
        omega
      simpa [eq] using le
    exact le
  funext p
  have eq := congrFun h.equal p
  by_cases same : p = x
  · subst p
    unfold insert
    split <;> simp only [capped,Multiset.count_add,Multiset.count_singleton_self] at eq ⊢ <;> omega
  unfold insert
  split <;> simpa [capped,same] using eq

theorem Tracks.withdraw (h : Tracks B b L small) (x : S) (positive : 0 < b) :
    Tracks B (b-1) (L.erase x) (small.erase x) := by
  refine ⟨Nat.le_trans (Nat.sub_le _ _) h.budget,?_,?_⟩
  · intro p
    exact le_trans (Multiset.count_le_of_le p (Multiset.erase_le x _)) (h.fits p)
  simpa only [LedgerWithdrawal.run,LedgerWithdrawal.Edit.apply,
    LedgerWithdrawal.withdrawals] using
    capped_run [.withdraw x] h.equal (show 1 ≤ b from positive)

theorem clip_eq_iff (b : ℕ) (x y : Multiset S) :
    clip b x = clip b y ↔ capped b x = capped b y := by
  rw [Multiset.ext]
  simp only [count_clip,funext_iff]

/-- Can the existing ledger answer **every** newly allowed observation
    without consulting a finer source? Only counters at the old ceiling
    can need such a source. -/
theorem promotion (B k : ℕ) (L : Multiset S) :
    (∀ y, clip B L = clip B y → clip k L = clip k y) ↔
      k ≤ B ∨ ∀ p, L.count p ≤ B := by
  constructor
  · intro stable
    by_cases small : k ≤ B
    · exact .inl small
    right
    intro p
    by_contra tooMany
    let x := clip B L
    have old : clip B L = clip B x := (clip_eq_iff ..).mpr (init B L).equal
    have one : clip B L = clip B (x + {p}) := by
      rw [old,clip_eq_iff]
      funext a
      by_cases eq : a = p
      · subst a
        simp only [capped,x,Multiset.count_add,Multiset.count_singleton_self,count_clip]
        omega
      simp [capped,eq]
    have bad := congrArg (Multiset.count p) ((stable x old).symm.trans (stable _ one))
    simp only [count_clip,capped,Multiset.count_add,Multiset.count_singleton_self,x] at bad
    omega
  intro valid y old
  rw [clip_eq_iff] at old ⊢
  funext p
  have eq := congrFun old p
  simp only [capped] at eq ⊢
  rcases valid with le | slack
  · omega
  have hp := slack p
  omega

theorem residual_distinction (x : S) :
    Tracks 2 1 (Multiset.replicate 8 x) (Multiset.replicate 2 x) ∧
    ¬ Tracks 2 2 (Multiset.replicate 8 x) (Multiset.replicate 2 x) := by
  constructor
  · refine ⟨by decide,?_,?_⟩
    · intro p
      rw [Multiset.count_replicate]
      split <;> decide
    funext p
    rw [capped,capped,Multiset.count_replicate,Multiset.count_replicate]
    split <;> decide
  intro bad
  have eq := congrFun bad.equal x
  simp [capped] at eq

end Mettapedia.Logic.WorldModel.SaturatedLedger
