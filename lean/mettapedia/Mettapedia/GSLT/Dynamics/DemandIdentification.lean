module

public import Mettapedia.GSLT.Dynamics.DemandAgreement
public import Mathlib.Data.Nat.Sqrt

/-!
# Recovering an unknown producer from two uses

The observer sees a bag of pairs, but need not know which of two
policies produced it. A bit depending only on the producer size
suffices to recover the bag. The bit need not be cheap to compute.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification

open DemandAgreement Multiset

variable {α : Type}

theorem shared_injective : Function.Injective (sharedPair (α := α)) := by
  intro b c same
  simp only [sharedPair, bind_singleton] at same
  exact map_injective (fun _ _ h => (Prod.mk.inj h).1) same

theorem count_pair [DecidableEq α] (b c : Multiset α) (x y : α) :
    count (x,y) (b.bind fun i => c.bind fun j => {(i,j)}) = b.count x * c.count y := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons i b ih =>
    rw [cons_bind, count_add, ih, count_cons, Nat.add_mul, Nat.add_comm _ (count x b * count y c)]
    congr 1
    rw [bind_singleton]
    split <;> rename_i eq
    · subst i
      rw [Nat.one_mul]
      exact count_map_eq_count' (Prod.mk x) c (Prod.mk_right_injective x) y
    · rw [Nat.zero_mul, count_eq_zero]
      rintro mem
      obtain ⟨_,_,p⟩ := mem_map.mp mem
      exact eq (Prod.mk.inj p).1.symm

theorem resampled_injective : Function.Injective (resampledPair (α := α)) := by
  classical
  intro b c same
  refine Multiset.ext.mpr fun x => Nat.mul_self_inj.mp ?_
  rw [← count_pair, ← count_pair]
  exact congrArg (count (x,x)) same

theorem monochrome (x : α) (n : ℕ) :
    sharedPair (replicate (n * n) x) = resampledPair (replicate n x) := by
  rw [sharedPair, bind_singleton, map_replicate]
  symm
  refine eq_replicate.mpr ⟨by rw [card_resampledPair, card_replicate],?_⟩
  intro p h
  obtain ⟨a,ha,rest⟩ := mem_bind.mp h
  obtain ⟨b,hb,out⟩ := mem_bind.mp rest
  rw [mem_singleton.mp out, (mem_replicate.mp ha).2, (mem_replicate.mp hb).2]

theorem overlap (b c : Multiset α) :
    sharedPair b = resampledPair c ↔
      (b = 0 ∧ c = 0) ∨ ∃ x n, 0 < n ∧ b = replicate (n * n) x ∧ c = replicate n x := by
  constructor
  · intro same
    by_cases empty : c = 0
    · left
      subst c
      exact ⟨shared_injective (same.trans (by simp [resampledPair, sharedPair])),rfl⟩
    obtain ⟨x,hx⟩ := exists_mem_of_ne_zero empty
    have constant : c = replicate c.card x := by
      refine eq_replicate_card.mpr fun y hy => ?_
      have pair : (x,y) ∈ sharedPair b := by
        rw [same]
        exact mem_bind.mpr ⟨x,hx,mem_bind.mpr ⟨y,hy,mem_singleton_self _⟩⟩
      obtain ⟨z,_,e⟩ := mem_bind.mp pair
      obtain ⟨left,right⟩ := Prod.mk.inj (mem_singleton.mp e)
      exact right.trans left.symm
    right
    refine ⟨x,c.card,card_pos.mpr empty,shared_injective ?_,constant⟩
    rw [same, monochrome]
    exact congrArg resampledPair constant
  · rintro (⟨rfl,rfl⟩|⟨x,n,_,rfl,rfl⟩)
    · simp [sharedPair,resampledPair]
    · exact monochrome x n

/-- The policy is hidden. Recover the producer, not necessarily
the policy (the latter cannot be inferred on a singleton). -/
def IdentifiesOn {T : Type*} (P : Multiset α → Prop) (extra : Multiset α → T) : Prop :=
  ∀ b c, P b → P c → extra b = extra c →
    ∀ result, (result = sharedPair b ∨ result = resampledPair b) →
      (result = sharedPair c ∨ result = resampledPair c) → b = c

theorem identifiesOn_iff {T : Type*} (P : Multiset α → Prop) (extra : Multiset α → T) :
    IdentifiesOn P extra ↔
      ∀ x n, 1 < n → P (replicate (n * n) x) → P (replicate n x) →
        extra (replicate (n * n) x) ≠ extra (replicate n x) := by
  constructor
  · intro test x n more large small same
    have eq := test _ _ large small same _ (.inl rfl) (.inr (monochrome x n))
    have less : n < n * n := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left more (by omega : 0 < n)
    have bad := congrArg card eq
    rw [card_replicate, card_replicate] at bad
    exact less.ne bad.symm
  · intro separates
    have cross (b c : Multiset α) (pb : P b) (pc : P c)
        (h : extra b = extra c) (same : sharedPair b = resampledPair c) :
        b = c := by
      rcases (overlap b c).mp same with ⟨rfl,rfl⟩|⟨x,n,pos,rfl,rfl⟩
      · rfl
      by_cases many : 1 < n
      · exact (separates x n many pb pc h).elim
      have : n = 1 := by omega
      rw [this]
    rintro b c pb pc agree result (rfl|rfl) (eq|eq)
    · exact shared_injective eq
    · exact cross _ _ pb pc agree eq
    · exact (cross _ _ pc pb agree.symm eq.symm).symm
    · exact resampled_injective eq

def Identifies {T : Type*} (extra : Multiset α → T) : Prop :=
  IdentifiesOn (· ∈ Set.univ) extra

theorem identifies_iff {T : Type*} (extra : Multiset α → T) :
    Identifies extra ↔
      ∀ x n, 1 < n → extra (replicate (n * n) x) ≠ extra (replicate n x) := by
  simp only [Identifies,identifiesOn_iff,Set.mem_univ,forall_const]

/-- Recursion on the square root, without testing for a perfect square. -/
def bit (n : ℕ) : Bool :=
  if _h : 1 < n then !(bit n.sqrt) else false
termination_by n
decreasing_by exact Nat.sqrt_lt_self _h

theorem flip (n : ℕ) (more : 1 < n) :
    bit (n * n) = !bit n := by
  have large := Nat.lt_of_lt_of_le more (Nat.le_mul_self n)
  rw [bit, dite_eq_left large,Nat.sqrt_eq]

theorem one_bit :
    Identifies (fun b : Multiset α => bit b.card) := by
  rw [identifies_iff]
  intro x n many
  rw [card_replicate, card_replicate, flip n many]
  cases bit n <;> decide

theorem lower_bound {T : Type*} (extra : Multiset α → T) (ok : Identifies extra) (x : α) :
    ∃ a b : T, a ≠ b :=
  ⟨_,_,(identifies_iff extra).mp ok x 2 (by decide)⟩

theorem constant_fails (x : α) :
    ¬ Identifies (fun _ : Multiset α => false) := by
  intro h
  exact (identifies_iff _).mp h x 2 (by decide) rfl

theorem sample :
    [bit 2,bit 4,bit 16,bit 256] = [true,false,true,false] ∧
      sharedPair (replicate 4 true) = resampledPair (replicate 2 true) :=
  ⟨by decide +kernel,monochrome true 2⟩

end Mettapedia.GSLT.Dynamics.DemandIdentification
