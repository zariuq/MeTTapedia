module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundTables
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Resource bounds for an order-independent round

Each action has a lower guard and a signed increment, both constant on
states. Different resources can have different worst prefixes. Returns
can cover future expenses in *some* orders; to certify every order it is
necessary to consider each expense before any of the other returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Resources

variable {K : Type}

structure Action (K : Type) where
  need : K → ℤ
  change : K → ℤ

variable (op : ℕ → Action K) (s : K → ℤ) (b : Finset ℕ)

def total (prior : Finset ℕ) (k : K) := s k + ∑ j ∈ prior, (op j).change k

def drain (i : ℕ) (k : K) :=
  (b.erase i).filter fun j => (op j).change k < 0

def Covers : Prop :=
  ∀ i ∈ b, ∀ k, (op i).need k ≤ total op s (drain op b i k) k

/-- This lower bound is attained by taking just the other net consumers. -/
theorem lowest (i : ℕ) (k : K) (prior : Finset ℕ) (sub : prior ⊆ b) (fresh : i ∉ prior) :
    total op s (drain op b i k) k ≤ total op s prior k := by
  apply Int.add_le_add_left
  let common := prior ∩ drain op b i k
  refine le_trans (b := ∑ j ∈ common, (op j).change k) ?_ ?_
  · apply Finset.sum_le_sum_of_subset_of_nonpos Finset.inter_subset_right
    intro j inDrain _
    exact (Finset.mem_filter.mp inDrain).2.le
  · apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    intro j current outside
    by_contra shortage
    have ne : j ≠ i := fun same => fresh (same ▸ current)
    exact outside (Finset.mem_inter.mpr ⟨current, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨ne, sub current⟩, lt_of_not_ge shortage⟩⟩)

variable [Fintype K]

def fire (s : K → ℤ) (i : ℕ) : Option (K → ℤ) :=
  if ∀ k, (op i).need k ≤ s k then some (fun k => s k + (op i).change k) else none

theorem sufficient (enough : Covers op s b) : Agrees (fire op) s b (total op s) := by
  refine ⟨by funext; simp [total], ?_⟩
  intro members sub i live
  obtain ⟨inside, new⟩ := Finset.mem_sdiff.mp live
  rw [fire, ite_eq_left (fun k => (enough i inside k).trans (lowest op s b i k members sub new))]
  congr 1
  funext k
  simp only [total, Finset.sum_insert new]
  omega

theorem balance {table : Finset ℕ → K → ℤ} (ok : Agrees (fire op) s b table)
    {members : Finset ℕ} (subset : members ⊆ b) :
    table members = total op s members := by
  induction members using Finset.induction_on with
  | empty => rw [ok.1]; funext; simp [total]
  | @insert i xs fresh ih =>
    obtain ⟨inside, sub⟩ := Finset.insert_subset_iff.mp subset
    have e := ok.2 xs sub i (Finset.mem_sdiff.mpr ⟨inside, fresh⟩)
    rw [fire, ih sub] at e
    split at e
    · rw [← Option.some.inj e]
      funext k
      simp only [total, Finset.sum_insert fresh]
      omega
    · contradiction

theorem necessary {table : Finset ℕ → K → ℤ} (ok : Agrees (fire op) s b table) :
    Covers op s b := by
  intro i inside k
  let chosen := drain op b i k
  have sub : chosen ⊆ b := fun _ h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
  have fresh : i ∉ chosen := fun h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have edge := ok.2 chosen sub i (Finset.mem_sdiff.mpr ⟨inside, fresh⟩)
  rw [fire, balance op s b ok sub] at edge
  split at edge
  · rename_i live
    exact live k
  · contradiction

theorem covers_iff [DecidableEq K] :
    Covers op s b ↔ check (fire op) s b = true := by
  rw [← admits_iff]
  exact ⟨fun h => ⟨_, sufficient op s b h⟩, fun ⟨_, h⟩ => necessary op s b h⟩

/-- Only one sum per resource is needed. The tested member cannot
itself be in its prefix; add its own debit back. -/
def worst (k : K) := ∑ j ∈ b, min ((op j).change k) 0

omit [Fintype K] in
theorem one_sum (i : ℕ) (member : i ∈ b) (k : K) :
    total op s (drain op b i k) k + min ((op i).change k) 0 = s k + worst op b k := by
  unfold total worst drain
  rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ member, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split <;> omega

def packet (take make : ℕ → K → ℕ) (i : ℕ) : Action K :=
  ⟨fun k => take i k, fun k => (make i k : ℤ) - take i k⟩

def net (take make : ℕ → K → ℕ) (b : Finset ℕ) (k : K) :=
  ∑ j ∈ b, ((take j k : ℤ) - make j k).toNat

omit [Fintype K] in
theorem debit (take make : ℕ → K → ℕ) (k : K) :
    worst (packet take make) b k = -(net take make b k : ℤ) := by
  unfold worst net
  rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [packet]
  omega

theorem packet_iff [DecidableEq K] (take make : ℕ → K → ℕ) (initial : K → ℕ) :
    check (fire (packet take make)) (fun k => initial k) b = true ↔
      ∀ i ∈ b, ∀ k, net take make b k + min (take i k) (make i k) ≤ initial k := by
  rw [← covers_iff]
  unfold Covers
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun k => ?_
  have h := one_sum (packet take make) (fun k => initial k) b i hi k
  rw [debit] at h
  change _ ≤ total (packet take make) _ _ _ ↔ _
  dsimp only [packet] at h ⊢
  omega

/-- Ten reuses of a token need one token, not ten. Net change alone
would incorrectly allow a start with no token at all. -/
theorem reusable :
    let act := packet (fun _ (_ : Bool) => 1) (fun _ _ => 1)
    check (fire act) (fun _ => 1) (Finset.range 10) = true ∧
    check (fire act) (fun _ => 0) (Finset.range 10) ≠ true := by
  let takes := fun (_ : ℕ) (_ : Bool) => 1
  constructor
  · apply (packet_iff (Finset.range 10) takes takes (fun _ => 1)).mpr
    simp [net, takes]
  · intro h
    have low := (packet_iff (Finset.range 10) takes takes (fun _ => 0)).mp h 0 (by decide) true
    simp [net, takes] at low

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Resources
