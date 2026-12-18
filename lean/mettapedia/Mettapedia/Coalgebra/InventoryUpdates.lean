module

public import Mettapedia.Coalgebra.WithdrawalMachine
public import Mathlib.Data.Multiset.AddSub

/-!
# Recovering the meaning of insertion from withdrawal experiments

A new copy must be present. Withdrawing one copy immediately afterwards
must restore the old state as observed by every withdrawal experiment.
These two requirements are necessary and sufficient for insertion to
act by adding one on the observable counts, including inexhaustible keys.
They imply restoration for experiments with mixed inputs too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.InventoryUpdates

open WithdrawalMachine ExhaustibleStream

variable {W I : Type*} [DecidableEq I] (has : W → I → Bool)
  (take put : I → W → W)

def visible := ∀ x i, has (put i x) i = true

def undo := ∀ x i w j, has (after take w (take i (put i x))) j = has (after take w x) j

def inc (i : I) (z : I → ℕ∞) := Function.update z i (z i + 1)

theorem sub_add {n : ℕ∞} (nz : test n 0 = true) : n - 1 + 1 = n := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [test_nat,decide_eq_true_iff] at nz
    change (↑k : ℕ∞) - (↑(1 : ℕ) : ℕ∞) + (↑(1 : ℕ) : ℕ∞) = _
    rw [← ENat.natCast_sub,← ENat.natCast_add,Nat.sub_add_cancel nz]

theorem pay_inc (i : I) (z : I → ℕ∞) : pay i (inc i z) = z := by
  funext j
  by_cases same : j = i
  · subst j
    simp only [pay,inc,Function.update_self]
    generalize z i = n
    induction n using ENat.recTopCoe with
    | top => simp
    | coe k =>
      change (↑k : ℕ∞) + (↑(1 : ℕ) : ℕ∞) - (↑(1 : ℕ) : ℕ∞) = _
      rw [← ENat.natCast_add,← ENat.natCast_sub,Nat.add_sub_cancel]
  simp [pay,inc,same]

theorem present_inc (i : I) (z : I → ℕ∞) :
    test (inc i z i) 0 = true := by
  simp only [inc,Function.update_self]
  generalize z i = n
  induction n using ENat.recTopCoe with
  | top => exact test_top _
  | coe k =>
    change test ((↑k : ℕ∞) + (↑(1 : ℕ) : ℕ∞)) 0 = true
    rw [← ENat.natCast_add,test_nat,decide_eq_true_iff]
    omega

variable {has take} {f : W → I → ℕ∞}

theorem insert_iff (counts : represents has take f) :
    (∀ i x, f (put i x) = inc i (f x)) ↔ visible has put ∧ undo has take put := by
  constructor
  · intro add
    constructor
    · intro x i
      rw [← counts.1,add,present_inc]
    intro x i
    apply (future_iff has take counts _ _).mp
    rw [counts.2,add,pay_inc]
  rintro ⟨appears,restored⟩ i x
  have eq := (future_iff has take counts _ _).mpr (restored x i)
  rw [counts.2] at eq
  have yes : test (f (put i x) i) 0 = true := (counts.1 _ _).trans (appears x i)
  rw [← eq]
  funext j
  by_cases same : j = i
  · subst j
    simp only [inc,pay,Function.update_self,sub_add yes]
  simp [inc,pay,same]

inductive Command (I : Type*) where
  | deposit (i : I)
  | withdraw (i : I)

def run (take put : I → W → W) : List (Command I) → W → W
  | [], s => s
  | .deposit i :: rest, s => run take put rest (put i s)
  | .withdraw i :: rest, s => run take put rest (take i s)

theorem mixed (h : represents has take f) (good : visible has put) (law : undo has take put)
    (commands : List (Command I)) (x : W) :
    f (run take put commands x) = run pay inc commands (f x) := by
  induction commands generalizing x with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | deposit i => rw [run,run,ih,(insert_iff put h).mpr ⟨good,law⟩]
    | withdraw i => rw [run,run,ih,h.2]

theorem mixed_undo (h : represents has take f) (good : visible has put)
    (law : undo has take put) (commands : List (Command I)) (x : W) (i j : I) :
    has (run take put commands (take i (put i x))) j = has (run take put commands x) j := by
  have eq := (future_iff has take h _ _).mpr (law x i)
  rw [← h.1,← h.1,mixed put h good law,mixed put h good law,eq]

theorem final :
    (∃! f, represents has take f ∧ ∀ i x, f (put i x) = inc i (f x)) ↔
      durable has take ∧ independent has take ∧ visible has put ∧ undo has take put := by
  constructor
  · rintro ⟨f,⟨h,add⟩,_⟩
    exact ⟨(necessary h).1,(necessary h).2,(insert_iff _ h).mp add⟩
  rintro ⟨d,l,v,u⟩
  obtain ⟨f,h,unique⟩ := (WithdrawalMachine.final_iff has take).mpr ⟨d,l⟩
  exact ⟨f,⟨h,(insert_iff put h).mpr ⟨v,u⟩⟩,fun g valid => unique g valid.1⟩

namespace Controls

/- A set can guarantee presence without restoring a previously
    present entry. A conditional insertion can restore a stock
    without guaranteeing presence. -/
variable (I : Type) [DecidableEq I]

def seen (s : Multiset I) (i : I) := decide (i ∈ s)
def remove (i : I) (s : Multiset I) := s.erase i
def append (i : I) (s : Multiset I) := i ::ₘ s

theorem finite_counts : represents (seen I) (remove I)
    (fun s i => (↑(s.count i) : ℕ∞)) := by
  constructor
  · intro x i
    rw [test_nat,seen,decide_eq_decide,Multiset.count_pos]
  intro i x
  funext j
  dsimp only
  by_cases same : j = i
  · subst j
    rw [pay,Function.update_self,remove,Multiset.count_erase_self,ENat.natCast_sub]
    rfl
  rw [pay,Function.update_of_ne same,remove,Multiset.count_erase_of_ne same]

theorem finite_add : visible (seen I) (append I) ∧ undo (seen I) (remove I) (append I) := by
  refine ⟨fun x i => by simp [append,seen],?_⟩
  intro x i w j
  simp [remove,append]

def overwrite (i : I) (s : Multiset I) := if i ∈ s then s else append I i s
def conditional (i : I) (s : Multiset I) := if i ∈ s then append I i s else s

theorem controls (i : I) :
    visible (seen I) (overwrite I) ∧ ¬ undo (seen I) (remove I) (overwrite I) ∧
    undo (seen I) (remove I) (conditional I) ∧ ¬ visible (seen I) (conditional I) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s j
    by_cases h : j ∈ s <;> simp [overwrite,seen,h,append]
  · intro h
    simpa [after,overwrite,seen,remove,Multiset.erase_singleton] using h {i} i [] i
  · intro s j w k
    unfold conditional
    split
    · exact (finite_add I).2 s j w k
    rename_i absent
    simp [remove,Multiset.erase_of_notMem absent]
  intro h
  simpa [seen,conditional] using h 0 i

end Controls

end Mettapedia.Coalgebra.InventoryUpdates
