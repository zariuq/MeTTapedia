module

public import Mettapedia.Coalgebra.StreamFinality
public import Mathlib.Data.ENat.Basic

/-!
# When a Boolean stream machine has a remaining-count interpretation

An unsuccessful withdrawal stays unsuccessful until some other kind of
action intervenes. Exactly this law permits a unique observation- and
successor-preserving map to extended counts. The source machine need
not implement a counter, and two states of it may have the same count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.ExhaustibleStream

open StreamFinality

universe u

def test (n : ℕ∞) (k : ℕ) := decide ((k : ℕ∞) < n)

abbrev stock : Coalgebra.{0,0} Bool where
  Carrier := ℕ∞
  observe n := test n 0
  next n := n - 1

variable (M : Coalgebra.{0,u} Bool)

def persistent := ∀ s, M.observe s = false → M.observe (M.next s) = false

theorem after_empty (law : persistent M) {s : M.Carrier}
    (empty : M.observe s = false) (n : ℕ) : unfold M s n = false := by
  induction n generalizing s with
  | zero => exact empty
  | succ n ih => exact ih (law _ empty)

theorem upward (law : persistent M) {s : M.Carrier} {i j : ℕ}
    (empty : unfold M s i = false) (le : i ≤ j) : unfold M s j = false := by
  induction i generalizing s j with
  | zero => exact after_empty M law empty j
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih (s := M.next s) empty (Nat.le_of_succ_le_succ le)

@[simp] theorem test_nat (i n : ℕ) : test i n = decide (n < i) := by
  exact decide_eq_decide.mpr ENat.natCast_lt_natCast

@[simp] theorem test_top (n : ℕ) : test ⊤ n = true := by simp [test]

theorem test_next (n : ℕ∞) (k : ℕ) : test (n-1) k = test n (k+1) := by
  induction n using ENat.recTopCoe with
  | top => rw [ENat.top_sub_one,test_top,test_top]
  | coe n =>
    change test ((n : ℕ∞) - (↑(1:ℕ) : ℕ∞)) k = _
    rw [← ENat.natCast_sub,test_nat,test_nat,decide_eq_decide]
    omega

theorem test_ext {x y : ℕ∞} (eq : ∀ i, test x i = test y i) : x = y := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe j => simpa using eq j
  | coe i =>
    induction y using ENat.recTopCoe with
    | top => simpa using eq i
    | coe j =>
      have low := eq i
      have high := eq j
      simp only [test_nat,decide_eq_decide] at low high
      exact ENat.natCast_inj.mpr (by omega)

theorem stock_unfold (x : ℕ∞) (k : ℕ) : unfold stock x k = test x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (ih (x-1)).trans (test_next x k)

theorem stock_persistent : persistent stock := by
  intro x empty
  change test x 0 = false at empty
  change test (x-1) 0 = false
  rw [test_next]
  induction x using ENat.recTopCoe with
  | top => simp at empty
  | coe k =>
    rw [test_nat,decide_eq_false_iff_not] at empty ⊢
    omega

theorem at_state (law : persistent M) (s : M.Carrier) :
    ∃! n : ℕ∞, ∀ k, test n k = unfold M s k := by
  suffices has : ∃ n : ℕ∞, ∀ k, test n k = unfold M s k by
    obtain ⟨n,h⟩ := has
    exact ⟨n,h,fun y eq => test_ext fun k => (eq k).trans (h k).symm⟩
  by_cases stops : ∃ k, unfold M s k = false
  · refine ⟨↑(Nat.find stops),?_⟩
    intro k
    rw [test_nat]
    by_cases earlier : k < Nat.find stops
    · rw [decide_eq_true earlier]
      exact (Bool.eq_true_of_not_eq_false (Nat.find_min stops earlier)).symm
    rw [decide_eq_false earlier]
    exact (upward M law (Nat.find_spec stops) (le_of_not_gt earlier)).symm
  refine ⟨⊤,?_⟩
  intro k
  rw [test_top]
  exact (Bool.eq_true_of_not_eq_false fun h => stops ⟨k,h⟩).symm

noncomputable def count (law : persistent M) (s : M.Carrier) : ℕ∞ :=
  (at_state M law s).exists.choose

theorem exposes (law : persistent M) (s : M.Carrier) (n : ℕ) :
    test (count M law s) n = unfold M s n :=
  (at_state M law s).exists.choose_spec n

noncomputable def interpret (law : persistent M) : Hom M stock where
  toFun := count M law
  observe_preserved s := exposes M law s 0
  next_preserved s := test_ext fun k =>
    (test_next _ _).trans ((exposes M law s (k+1)).trans (exposes M law (M.next s) k).symm)

theorem unique (law : persistent M) (f : Hom M stock) (s : M.Carrier) :
    f.toFun s = count M law s := by
  have cmp := hom_to_stream_eq_unfold M (f.comp (unfoldHom stock))
  apply test_ext
  intro k
  rw [← stock_unfold,exposes]
  exact congrFun (congrFun cmp s) k

theorem final_iff : Nonempty (Hom M stock) ↔ persistent M := by
  refine ⟨?_,fun h => ⟨interpret M h⟩⟩
  rintro ⟨f⟩ s empty
  rw [← f.observe_preserved] at empty ⊢
  rw [← f.next_preserved]
  exact stock_persistent _ empty

theorem at_most_one : Subsingleton (Hom M stock) := by
  refine ⟨fun f g => ?_⟩
  have law := (final_iff M).mp ⟨f⟩
  exact Hom.ext (funext fun s => (unique M law f s).trans (unique M law g s).symm)

theorem endless (law : persistent M) (s : M.Carrier) :
    count M law s = ⊤ ↔ ∀ k, unfold M s k = true := by
  constructor
  · intro eq k
    rw [← exposes M law,eq,test_top]
  intro all
  exact test_ext fun k => (exposes _ _ _ _).trans ((all k).trans (test_top _).symm)

namespace Controls

def switch : Coalgebra.{0,0} Bool where
  Carrier := Bool
  observe b := b
  next b := !b

theorem refills : ¬ Nonempty (Hom switch stock) :=
  fun present => (by decide : true ≠ false) ((final_iff switch).mp present false rfl)

end Controls

end Mettapedia.Coalgebra.ExhaustibleStream
