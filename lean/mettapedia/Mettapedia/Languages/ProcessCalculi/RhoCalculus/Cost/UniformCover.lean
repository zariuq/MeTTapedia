module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedCover
public import Mathlib.Data.List.Sublists

/-!
# An exact purse cover on equal, single-token heads

When every eligible purse supplies one copy of the same token, a request
for k tokens is exactly an ordered choice of k occurrences. Equal head
values do not identify their positions. The optimized worker carries the
remaining length, rejects a shortage at once, and takes the whole suffix
when every remaining purse is required.

The cost is the number of visited decision nodes, including successful
and failing leaves. Materializing a selected list, funding receipts and
the surrounding communication are separate costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.UniformCover

variable {α : Type}

theorem one_token (a : String) (n : ℕ) :
    RawCostSig.subtract (List.replicate (n+1) a) [a] = some (List.replicate n a) := by
  simp [RawCostSig.subtract,List.replicate_succ]

theorem ordered (a : String) (purses : List RawIndexedPurse)
    (uniform : ∀ p ∈ purses, p.head = [a]) (k : ℕ) :
    exactPurseCovers (List.replicate k a) purses = (purses.sublistsLen k).reverse := by
  induction purses generalizing k with
  | nil => cases k <;> simp [exactPurseCovers,exactPurseCoversAux,List.replicate_succ]
  | cons p ps ih =>
    cases k with
    | zero => simp
    | succ k =>
      have rest : ∀ q ∈ ps, q.head = [a] :=
        fun q h => uniform q (List.mem_cons_of_mem _ h)
      have get : RawCostSig.subtract (List.replicate (k+1) a) p.head =
          some (List.replicate k a) := by rw [uniform p List.mem_cons_self, one_token]
      have nonempty : (List.replicate (k+1) a).isEmpty = false := by simp
      unfold exactPurseCovers
      rw [exactPurseCoversAux, get, List.sublistsLen_succ_cons, List.reverse_append]
      have smaller := ih rest k
      have skipped := ih rest (k+1)
      unfold exactPurseCovers at smaller skipped
      simp only [nonempty,Bool.false_eq_true,ite_false,smaller,skipped,List.map_reverse]

theorem occurrence_count (a : String) (purses : List RawIndexedPurse)
    (uniform : ∀ p ∈ purses, p.head = [a]) (k : ℕ) :
    (exactPurseCovers (List.replicate k a) purses).length = purses.length.choose k := by
  rw [ordered a purses uniform k,List.length_reverse,List.length_sublistsLen]

/-- The suffix length is passed explicitly so that a decision requires
no walk down the remaining list. -/
def scan : List α → ℕ → ℕ → List (List α) × ℕ
  | _, _, 0 => ([[]],1)
  | [], _, _+1 => ([],1)
  | p :: ps, slots, k+1 =>
      if slots < k+1 then ([],1)
      else if slots = k+1 then ([p::ps],1)
      else
        let take := scan ps (slots-1) k
        let skip := scan ps (slots-1) (k+1)
        (take.1.map (p :: ·) ++ skip.1, 1 + take.2 + skip.2)

theorem exact_scan (xs : List α) (k : ℕ) :
    (scan xs xs.length k).1 = (xs.sublistsLen k).reverse ∧
    (scan xs xs.length k).2 + 1 = 2 * max 1 (xs.length.choose k) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [scan]
  | cons p ps ih =>
    cases k with
    | zero => simp [scan]
    | succ k =>
      rw [scan]
      split
      · rename_i few
        rw [List.sublistsLen_of_length_lt few,Nat.choose_eq_zero_of_lt few]
        simp
      · rename_i enough
        split
        · rename_i full
          rw [← full,List.sublistsLen_length,Nat.choose_self]
          simp
        · rename_i someSkipped
          have k₁ : k ≤ ps.length := by simp only [List.length_cons] at *; omega
          have k₂ : k+1 ≤ ps.length := by simp only [List.length_cons] at *; omega
          obtain ⟨ta,tc⟩ := ih k
          obtain ⟨sa,sc⟩ := ih (k+1)
          have a := Nat.choose_pos k₁
          have b := Nat.choose_pos k₂
          simp only [List.length_cons,Nat.add_sub_cancel,ta,sa,List.sublistsLen_succ_cons,
            List.reverse_append,List.map_reverse,Nat.choose_succ_succ]
          simp only [true_and,Nat.succ_eq_add_one]
          omega

theorem agrees_with_cursor (a : String) (purses : List RawIndexedPurse)
    (uniform : ∀ p ∈ purses, p.head = [a]) (k : ℕ) :
    let cursor := CoverCursor.initial (List.replicate k a) purses
    (scan purses purses.length k).1 = (cursor.runBudget cursor.work).covers := by
  dsimp only
  rw [(exact_scan purses k).1,← ordered a purses uniform k]
  exact (CoverCursor.runBudget_initial_work_eq_exact _ _).symm

theorem ten_choose_five (xs : List α) (size : xs.length = 10) :
    (scan xs xs.length 5).1.length = 252 ∧ (scan xs xs.length 5).2 = 503 := by
  obtain ⟨values,work⟩ := exact_scan xs 5
  rw [values,List.length_reverse,List.length_sublistsLen,size]
  rw [size] at work
  change (scan xs 10 5).2 + 1 = 504 at work
  exact ⟨by decide,by omega⟩

theorem insufficient (xs : List α) {k : ℕ} (short : xs.length < k) :
    (scan xs xs.length k).1 = [] ∧ (scan xs xs.length k).2 = 1 := by
  obtain ⟨values,work⟩ := exact_scan xs k
  rw [List.sublistsLen_of_length_lt short] at values
  rw [Nat.choose_eq_zero_of_lt short] at work
  exact ⟨values,by omega⟩

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.UniformCover
