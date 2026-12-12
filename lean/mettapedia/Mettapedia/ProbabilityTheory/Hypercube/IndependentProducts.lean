module

public import Mettapedia.ProbabilityTheory.Hypercube.Basic
public import Mettapedia.ProbabilityTheory.FreeProbability.Basic

/-!
# Independence laws on word algebras

The local states give moments of words of one colour. Tensor independence
groups all letters of a colour. Boolean independence uses consecutive
monochromatic runs. Monotone independence removes runs of the greatest
remaining colour before evaluating the residual word. Free independence
sums noncrossing diagrams whose mixed cumulants vanish.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.IndependentProducts

open Mettapedia.ProbabilityTheory.FreeProbability
open scoped BigOperators

variable {C A R : Type*} [CommRing R]

abbrev LocalMoments (C A R : Type*) := C → List A → R

def tensor [Fintype C] [DecidableEq C] (moments : LocalMoments C A R)
    (word : List (C × A)) : R :=
  ∏ colour, moments colour ((word.filter fun letter => decide (letter.1 = colour)).map Prod.snd)

theorem tensor_marginal [Fintype C] [DecidableEq C] (moments : LocalMoments C A R)
    (unit : ∀ c, moments c [] = 1) (colour : C) (word : List A) :
    tensor moments (word.map (colour, ·)) = moments colour word := by
  unfold tensor
  rw [Finset.prod_eq_single colour]
  · simp [List.filter_map, Function.comp_def]
  · intro c _ different
    simp [List.filter_map, Function.comp_def, different.symm, unit]
  · simp

/-- The unique decomposition used for Boolean multiplication. -/
def runs [DecidableEq C] : List (C × A) → List (C × List A)
  | [] => []
  | (c, x) :: rest =>
    match runs rest with
    | [] => [(c, [x])]
    | (d, entries) :: tail =>
      if c = d then (d, x :: entries) :: tail
      else (c, [x]) :: (d, entries) :: tail

theorem runs_expand [DecidableEq C] (word : List (C × A)) :
    (runs word).flatMap (fun run => run.2.map (run.1, ·)) = word := by
  induction word with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨c, x⟩ := entry
    cases h : runs rest with
    | nil =>
      have empty : rest = [] := by simpa [h] using ih.symm
      simp [empty, runs]
    | cons head tail =>
      obtain ⟨d, es⟩ := head
      simp only [runs, h]
      split_ifs with equal
      · subst d
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        rw [h, List.flatMap_cons] at ih
        exact congrArg (List.cons (c, x)) ih
      · simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append]
        exact congrArg (List.cons (c, x)) (by simpa only [h, List.flatMap_cons] using ih)

def boolean [DecidableEq C] (moments : LocalMoments C A R) (word : List (C × A)) : R :=
  ((runs word).map fun run => moments run.1 run.2).prod

private theorem runs_one_colour [DecidableEq C] (c : C) (xs : List A) :
    runs (xs.map (c, ·)) = if xs = [] then [] else [(c, xs)] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have tail : runs ((y :: ys).map (c, ·)) = [(c, y :: ys)] := by simpa using ih
      change runs ((c, x) :: (y :: ys).map (c, ·)) = _
      rw [runs, tail]
      simp

theorem boolean_marginal [DecidableEq C] (moments : LocalMoments C A R)
    (unit : ∀ c, moments c [] = 1) (c : C) (xs : List A) :
    boolean moments (xs.map (c, ·)) = moments c xs := by
  unfold boolean
  rw [runs_one_colour]
  cases xs <;> simp [unit]

/-- Remove one colour's current runs, keeping both their scalar contribution
and the order of every retained letter. -/
def eliminate [DecidableEq C] (moments : LocalMoments C A R) (colour : C)
    (word : List (C × A)) : R × List (C × A) :=
  (runs word).foldr
    (fun run result =>
      if run.1 = colour then (moments colour run.2 * result.1, result.2)
      else (result.1, run.2.map (run.1, ·) ++ result.2)) (1, [])

private theorem eliminate_runs [DecidableEq C] (moments : LocalMoments C A R) (colour : C)
    (rs : List (C × List A)) :
    ((rs.foldr (fun run result =>
      if run.1 = colour then (moments colour run.2 * result.1, result.2)
      else (result.1, run.2.map (run.1, ·) ++ result.2)) (1, [])).2 : List (C × A)) =
    (rs.flatMap (fun run => run.2.map (run.1, ·))).filter (fun entry => decide (entry.1 ≠ colour)) := by
  induction rs with
  | nil => rfl
  | cons run rest ih =>
    obtain ⟨c, entries⟩ := run
    by_cases equal : c = colour <;>
      simp [equal, List.filter_map, List.filter_append, Function.comp_def, ih]

theorem eliminate_retains_order [DecidableEq C] (moments : LocalMoments C A R) (colour : C)
    (word : List (C × A)) :
    (eliminate moments colour word).2 = word.filter (fun entry => decide (entry.1 ≠ colour)) := by
  unfold eliminate
  rw [eliminate_runs, runs_expand]

def inOrder [DecidableEq C] (moments : LocalMoments C A R) :
    List C → List (C × A) → R
  | [], _ => 1
  | colour :: rest, word =>
    let (weight, residual) := eliminate moments colour word
    weight * inOrder moments rest residual

def monotone [LinearOrder C] (moments : LocalMoments C A R) (word : List (C × A)) : R :=
  inOrder moments ((word.map Prod.fst).eraseDups.mergeSort (fun a b => decide (b ≤ a))) word

def antiMonotone [LinearOrder C] (moments : LocalMoments C A R) (word : List (C × A)) : R :=
  inOrder moments ((word.map Prod.fst).eraseDups.mergeSort (fun a b => decide (a ≤ b))) word

noncomputable def localState (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1) (c : C) :
    AlgebraicState R (MonoidAlgebra R (FreeMonoid A)) :=
  wordState (fun word => moments c word.toList) (unit c)

noncomputable def localCumulants (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1)
    (c : C) (n : ℕ) (letters : Fin n → A) : R :=
  jointCumulant (localState moments unit c) n (fun i => letter (letters i))

def independentCumulants [DecidableEq C] (cumulants : C → (n : ℕ) → (Fin n → A) → R) :
    (n : ℕ) → (Fin n → C × A) → R
  | 0, _ => 0
  | n + 1, letters =>
    if ∀ i, (letters i).1 = (letters 0).1 then
      cumulants (letters 0).1 (n + 1) (fun i => (letters i).2)
    else 0

theorem mixed_cumulant_zero [DecidableEq C] (cumulants : C → (n : ℕ) → (Fin n → A) → R)
    {n : ℕ} (word : Fin (n + 1) → C × A)
    (different : ∃ i, (word i).1 ≠ (word 0).1) :
    independentCumulants cumulants (n + 1) word = 0 := by
  obtain ⟨i, different⟩ := different
  have not_constant : ¬ ∀ j : Fin (n + 1), (word j).1 = (word 0).1 :=
    fun equal => different (equal i)
  simp only [independentCumulants, ite_eq_right not_constant]

noncomputable def free [DecidableEq C] (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1)
    (word : List (C × A)) : R :=
  diagramMoment (independentCumulants (localCumulants moments unit)) word

noncomputable def mixedMoment [Fintype C] [LinearOrder C] (axis : IndependenceAxis)
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1) (word : List (C × A)) : R :=
  match axis with
  | .tensor => tensor moments word
  | .free => free moments unit word
  | .boolean => boolean moments word
  | .monotone => monotone moments word

theorem mixedMoment_empty [Fintype C] [LinearOrder C] (axis : IndependenceAxis)
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1) :
    mixedMoment axis moments unit [] = 1 := by
  cases axis <;> simp [mixedMoment, tensor, free, boolean, runs, monotone, inOrder, unit]

/-- Extend the ordered word law linearly to a normalized algebraic state. -/
noncomputable def model [Fintype C] [LinearOrder C] (axis : IndependenceAxis)
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1) :
    AlgebraicState R (MonoidAlgebra R (FreeMonoid (C × A))) :=
  wordState (fun word => mixedMoment axis moments unit word.toList) (mixedMoment_empty axis moments unit)

theorem model_moment [Fintype C] [LinearOrder C] (axis : IndependenceAxis)
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1) (word : List (C × A)) :
    model axis moments unit (word.map letter).prod = mixedMoment axis moments unit word := by
  simpa only [model, FreeMonoid.toList_ofList] using
    wordState_word (fun w => mixedMoment axis moments unit w.toList)
      (mixedMoment_empty axis moments unit) word

theorem model_free_cumulants [Fintype C] [LinearOrder C]
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1)
    (n : ℕ) (word : Fin n → C × A) :
    jointCumulant (model .free moments unit) n (fun i => letter (word i)) =
      independentCumulants (localCumulants moments unit) n word :=
  cumulantWordState_cumulant _ (fun _ => rfl) n word

theorem model_free_mixed_zero [Fintype C] [LinearOrder C]
    (moments : LocalMoments C A R) (unit : ∀ c, moments c [] = 1)
    {n : ℕ} (word : Fin (n + 1) → C × A) (mixed : ∃ i, (word i).1 ≠ (word 0).1) :
    jointCumulant (model .free moments unit) (n + 1) (fun i => letter (word i)) = 0 := by
  rw [model_free_cumulants]
  exact mixed_cumulant_zero _ word mixed

namespace Controls

def moment (_ : Fin 2) (words : List Unit) : ℤ :=
  if words.length = 2 then 2 else 1

theorem order_changes_independence :
    let xyx : List (Fin 2 × Unit) := [(0, ()), (1, ()), (0, ())]
    let yxy : List (Fin 2 × Unit) := [(1, ()), (0, ()), (1, ())]
    boolean moment xyx = 1 ∧ inOrder moment [1, 0] xyx = 2 ∧ inOrder moment [0, 1] xyx = 1 ∧
      boolean moment yxy = 1 ∧ inOrder moment [1, 0] yxy = 1 ∧ inOrder moment [0, 1] yxy = 2 := by
  decide +kernel

end Controls

end Mettapedia.ProbabilityTheory.Hypercube.IndependentProducts
