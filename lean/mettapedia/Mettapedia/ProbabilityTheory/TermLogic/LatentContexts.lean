import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.NNReal.Basic

/-!
# Latent contexts of a world model, and what cancellation buys

A world model over three variables is *explained by `r` latent contexts* when its joint table is a sum of `r`
terms, each a product of one factor per variable: within each context the variables are independent
(`HasLatentContexts`). Equivalently, the three variables share one `r`-valued hidden label and each applies a
local map to it. With nonnegative real weights this is a latent class model, and the least such `r` is the
nonnegative rank of the table; with Boolean weights it is the Boolean rank; over a field it is the tensor rank.
`Contexts.lean` reads the same structure measure-theoretically, as a latent partition with conditional
independence in each cell.

The number of contexts is bounded below by fooling sets, in every semiring without cancellation
(`card_le_of_isFoolingSet`), and the bound survives independent repetition (`card_pow_le_of_isFoolingSet`):
contexts for `m` independent copies of the model cannot be shared between the copies.

The decisive example is the **triangle of pairwise shared labels**: three parties, any two of which share an
`n`-valued label of their own. Party one holds `(i, j)`, party two `(j, k)`, party three `(k, i)`. This is the
matrix multiplication tensor (`matMulTensor`). No variable screens the other two off, so it is the extreme case
where reasoning through a middle term fails. Its table is positive exactly on the `n³` consistent triples, and
* with weights that cannot cancel (probabilities, counts, truth values) every explanation by latent contexts needs
  `n³` of them, and `m` independent copies need `(n³)ᵐ` (`card_pow_le_of_matMulTensor`): exponent 3, with no
  saving from repetition;
* with signed weights seven contexts explain the binary triangle (`matMulTensor_two_hasLatentContexts_seven`),
  Strassen's decomposition, and asymptotically `2^ω` contexts per copy suffice, where `ω` is the exponent of
  matrix multiplication.

So the gap between `ω` and 3 is exactly what cancellation (negative weight, quasi-probability) gains in explaining
pairwise dependence by global hidden contexts. A shared three-way label is the opposite extreme: `r` contexts
explain an `r`-valued label shared by all three parties, and no fewer do (`sharedLabel_isFoolingSet`).

References: Strassen, *Gaussian elimination is not optimal* (1969); Bürgisser, Clausen and Shokrollahi,
*Algebraic Complexity Theory* (1997), ch. 14–15; Cohen and Rothblum, *Nonnegative ranks, decompositions, and
factorizations of nonnegative matrices* (1993); Kushilevitz and Nisan, *Communication Complexity* (1997), §1.3 on
fooling sets; Lazarsfeld and Henry, *Latent Structure Analysis* (1968).
-/

namespace Mettapedia.ProbabilityTheory.TermLogic

open Finset

section Contexts

variable {R : Type*} [CommSemiring R] {X Y Z : Type*}

/-- The table `T` on three variables is explained by `r` latent contexts: it is a sum over `r` contexts of
products of one factor per variable. -/
def HasLatentContexts (T : X × Y × Z → R) (r : ℕ) : Prop :=
  ∃ (u : Fin r → X → R) (v : Fin r → Y → R) (w : Fin r → Z → R),
    ∀ p, T p = ∑ c, u c p.1 * v c p.2.1 * w c p.2.2

/-- The point that takes each variable's value from `p` or from `q`, as the three flags say. -/
def mixPoint (a b c : Bool) (p q : X × Y × Z) : X × Y × Z :=
  (if a then p.1 else q.1, if b then p.2.1 else q.2.1, if c then p.2.2 else q.2.2)

/-- A fooling set of `T`: points where `T` is nonzero, any two of which mix to a point where it vanishes. -/
def IsFoolingSet (T : X × Y × Z → R) (F : Finset (X × Y × Z)) : Prop :=
  (∀ p ∈ F, T p ≠ 0) ∧ ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∃ a b c : Bool, T (mixPoint a b c p q) = 0

section NoCancellation

variable [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R]

/-- **Fooling sets bound the number of latent contexts** when weights cannot cancel. Each point of the fooling set
needs a context that is active at it, and one context active at two of its points would also be active at their
mixtures. -/
theorem card_le_of_isFoolingSet {T : X × Y × Z → R} {F : Finset (X × Y × Z)} (hF : IsFoolingSet T F)
    {r : ℕ} (h : HasLatentContexts T r) : F.card ≤ r := by
  classical
  obtain ⟨u, v, w, hT⟩ := h
  have hex : ∀ p ∈ F, ∃ c, u c p.1 * v c p.2.1 * w c p.2.2 ≠ 0 := by
    intro p hp
    by_contra hall
    push Not at hall
    exact hF.1 p hp (by rw [hT]; exact Finset.sum_eq_zero fun c _ => hall c)
  rcases F.eq_empty_or_nonempty with hF0 | ⟨p₀, hp₀⟩
  · simp [hF0]
  have : Nonempty (Fin r) := ⟨(hex p₀ hp₀).choose⟩
  choose! κ hκ using hex
  have hinj : Set.InjOn κ F := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨a, b, c, hzero⟩ := hF.2 p hp q hq hne
    rw [hT] at hzero
    have hterm := (Finset.sum_eq_zero_iff.mp hzero) (κ p) (Finset.mem_univ _)
    have hp' := hκ p hp
    have hq' := hκ q hq
    rw [← hpq] at hq'
    simp only [mul_ne_zero_iff] at hp' hq'
    have hu : u (κ p) (mixPoint a b c p q).1 ≠ 0 := by cases a <;> simp [mixPoint, hp'.1.1, hq'.1.1]
    have hv : v (κ p) (mixPoint a b c p q).2.1 ≠ 0 := by cases b <;> simp [mixPoint, hp'.1.2, hq'.1.2]
    have hw : w (κ p) (mixPoint a b c p q).2.2 ≠ 0 := by cases c <;> simp [mixPoint, hp'.2, hq'.2]
    exact mul_ne_zero (mul_ne_zero hu hv) hw hterm
  simpa using Finset.card_le_card_of_injOn κ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj

end NoCancellation

/-! ## Independent copies -/

/-- The table of `m` independent copies of `T`: each variable holds one value per copy, and the weight of a point
is the product of the weights of its copies. -/
def tablePower (T : X × Y × Z → R) (m : ℕ) : (Fin m → X) × (Fin m → Y) × (Fin m → Z) → R :=
  fun p => ∏ t, T (p.1 t, p.2.1 t, p.2.2 t)

/-- Splitting a family of points into its three families of values. -/
def unzipPoints (m : ℕ) : (Fin m → X × Y × Z) ↪ (Fin m → X) × (Fin m → Y) × (Fin m → Z) where
  toFun f := (fun t => (f t).1, fun t => (f t).2.1, fun t => (f t).2.2)
  inj' f g h := by
    funext t
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (congrFun h.1 t) (Prod.ext (congrFun h.2.1 t) (congrFun h.2.2 t))

/-- The fooling set of `m` independent copies: one point of `F` in every copy. -/
def foolingPower [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (F : Finset (X × Y × Z)) (m : ℕ) :
    Finset ((Fin m → X) × (Fin m → Y) × (Fin m → Z)) :=
  (Fintype.piFinset fun _ : Fin m => F).map (unzipPoints m)

theorem card_foolingPower [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (F : Finset (X × Y × Z)) (m : ℕ) :
    (foolingPower F m).card = F.card ^ m := by
  simp [foolingPower, Fintype.card_piFinset]

theorem isFoolingSet_tablePower [Nontrivial R] [NoZeroDivisors R] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] {T : X × Y × Z → R} {F : Finset (X × Y × Z)} (hF : IsFoolingSet T F) (m : ℕ) :
    IsFoolingSet (tablePower T m) (foolingPower F m) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hp
    rw [Fintype.mem_piFinset] at hf
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hF.1 _ (hf t)
  · intro p hp q hq hpq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hq
    rw [Fintype.mem_piFinset] at hf hg
    have hfg : f ≠ g := fun h => hpq (by rw [h])
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hfg
    obtain ⟨a, b, c, hzero⟩ := hF.2 _ (hf t) _ (hg t) ht
    refine ⟨a, b, c, Finset.prod_eq_zero (Finset.mem_univ t) ?_⟩
    convert hzero using 2
    cases a <;> cases b <;> cases c <;> rfl

/-- **No saving from repetition.** If weights cannot cancel, `m` independent copies of a model with a fooling set
of size `f` need at least `fᵐ` latent contexts. -/
theorem card_pow_le_of_isFoolingSet [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {T : X × Y × Z → R} {F : Finset (X × Y × Z)}
    (hF : IsFoolingSet T F) {m r : ℕ} (h : HasLatentContexts (tablePower T m) r) : F.card ^ m ≤ r := by
  rw [← card_foolingPower]
  exact card_le_of_isFoolingSet (isFoolingSet_tablePower hF m) h

end Contexts

/-! ## A label shared by all three variables -/

section SharedLabel

variable {R : Type*} [CommSemiring R]

/-- The three variables share one `r`-valued label. -/
def sharedLabel (r : ℕ) : Fin r × Fin r × Fin r → R :=
  fun p => if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then 1 else 0

/-- `r` contexts explain a shared `r`-valued label: the context is the label. -/
theorem sharedLabel_hasLatentContexts (r : ℕ) : HasLatentContexts (sharedLabel (R := R) r) r := by
  classical
  refine ⟨fun c x => if x = c then 1 else 0, fun c y => if y = c then 1 else 0,
    fun c z => if z = c then 1 else 0, fun p => ?_⟩
  obtain ⟨x, y, z⟩ := p
  simp only [sharedLabel, ite_mul, one_mul, zero_mul]
  by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all [eq_comm]

/-- The point at which all three variables take the label `i`. -/
def diagPoint (r : ℕ) : Fin r ↪ Fin r × Fin r × Fin r where
  toFun i := (i, i, i)
  inj' _ _ h := congrArg Prod.fst h

@[simp] theorem diagPoint_apply (r : ℕ) (i : Fin r) : diagPoint r i = (i, i, i) := rfl

/-- The diagonal is a fooling set of the shared label: two distinct diagonal points mix off the diagonal. -/
theorem sharedLabel_isFoolingSet [Nontrivial R] (r : ℕ) :
    IsFoolingSet (sharedLabel (R := R) r) ((Finset.univ : Finset (Fin r)).map (diagPoint r)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    simp [sharedLabel]
  · intro p hp q hq hpq
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hq
    have hij : i ≠ j := fun h => hpq (by rw [h])
    exact ⟨true, false, false, by simp [sharedLabel, mixPoint, hij]⟩

/-- **Exactly `r` contexts** explain a shared `r`-valued label, for weights that cannot cancel. -/
theorem le_of_sharedLabel_hasLatentContexts [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R]
    [Nontrivial R] {r s : ℕ} (h : HasLatentContexts (sharedLabel (R := R) r) s) : r ≤ s := by
  simpa using card_le_of_isFoolingSet (sharedLabel_isFoolingSet (R := R) r) h

end SharedLabel

/-! ## The triangle of pairwise shared labels -/

section Triangle

variable {R : Type*} [CommSemiring R] (I J K : Type*) [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The **matrix multiplication tensor**: the first variable holds `(i, j)`, the second `(j, k)`, the third
`(k, i)`, and the table is one exactly when the shared coordinates agree. Each pair of variables shares one label
that the third does not see. -/
def matMulTensor : (I × J) × (J × K) × (K × I) → R :=
  fun p => if p.1.2 = p.2.1.1 ∧ p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1 then 1 else 0

theorem matMulTensor_ne_zero_iff [Nontrivial R] (p : (I × J) × (J × K) × (K × I)) :
    matMulTensor (R := R) I J K p ≠ 0 ↔ (p.1.2 = p.2.1.1 ∧ p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1) := by
  unfold matMulTensor
  split_ifs with h <;> simp [h]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- The consistent point of a triple of labels. -/
def matMulPoint : I × J × K ↪ (I × J) × (J × K) × (K × I) where
  toFun t := ((t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1))
  inj' s t h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1.2)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
@[simp] theorem matMulPoint_apply (t : I × J × K) :
    matMulPoint I J K t = ((t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)) := rfl

variable [Fintype I] [Fintype J] [Fintype K]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- The consistent points `((i, j), (j, k), (k, i))`, one for each triple of labels. -/
def matMulSupport : Finset ((I × J) × (J × K) × (K × I)) :=
  (Finset.univ : Finset (I × J × K)).map (matMulPoint I J K)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem card_matMulSupport : (matMulSupport I J K).card = Fintype.card I * Fintype.card J * Fintype.card K := by
  simp [matMulSupport, Fintype.card_prod, mul_assoc]

variable {I J K}

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- Any table positive exactly on the consistent points has them as a fooling set: if two of them mixed only to
consistent points, the mixtures would force them to coincide. -/
theorem isFoolingSet_matMulSupport {T : (I × J) × (J × K) × (K × I) → R}
    (hT : ∀ p, T p ≠ 0 ↔ (p.1.2 = p.2.1.1 ∧ p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1)) :
    IsFoolingSet T (matMulSupport I J K) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
    exact (hT _).mpr ⟨rfl, rfl, rfl⟩
  · intro p hp q hq hpq
    obtain ⟨⟨s1, s2, s3⟩, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨t1, t2, t3⟩, -, rfl⟩ := Finset.mem_map.mp hq
    by_contra hall
    push Not at hall
    have h1 := (hT _).mp (hall true false false)
    have h2 := (hT _).mp (hall false true false)
    clear hall hp hq hT
    apply hpq
    simp only [mixPoint, matMulPoint_apply, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq] at h1 h2 ⊢
    grind

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- **Probabilistic contexts for the triangle.** With weights that cannot cancel, every explanation of a table
positive exactly on the consistent points (the uniform one, or any other weighting) needs `|I| · |J| · |K|`
latent contexts. -/
theorem card_le_of_matMul_support [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R]
    {T : (I × J) × (J × K) × (K × I) → R}
    (hT : ∀ p, T p ≠ 0 ↔ (p.1.2 = p.2.1.1 ∧ p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1)) {r : ℕ}
    (h : HasLatentContexts T r) : Fintype.card I * Fintype.card J * Fintype.card K ≤ r := by
  rw [← card_matMulSupport]
  exact card_le_of_isFoolingSet (isFoolingSet_matMulSupport hT) h

/-- **No amortization for the triangle.** `m` independent copies of the matrix multiplication tensor need
`(|I| · |J| · |K|)ᵐ` latent contexts when weights cannot cancel: the exponent is 3, whatever the number of copies. -/
theorem card_pow_le_of_matMulTensor [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    {m r : ℕ} (h : HasLatentContexts (tablePower (matMulTensor (R := R) I J K) m) r) :
    (Fintype.card I * Fintype.card J * Fintype.card K) ^ m ≤ r := by
  rw [← card_matMulSupport]
  exact card_pow_le_of_isFoolingSet (isFoolingSet_matMulSupport (matMulTensor_ne_zero_iff (R := R) I J K)) h

/-- The binary triangle needs eight probabilistic contexts. -/
example {r : ℕ} (h : HasLatentContexts (matMulTensor (R := NNReal) (Fin 2) (Fin 2) (Fin 2)) r) : 8 ≤ r := by
  simpa using card_le_of_matMul_support (matMulTensor_ne_zero_iff (R := NNReal) (Fin 2) (Fin 2) (Fin 2)) h

end Triangle

/-! ## Signed contexts: Strassen's seven -/

section Strassen

/-- Strassen's seven products, read as signed contexts. Context `c` weighs the first variable's value `(i, j)` by
the coefficient of `A i j` in the `c`-th left factor. -/
def strassenLeft : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun x => if x = (0, 0) ∨ x = (1, 1) then 1 else 0,
    fun x => if x = (1, 0) ∨ x = (1, 1) then 1 else 0,
    fun x => if x = (0, 0) then 1 else 0,
    fun x => if x = (1, 1) then 1 else 0,
    fun x => if x = (0, 0) ∨ x = (0, 1) then 1 else 0,
    fun x => if x = (1, 0) then 1 else if x = (0, 0) then -1 else 0,
    fun x => if x = (0, 1) then 1 else if x = (1, 1) then -1 else 0]

/-- The coefficient of `B j k` in the `c`-th right factor. -/
def strassenRight : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun y => if y = (0, 0) ∨ y = (1, 1) then 1 else 0,
    fun y => if y = (0, 0) then 1 else 0,
    fun y => if y = (0, 1) then 1 else if y = (1, 1) then -1 else 0,
    fun y => if y = (1, 0) then 1 else if y = (0, 0) then -1 else 0,
    fun y => if y = (1, 1) then 1 else 0,
    fun y => if y = (0, 0) ∨ y = (0, 1) then 1 else 0,
    fun y => if y = (1, 0) ∨ y = (1, 1) then 1 else 0]

/-- The coefficient of the `c`-th product in the output entry `C i k`, indexed by the third variable's value
`(k, i)`. -/
def strassenOut : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun z => if z = (0, 0) ∨ z = (1, 1) then 1 else 0,
    fun z => if z = (0, 1) then 1 else if z = (1, 1) then -1 else 0,
    fun z => if z = (1, 0) ∨ z = (1, 1) then 1 else 0,
    fun z => if z = (0, 0) ∨ z = (0, 1) then 1 else 0,
    fun z => if z = (1, 0) then 1 else if z = (0, 0) then -1 else 0,
    fun z => if z = (1, 1) then 1 else 0,
    fun z => if z = (0, 0) then 1 else 0]

/-- **Seven signed contexts explain the binary triangle**, where probabilistic contexts need eight. -/
theorem matMulTensor_two_hasLatentContexts_seven :
    HasLatentContexts (matMulTensor (R := ℤ) (Fin 2) (Fin 2) (Fin 2)) 7 := by
  refine ⟨strassenLeft, strassenRight, strassenOut, ?_⟩
  simp only [Fin.sum_univ_seven]
  decide +kernel

end Strassen

end Mettapedia.ProbabilityTheory.TermLogic
