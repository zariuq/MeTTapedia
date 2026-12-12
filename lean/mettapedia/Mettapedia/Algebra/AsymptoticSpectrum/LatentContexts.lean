module

public import Mettapedia.Algebra.AsymptoticSpectrum.Tables
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Latent contexts: how many shared labels a table needs

A table is **explained by `r` latent contexts** (`HasLatentContexts`) when it is a sum over `r` contexts of products of
one factor per party: within each context the parties are independent. Equivalently, it is a restriction of the label
of `r` values shared by all parties (`hasLatentContexts_iff_restricts_sharedLabel`): the parties share a hidden label,
and each applies a local map to it. With nonnegative weights the least such `r` is the nonnegative rank (the number of
classes of a latent class model), with Boolean weights the Boolean rank, over a field the tensor rank.

Where weights cannot cancel, **fooling sets** bound the number of contexts (`card_le_of_isFoolingSet`): support
points, any two of which mix, party by party, to a point outside the support. The bound **survives independent
copies** (`card_pow_le_of_isFoolingSet`): `m` copies need `fᵐ` contexts, so contexts cannot be shared between copies.

The **cycle of pairwise labels** (`cycleTable`) puts the parties on a cycle and gives each pair of neighbours a label
of its own, party `j` seeing the labels `j` and `j + 1`. On three parties it is the matrix multiplication tensor. Its
consistent points form a fooling set, so without cancellation it needs a context for every assignment of labels
(`card_le_of_cycle_support`), and `m` copies need that number to the power `m` (`card_pow_le_of_cycleTable`).

References: Strassen, *The asymptotic spectrum of tensors* (1988); Cohen and Rothblum, *Nonnegative ranks,
decompositions, and factorizations of nonnegative matrices* (1993); Kushilevitz and Nisan, *Communication Complexity*
(1997), §1.3 on fooling sets; Christandl, Vrana and Zuiddam, *Asymptotic tensor rank of graph tensors: beyond matrix
multiplication* (2019).
-/

@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset

section Contexts

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*}

/-- `T` is explained by `r` latent contexts: a sum over `r` contexts of products of one factor per party. -/
def HasLatentContexts (T : Table R V) (r : ℕ) : Prop :=
  ∃ u : Fin r → ∀ j, V j → R, ∀ v, T v = ∑ c, ∏ j, u c j (v j)

omit [DecidableEq J] in
/-- **Latent contexts survive semiring homomorphisms.** Mapped weight by weight, a table explained by `r` contexts is
explained by `r` contexts: an unnormalized joint distribution read as a real tensor keeps its latent classes. -/
theorem HasLatentContexts.map {R' : Type*} [CommSemiring R'] (f : R →+* R') {T : Table R V} {r : ℕ}
    (h : HasLatentContexts T r) : HasLatentContexts (fun v => f (T v)) r := by
  obtain ⟨u, hu⟩ := h
  exact ⟨fun c j x => f (u c j x), fun v => by simp only [hu v, map_sum, map_prod]⟩

/-- The joint value at which every party holds `c`. -/
def constPoint (J : Type*) [Nonempty J] (r : ℕ) : Fin r ↪ (J → Fin r) :=
  ⟨fun c _ => c, fun _ _ h => congrFun h (Classical.arbitrary J)⟩

omit [Fintype J] [DecidableEq J] in
@[simp] theorem constPoint_apply [Nonempty J] {r : ℕ} (c : Fin r) (j : J) : constPoint J r c j = c := rfl

/-- Local maps applied to the label shared by all parties sum, over the label's values, the products of the maps. -/
theorem restrict_sharedLabel_univ [Nonempty J] {r : ℕ} [NeZero r] (M : ∀ j, V j → Fin r → R) (v : (j : J) → V j) :
    restrict M (sharedLabel (R := R) Finset.univ r) v = ∑ c, ∏ j, M j (v j) c := by
  classical
  simp only [restrict, sharedLabel, Finset.mem_univ, not_true_eq_false, false_imp_iff, forall_const, and_true,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, show (∑ c : Fin r, ∏ j, M j (v j) c) =
      ∑ a ∈ Finset.univ.map (constPoint J r), ∏ j, M j (v j) (a j) by rw [Finset.sum_map]; rfl]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    exact ⟨a (Classical.arbitrary J), funext fun j => by simp [h (Classical.arbitrary J) j]⟩
  · rintro ⟨c, rfl⟩ i j
    simp

/-- **Latent contexts are a shared label.** For `r ≥ 1` and at least one party, a table is explained by `r` latent
contexts exactly when it is a restriction of the label of `r` values shared by all parties. -/
theorem hasLatentContexts_iff_restricts_sharedLabel [Nonempty J] [∀ j, Fintype (V j)] {T : Table R V} {r : ℕ}
    [NeZero r] : HasLatentContexts T r ↔ Restricts T (sharedLabel (R := R) Finset.univ r) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun j x c => u c j x, funext fun v => ?_⟩
    rw [hu, restrict_sharedLabel_univ]
  · rintro ⟨M, rfl⟩
    exact ⟨fun c j x => M j x c, fun v => restrict_sharedLabel_univ M v⟩

/-- The point that takes each party's value from `p` or from `q`, as the flags say. -/
def mixPoint (b : J → Bool) (p q : (j : J) → V j) : (j : J) → V j := fun j => if b j then p j else q j

/-- A fooling set of `T`: points where `T` is nonzero, any two of which mix to a point where it vanishes. -/
def IsFoolingSet (T : Table R V) (F : Finset ((j : J) → V j)) : Prop :=
  (∀ p ∈ F, T p ≠ 0) ∧ ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∃ b : J → Bool, T (mixPoint b p q) = 0

omit [DecidableEq J] in
/-- **Fooling sets bound the number of latent contexts** when weights cannot cancel. Each point of the fooling set
needs a context active at it, and a context active at two of its points would be active at their mixtures. -/
theorem card_le_of_isFoolingSet [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    {T : Table R V} {F : Finset ((j : J) → V j)} (hF : IsFoolingSet T F) {r : ℕ} (h : HasLatentContexts T r) :
    F.card ≤ r := by
  classical
  obtain ⟨u, hT⟩ := h
  have hex : ∀ p ∈ F, ∃ c, ∏ j, u c j (p j) ≠ 0 := by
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
    obtain ⟨b, hzero⟩ := hF.2 p hp q hq hne
    rw [hT] at hzero
    have hterm := (Finset.sum_eq_zero_iff.mp hzero) (κ p) (Finset.mem_univ _)
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hterm
    have hpj := Finset.prod_ne_zero_iff.mp (hκ p hp) j (Finset.mem_univ j)
    have hqj := Finset.prod_ne_zero_iff.mp (hκ q hq) j (Finset.mem_univ j)
    rw [← hpq] at hqj
    unfold mixPoint at hj
    split_ifs at hj
    · exact hpj hj
    · exact hqj hj
  simpa using Finset.card_le_card_of_injOn κ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj

end Contexts

/-! ## Independent copies -/

section Powers

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*}

/-- The table of `m` independent copies of `T`: each party holds one value per copy, and a joint value weighs the
product of its copies. -/
def tablePower (T : Table R V) (m : ℕ) : Table R (fun j => Fin m → V j) :=
  fun v => ∏ t, T fun j => v j t

/-- A family of joint values, one per copy, read party by party. -/
def transposePoints (m : ℕ) : (Fin m → (j : J) → V j) ↪ ((j : J) → Fin m → V j) where
  toFun f j t := f t j
  inj' _ _ h := funext fun t => funext fun j => congrFun (congrFun h j) t

/-- The fooling set of `m` independent copies: one point of `F` in each copy. -/
def foolingPower [∀ j, DecidableEq (V j)] (F : Finset ((j : J) → V j)) (m : ℕ) :
    Finset ((j : J) → Fin m → V j) :=
  (Fintype.piFinset fun _ : Fin m => F).map (transposePoints m)

omit [Fintype J] [DecidableEq J] in
theorem card_foolingPower [∀ j, DecidableEq (V j)] (F : Finset ((j : J) → V j)) (m : ℕ) :
    (foolingPower F m).card = F.card ^ m := by
  simp [foolingPower, Fintype.card_piFinset]

omit [Fintype J] [DecidableEq J] in
theorem isFoolingSet_tablePower [Nontrivial R] [NoZeroDivisors R] [∀ j, DecidableEq (V j)] {T : Table R V}
    {F : Finset ((j : J) → V j)} (hF : IsFoolingSet T F) (m : ℕ) :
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
    obtain ⟨b, hzero⟩ := hF.2 _ (hf t) _ (hg t) ht
    refine ⟨b, Finset.prod_eq_zero (Finset.mem_univ t) ?_⟩
    convert hzero using 2
    funext j
    simp only [mixPoint, transposePoints]
    split_ifs <;> rfl

omit [DecidableEq J] in
/-- **No saving from repetition.** Without cancellation, `m` independent copies of a table with a fooling set of
size `f` need at least `fᵐ` latent contexts. -/
theorem card_pow_le_of_isFoolingSet [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    [∀ j, DecidableEq (V j)] {T : Table R V} {F : Finset ((j : J) → V j)} (hF : IsFoolingSet T F) {m r : ℕ}
    (h : HasLatentContexts (tablePower T m) r) : F.card ^ m ≤ r := by
  rw [← card_foolingPower]
  exact card_le_of_isFoolingSet (isFoolingSet_tablePower hF m) h

end Powers

/-! ## A label shared by all parties -/

section Shared

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J]

/-- The constant joint values are a fooling set of the label shared by all parties: two distinct ones mix to a
joint value on which two parties disagree. -/
theorem sharedLabel_univ_isFoolingSet [Nontrivial R] [Nontrivial J] (r : ℕ) [NeZero r] :
    IsFoolingSet (sharedLabel (R := R) Finset.univ r) ((Finset.univ : Finset (Fin r)).map (constPoint J r)) := by
  classical
  have key : ∀ v : J → Fin r, sharedLabel (R := R) Finset.univ r v = if ∀ i j, v i = v j then 1 else 0 := by
    intro v; simp [sharedLabel]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hp
    simp [key]
  · intro p hp q hq hpq
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨c', -, rfl⟩ := Finset.mem_map.mp hq
    have hcc : c ≠ c' := fun h => hpq (by rw [h])
    obtain ⟨i, k, hik⟩ := exists_pair_ne J
    refine ⟨fun j => decide (j = i), ?_⟩
    rw [key, ite_eq_right]
    intro h
    have := h i k
    simp [mixPoint, hik.symm] at this
    exact hcc this

/-- **Exactly `r` contexts** explain a label of `r` values shared by two or more parties, when weights cannot
cancel; the label itself is the context (`sharedLabel_univ_hasLatentContexts`). -/
theorem le_of_sharedLabel_univ_hasLatentContexts [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R]
    [Nontrivial R] [Nontrivial J] {r s : ℕ} [NeZero r]
    (h : HasLatentContexts (sharedLabel (R := R) (J := J) Finset.univ r) s) : r ≤ s := by
  simpa using card_le_of_isFoolingSet (sharedLabel_univ_isFoolingSet (R := R) (J := J) r) h

theorem sharedLabel_univ_hasLatentContexts [Nonempty J] (r : ℕ) [NeZero r] :
    HasLatentContexts (sharedLabel (R := R) (J := J) Finset.univ r) r := by
  classical
  refine ⟨fun c _ x => if x = c then 1 else 0, fun v => ?_⟩
  have key : sharedLabel (R := R) Finset.univ r v = if ∀ i j, v i = v j then 1 else 0 := by simp [sharedLabel]
  rw [key]
  by_cases h : ∀ i j, v i = v j
  · rw [ite_eq_left h]
    obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
    rw [Finset.sum_eq_single (v j₀)]
    · exact (Finset.prod_eq_one fun j _ => by simp [h j j₀]).symm
    · intro c _ hc
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Ne.symm hc])
    · simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, k, hik⟩ := h
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases hi : v i = c
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [show v k ≠ c from hi ▸ Ne.symm hik])
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Shared

/-! ## The cycle of pairwise labels -/

section Cycle

variable {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n] (L : Fin n → Type*) [∀ j, DecidableEq (L j)]

/-- The **cycle of pairwise labels**: party `j` holds the labels `j` and `j + 1`, and the table is one exactly when
neighbouring parties agree on the label they share. On three parties it is the matrix multiplication tensor. -/
def cycleTable : Table R (fun j : Fin n => L j × L (j + 1)) :=
  fun v => if ∀ j, (v j).2 = (v (j + 1)).1 then 1 else 0

/-- The consistent joint value of an assignment of labels. -/
def cyclePoint : ((j : Fin n) → L j) ↪ ((j : Fin n) → L j × L (j + 1)) where
  toFun t j := (t j, t (j + 1))
  inj' _ _ h := funext fun j => congrArg Prod.fst (congrFun h j)

omit [∀ j, DecidableEq (L j)] in
@[simp] theorem cyclePoint_apply (t : (j : Fin n) → L j) (j : Fin n) : cyclePoint L t j = (t j, t (j + 1)) := rfl

variable [∀ j, Fintype (L j)]

/-- The consistent joint values, one for each assignment of labels. -/
def cycleSupport : Finset ((j : Fin n) → L j × L (j + 1)) := (Finset.univ : Finset ((j : Fin n) → L j)).map (cyclePoint L)

omit [∀ j, DecidableEq (L j)] in
theorem card_cycleSupport : (cycleSupport L).card = ∏ j, Fintype.card (L j) := by
  simp [cycleSupport, Fintype.card_pi]

variable {L}

omit [∀ j, DecidableEq (L j)] in
/-- On a cycle of two or more parties, any table positive exactly on the consistent joint values has them as a
fooling set: taking party `k` alone from one point and the others from another, the edge into `k` is consistent only
if the two points carry the same label `k`. (A single party holding `(t, t)` is a vector, with no such fooling set.) -/
theorem isFoolingSet_cycleSupport (hn : 1 < n) {T : Table R (fun j : Fin n => L j × L (j + 1))}
    (hT : ∀ v, T v ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1) :
    IsFoolingSet T (cycleSupport L) := by
  classical
  -- on two or more parties, no party is its own successor
  have hsucc : ∀ k : Fin n, k + 1 ≠ k := by
    intro k h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn] at hv
    by_cases hk : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hk] at hv
      omega
    · have hkn : k.val + 1 = n := by omega
      rw [hkn, Nat.mod_self] at hv
      omega
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
    exact (hT _).mpr fun j => rfl
  · intro p hp q hq hpq
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨t', -, rfl⟩ := Finset.mem_map.mp hq
    by_contra hall
    push Not at hall
    apply hpq
    congr 1
    -- taking party `k` alone from the first point, the edge out of `k` forces agreement on label `k + 1`
    have hlabel : ∀ k : Fin n, t (k + 1) = t' (k + 1) := by
      intro k
      have h := (hT _).mp (hall fun j => decide (j = k)) k
      simpa [mixPoint, cyclePoint_apply, hsucc k] using h
    funext m
    obtain ⟨k, rfl⟩ := (Equiv.addRight (1 : Fin n)).surjective m
    exact hlabel k

omit [∀ j, Fintype (L j)] in
theorem cycleTable_ne_zero_iff [Nontrivial R] (v : (j : Fin n) → L j × L (j + 1)) :
    cycleTable (R := R) L v ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1 := by
  unfold cycleTable
  split_ifs with h <;> simp [h]

omit [∀ j, DecidableEq (L j)] in
/-- **Without cancellation, the cycle needs a context per assignment of labels.** On two or more parties, every explanation by latent
contexts of a table positive exactly on the consistent joint values needs `Π_j |L j|` contexts. -/
theorem card_le_of_cycle_support [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    (hn : 1 < n) {T : Table R (fun j : Fin n => L j × L (j + 1))} (hT : ∀ v, T v ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1) {r : ℕ}
    (h : HasLatentContexts T r) : ∏ j, Fintype.card (L j) ≤ r := by
  rw [← card_cycleSupport]
  exact card_le_of_isFoolingSet (isFoolingSet_cycleSupport hn hT) h

/-- **No amortization for the cycle.** `m` independent copies of the cycle of pairwise labels need
`(Π_j |L j|)ᵐ` latent contexts when weights cannot cancel. -/
theorem card_pow_le_of_cycleTable [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]
    (hn : 1 < n) {m r : ℕ} (h : HasLatentContexts (tablePower (cycleTable (R := R) L) m) r) :
    (∏ j, Fintype.card (L j)) ^ m ≤ r := by
  rw [← card_cycleSupport]
  exact card_pow_le_of_isFoolingSet (isFoolingSet_cycleSupport hn (cycleTable_ne_zero_iff (R := R))) h

end Cycle

end Mettapedia.Algebra.AsymptoticSpectrum
