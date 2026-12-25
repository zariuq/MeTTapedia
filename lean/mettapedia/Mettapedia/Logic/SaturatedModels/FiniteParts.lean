module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Finite parts of a carrier

On a finite carrier `F (G x) = x` for all `x` gives `G (F y) = y` for all `y`.  A finite part `S`
of a carrier of any size can keep `G (F y)` and `y` apart, but then `G` leads out of `S` for at
least as many elements (`ncard_kept_le_ncard_gaps`).  For any `F` and `G`, the elements kept apart
are at most as many as the calls that leave `S` and the elements where `F (G x) = x` fails
(`ncard_kept_le`).

The gaps of an operation `f` on `S` are its calls on `S` with a result outside `S`.  If `f` has
`p ≠ 0` arguments, is injective and never gives `k` of `n` elements of `S`, then it has at least
`n ^ p - n + k` gaps on `S` (`pow_add_ncard_le_add_ncard_gaps`).  A counter attains the bound with
one gap, and pairs with both components attain it with `n ^ 2 - n`.

Some laws have infinite models but no finite model with two elements.  How many gaps they enforce
depends on the law.  For `x = y(y(y(x(zy))))` every finite part has at least as many gaps as
elements (`Equation5105.ncard_le_ncard_gaps`), since each column is injective and misses its own
element.  For `x = (((yy)y)x)((yy)z)` one gap is enough at every size
(`Equation374794.exists_one_gap`): only the square and the cube of an element have to act
injectively, and one square and one cube can serve almost all elements.

For finitely many functions of one argument there is an exact answer to the question whether a
finite part can be chosen with as small a share of gaps as one likes
(`forall_exists_lt_iff_not_doubling`): it can, unless every element reaches two others, within a
bounded number of steps, so that all these are different.  This is the alternative between small
boundaries and paradoxical decompositions known for groups (Følner, Tarski) and for graphs of
bounded degree (Ceccherini-Silberstein, Grigorchuk and de la Harpe, 1999); the functions need not
be injective here.

Two records of the same events show both sides.  A finite set of sequences of events, in their
order, leaves more than half of the continuations open if there are two kinds of events, whatever
the set is (`card_mul_lt_card_openCalls_cons`).  For the numbers of the events of each of finitely
many kinds the open share becomes as small as one likes
(`exists_card_openCalls_count_lt`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteParts

universe u v w

variable {D : Type w} {S : Set D}

/-- The elements that `G` and then `F` give back without leaving `S`. -/
def returning (F G : D → D) (S : Set D) : Set D := {x ∈ S | G x ∈ S ∧ F (G x) = x}

theorem ncard_returning_comm (F G : D → D) (S : Set D) :
    (returning F G S).ncard = (returning G F S).ncard := by
  refine Set.ncard_congr (fun x _ => G x) ?_ ?_ ?_
  · rintro x ⟨hx, hG, back⟩
    exact ⟨hG, by rwa [back], by rw [back]⟩
  · rintro x y ⟨-, -, hx⟩ ⟨-, -, hy⟩ same
    rw [← hx, ← hy, same]
  · rintro y ⟨hy, hF, back⟩
    exact ⟨F y, ⟨hF, by rwa [back], by rw [back]⟩, back⟩

/-- On a finite part, two functions fail to give an element back equally often in either order. -/
theorem ncard_diff_returning_comm (F G : D → D) (finite : S.Finite) :
    (S \ returning F G S).ncard = (S \ returning G F S).ncard := by
  have inside : ∀ F G : D → D, returning F G S ⊆ S := fun _ _ => Set.sep_subset _ _
  rw [Set.ncard_sdiff (inside F G) (finite.subset (inside F G)),
    Set.ncard_sdiff (inside G F) (finite.subset (inside G F)), ncard_returning_comm]

/-- `F (G x) = x` is wanted on `S`.  The elements that `S` keeps apart from `G (F y)` are at most
as many as the calls that leave `S` and the elements where the wanted law fails. -/
theorem ncard_kept_le (F G : D → D) (finite : S.Finite) :
    {y ∈ S | F y ∈ S ∧ G (F y) ∈ S ∧ G (F y) ≠ y}.ncard ≤
      {x ∈ S | G x ∉ S ∨ F (G x) ∉ S}.ncard +
        {x ∈ S | G x ∈ S ∧ F (G x) ∈ S ∧ F (G x) ≠ x}.ncard := by
  calc _ ≤ (S \ returning G F S).ncard :=
        Set.ncard_le_ncard (fun y (h : y ∈ {y ∈ S | F y ∈ S ∧ G (F y) ∈ S ∧ G (F y) ≠ y}) =>
          ⟨h.1, fun r => h.2.2.2 r.2.2⟩) (finite.subset Set.sdiff_subset)
    _ = (S \ returning F G S).ncard := (ncard_diff_returning_comm F G finite).symm
    _ ≤ _ := by
      refine le_trans (Set.ncard_le_ncard ?_ ?_) (Set.ncard_union_le _ _)
      · rintro x ⟨hx, fails⟩
        by_cases hG : G x ∈ S
        · by_cases hF : F (G x) ∈ S
          · exact Or.inr ⟨hx, hG, hF, fun same => fails ⟨hx, hG, same⟩⟩
          · exact Or.inl ⟨hx, Or.inr hF⟩
        · exact Or.inl ⟨hx, Or.inl hG⟩
      · exact (finite.subset (Set.sep_subset _ _)).union (finite.subset (Set.sep_subset _ _))

/-- If `F (G x) = x` holds on the carrier, every element that a finite part keeps apart from
`G (F y)` is paid for by one that `G` sends out of the part. -/
theorem ncard_kept_le_ncard_gaps {F G : D → D} (inverse : ∀ x, F (G x) = x) (finite : S.Finite) :
    {y ∈ S | F y ∈ S ∧ G (F y) ∈ S ∧ G (F y) ≠ y}.ncard ≤ {x ∈ S | G x ∉ S}.ncard := by
  refine le_trans (ncard_kept_le F G finite) (le_of_eq ?_)
  have none : {x ∈ S | G x ∈ S ∧ F (G x) ∈ S ∧ F (G x) ≠ x} = ∅ := by
    ext x
    simp [inverse]
  have only : {x ∈ S | G x ∉ S ∨ F (G x) ∉ S} = {x ∈ S | G x ∉ S} := by
    ext x
    simp only [Set.mem_ofPred_eq, inverse]
    tauto
  rw [none, only, Set.ncard_empty, add_zero]

/-- The calls of `f` on `S` whose result is not in `S`. -/
def gaps {p : ℕ} (f : (Fin p → D) → D) (S : Set D) : Set (Fin p → D) :=
  {a | (∀ i, a i ∈ S) ∧ f a ∉ S}

theorem ncard_calls (p : ℕ) (S : Set D) : {a : Fin p → D | ∀ i, a i ∈ S}.ncard = S.ncard ^ p := by
  have calls : {a : Fin p → D | ∀ i, a i ∈ S} ≃ (Fin p → S) :=
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun a => ⟨fun i => a i, fun i => (a i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr calls, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_fin]

/-- An injective operation that never gives the elements of `never` has at least as many gaps on
`S` as there are calls without a result left for them. -/
theorem ncard_pow_add_ncard_le {p : ℕ} (f : (Fin p → D) → D) {never : Set D} (finite : S.Finite)
    (injective : Set.InjOn f {a | ∀ i, a i ∈ S}) (inside : never ⊆ S)
    (out : ∀ a, (∀ i, a i ∈ S) → f a ∉ never) :
    S.ncard ^ p + never.ncard ≤ S.ncard + (gaps f S).ncard := by
  have calls : {a : Fin p → D | ∀ i, a i ∈ S}.Finite := by
    simpa [Set.pi] using Set.Finite.pi' (ι := Fin p) (t := fun _ => S) fun _ => finite
  have answered : {a : Fin p → D | (∀ i, a i ∈ S) ∧ f a ∈ S}.ncard ≤ (S \ never).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun a h => ⟨h.2, out a h.1⟩)
      (injective.mono fun _ h => h.1) (finite.subset Set.sdiff_subset)
  have split := Set.ncard_union_le {a : Fin p → D | (∀ i, a i ∈ S) ∧ f a ∈ S} (gaps f S)
  have all : {a : Fin p → D | (∀ i, a i ∈ S) ∧ f a ∈ S} ∪ gaps f S = {a | ∀ i, a i ∈ S} := by
    ext a
    simp only [gaps, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [all, ncard_calls] at split
  have rest := Set.ncard_sdiff_add_ncard_of_subset inside finite
  omega

/-- The number of gaps that `n` elements of `S` enforce, however large the finite part `S` is. -/
theorem pow_add_ncard_le_add_ncard_gaps {p n : ℕ} (f : (Fin p → D) → D) {never : Set D}
    (finite : S.Finite) (injective : Set.InjOn f {a | ∀ i, a i ∈ S}) (inside : never ⊆ S)
    (out : ∀ a, (∀ i, a i ∈ S) → f a ∉ never) (arguments : p ≠ 0) (size : n ≤ S.ncard) :
    n ^ p + never.ncard ≤ n + (gaps f S).ncard := by
  have bound := ncard_pow_add_ncard_le f finite injective inside out
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le size
  rw [hd] at bound
  have grows : n ^ p + d ≤ (n + d) ^ p :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow arguments d) _)
      (pow_add_pow_le (Nat.zero_le n) (Nat.zero_le d) arguments)
  omega

/-- An operation that can be undone and never gives the element `start` has a gap on every finite
part that contains `start`. -/
theorem one_le_ncard_gaps_of_inverse {F G : D → D} (inverse : ∀ x, F (G x) = x) {start : D}
    (new : ∀ x, G x ≠ start) (finite : S.Finite) (inside : start ∈ S) :
    1 ≤ (gaps (fun a : Fin 1 → D => G (a 0)) S).ncard := by
  have injective : Function.Injective G := Function.LeftInverse.injective inverse
  have bound := ncard_pow_add_ncard_le (fun a : Fin 1 → D => G (a 0)) (never := {start}) finite
    (fun a _ b _ same => funext fun i => by rw [Subsingleton.elim i 0]; exact injective same)
    (Set.singleton_subset_iff.mpr inside) (fun a _ => by simpa using new (a 0))
  rw [Set.ncard_singleton, pow_one] at bound
  omega

/-- Pairs with both components need all but `n` of the `n ^ 2` calls on `n` elements. -/
theorem ncard_sq_le_of_projections {pair : D → D → D} {first second : D → D}
    (one : ∀ x y, first (pair x y) = x) (two : ∀ x y, second (pair x y) = y) (finite : S.Finite) :
    S.ncard ^ 2 ≤ S.ncard + (gaps (fun a : Fin 2 → D => pair (a 0) (a 1)) S).ncard := by
  have bound := ncard_pow_add_ncard_le (fun a : Fin 2 → D => pair (a 0) (a 1)) (never := ∅) finite
    (fun a _ b _ same => by
      have h0 : a 0 = b 0 := by rw [← one (a 0) (a 1), ← one (b 0) (b 1)]; exact congrArg first same
      have h1 : a 1 = b 1 := by rw [← two (a 0) (a 1), ← two (b 0) (b 1)]; exact congrArg second same
      exact funext fun i => by fin_cases i <;> assumption)
    (Set.empty_subset _) (fun _ _ => Set.notMem_empty _)
  rwa [Set.ncard_empty, add_zero] at bound

/-- One gap suffices for a counter: only the last call leaves `0, ..., n`. -/
theorem ncard_gaps_succ (n : ℕ) :
    (gaps (fun a : Fin 1 → ℕ => a 0 + 1) (Set.Iic n)).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨fun _ => n, ?_⟩
  ext a
  simp only [gaps, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_singleton_iff, Fin.forall_fin_one]
  constructor
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    omega
  · rintro rfl
    exact ⟨le_rfl, fun h => absurd h (Nat.not_succ_le_self n)⟩

/-- For pairs the bound is attained as well: the numbers below `n` are the codes of `n` pairs of
such numbers. -/
theorem ncard_gaps_natPair (n : ℕ) :
    n ^ 2 = n + (gaps (fun a : Fin 2 → ℕ => Nat.pair (a 0) (a 1)) (Set.Iio n)).ncard := by
  have size : (Set.Iio n).ncard = n := by simp [Set.ncard_eq_toFinset_card']
  have calls : {a : Fin 2 → ℕ | ∀ i, a i ∈ Set.Iio n}.Finite := by
    simpa [Set.pi] using Set.Finite.pi' (ι := Fin 2) (t := fun _ => Set.Iio n)
      fun _ => Set.finite_Iio n
  have answered : {a : Fin 2 → ℕ | (∀ i, a i ∈ Set.Iio n) ∧
      Nat.pair (a 0) (a 1) ∈ Set.Iio n}.ncard = n := by
    refine (Set.ncard_congr (fun a _ => Nat.pair (a 0) (a 1)) ?_ ?_ ?_).trans size
    · exact fun _ h => h.2
    · intro a b _ _ same
      obtain ⟨h0, h1⟩ := Nat.pair_eq_pair.mp same
      exact funext fun i => by fin_cases i <;> assumption
    · intro m hm
      refine ⟨![m.unpair.1, m.unpair.2], ⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i
        · exact lt_of_le_of_lt (Nat.unpair_left_le m) hm
        · exact lt_of_le_of_lt (Nat.unpair_right_le m) hm
      · simpa using hm
      · simp
  have split := Set.ncard_union_eq (s := {a : Fin 2 → ℕ | (∀ i, a i ∈ Set.Iio n) ∧
      Nat.pair (a 0) (a 1) ∈ Set.Iio n})
    (t := gaps (fun a : Fin 2 → ℕ => Nat.pair (a 0) (a 1)) (Set.Iio n))
    (Set.disjoint_left.mpr fun _ h g => g.2 h.2)
    (calls.subset fun _ h => h.1) (calls.subset fun _ h => h.1)
  have all : {a : Fin 2 → ℕ | (∀ i, a i ∈ Set.Iio n) ∧ Nat.pair (a 0) (a 1) ∈ Set.Iio n} ∪
      gaps (fun a : Fin 2 → ℕ => Nat.pair (a 0) (a 1)) (Set.Iio n) =
        {a | ∀ i, a i ∈ Set.Iio n} := by
    ext a
    simp only [gaps, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [all, ncard_calls, size, answered] at split
  exact split

/-! ## Laws whose finite models have one element -/

section OnlyInfinite

variable {op : D → D → D}

/-- If the functions `x ↦ op x v` with `v` in `S` are injective on `S`, and each of them misses an
element of `S`, then each `v` costs a gap. -/
theorem ncard_le_ncard_gaps_of_injOn (op : D → D → D) (finite : S.Finite)
    (injective : ∀ v ∈ S, Set.InjOn (op · v) S) (misses : ∀ v ∈ S, ∃ u ∈ S, ∀ x ∈ S, op x v ≠ u) :
    S.ncard ≤ (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).ncard := by
  have leaves : ∀ v ∈ S, ∃ x ∈ S, op x v ∉ S := by
    intro v hv
    by_contra none
    push Not at none
    obtain ⟨u, hu, out⟩ := misses v hv
    have fewer := Set.ncard_le_ncard_of_injOn (op · v) (t := S \ {u})
      (fun x hx => ⟨none x hx, out x hx⟩) (injective v hv) (finite.subset Set.sdiff_subset)
    have := Set.ncard_sdiff_singleton_lt_of_mem hu finite
    omega
  choose! x hx using leaves
  have calls : {a : Fin 2 → D | ∀ i, a i ∈ S}.Finite := by
    simpa [Set.pi] using Set.Finite.pi' (ι := Fin 2) (t := fun _ => S) fun _ => finite
  refine Set.ncard_le_ncard_of_injOn (fun v => ![x v, v]) (fun v hv => ⟨fun i => ?_, ?_⟩)
    (fun v _ w _ same => by simpa using congrFun same 1) (calls.subset fun _ h => h.1)
  · fin_cases i
    · exact (hx v hv).1
    · exact hv
  · exact (hx v hv).2

/-- The law `x = y(y(y(x(zy))))` (Kisielewicz 1997), number 5105 in the list of the Equational
Theories Project. -/
def Equation5105 (op : D → D → D) : Prop :=
  ∀ x y z, op y (op y (op y (op x (op z y)))) = x

namespace Equation5105

theorem injective (law : Equation5105 op) (v : D) : Function.Injective (op · v) := by
  intro x x' same
  have found : op v (op v (op v (op v (op v v)))) = v := law v v v
  have hx := law x (op v (op v (op v (op v v)))) v
  have hx' := law x' (op v (op v (op v (op v v)))) v
  rw [found] at hx hx'
  rw [← hx, ← hx']
  exact congrArg (fun u => op _ (op _ (op _ u))) same

theorem ne_right [Nontrivial D] (law : Equation5105 op) (x v : D) : op x v ≠ v := by
  intro fixed
  have back : ∀ w, op v (op v (op v (op w v))) = w := fun w => by
    have := law w v x
    rwa [fixed] at this
  have constant : ∀ w, op v w = v := fun w => by
    have := law v v w
    rwa [back w] at this
  obtain ⟨w, hw⟩ := exists_ne v
  exact hw ((back w).symm.trans (constant _))

/-- **At least as many gaps as elements.** -/
theorem ncard_le_ncard_gaps [Nontrivial D] (law : Equation5105 op) (finite : S.Finite) :
    S.ncard ≤ (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).ncard :=
  ncard_le_ncard_gaps_of_injOn op finite (fun v _ => (law.injective v).injOn)
    fun v hv => ⟨v, hv, fun x _ => law.ne_right x v⟩

end Equation5105

/-- The law `x = y((zy)(y(xy)))`, number 9680 in the list of the Equational Theories Project. -/
def Equation9680 (op : D → D → D) : Prop :=
  ∀ x y z, op y (op (op z y) (op y (op x y))) = x

namespace Equation9680

theorem injective (law : Equation9680 op) (v : D) : Function.Injective (op · v) := by
  intro x x' same
  have hx := law x v v
  have hx' := law x' v v
  rw [← hx, ← hx']
  exact congrArg (fun u => op v (op (op v v) (op v u))) same

theorem ne_right [Nontrivial D] (law : Equation9680 op) (u v : D) : op u v ≠ v := by
  intro fixed
  have back : ∀ w, op v (op v (op v (op w v))) = w := fun w => by
    have := law w v u
    rwa [fixed] at this
  have hu : op v (op v (op v v)) = u := by simpa only [fixed] using back u
  have vu : op v u = v := by rw [← hu]; exact back v
  have uwv : ∀ w, op u (op (op w u) v) = v := fun w => by
    have := law v u w
    rwa [vu, fixed] at this
  have uvv : op u (op v v) = v := by simpa only [vu] using uwv v
  have square : op (op v v) v = v := by
    have := law v (op v v) u
    rw [uvv] at this
    have inner := law v v v
    rwa [inner] at this
  have vvu : op v v = u := by
    have one := law (op v v) v v
    have two := law u v v
    rw [square] at one
    rw [fixed] at two
    exact one.symm.trans two
  have uu : op u u = v := by rwa [vvu] at uvv
  have same : u = v := by
    have := law u u v
    rw [uu, fixed, uwv v] at this
    exact this.symm
  subst same
  have constant : ∀ w, op w u = u := fun w => by
    have := law (op w u) u u
    rw [uwv w, uwv u] at this
    exact this.symm
  obtain ⟨w, hw⟩ := exists_ne u
  apply hw
  have := law w u u
  rwa [constant w, constant u, constant u, constant u, eq_comm] at this

/-- **At least as many gaps as elements.** -/
theorem ncard_le_ncard_gaps [Nontrivial D] (law : Equation9680 op) (finite : S.Finite) :
    S.ncard ≤ (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).ncard :=
  ncard_le_ncard_gaps_of_injOn op finite (fun v _ => (law.injective v).injOn)
    fun v hv => ⟨v, hv, fun x _ => law.ne_right x v⟩

end Equation9680

/-- The law `x = (((yy)y)x)((yy)z)` (Kisielewicz, *Varieties of algebras with no nontrivial finite
members*), number 374794 in the list of the Equational Theories Project. -/
def Equation374794 (op : D → D → D) : Prop :=
  ∀ x y z, op (op (op (op y y) y) x) (op (op y y) z) = x

namespace Equation374794

/-- With both compositions of the two functions equal to the identity, only one element is left. -/
theorem eq_of_inverse (law : Equation374794 op)
    (inverse : ∀ x y z, op (op (op y y) y) (op x (op (op y y) z)) = x) (a b : D) : a = b := by
  have cube : ∀ x y, op (op (op x x) x) (op x x) = op (op y y) y := fun x y => by
    have outer := inverse (op (op y y) y) x (op (op y y) y)
    rwa [inverse (op x x) y y] at outer
  have square : ∀ x y, op (op (op y y) y) (op (op x x) y) = op x x := fun x y => by
    have := law (op x x) x y
    rwa [cube x y] at this
  have same : ∀ x y, op x x = op (op y y) y := fun x y =>
    ((square x (op x x)).symm.trans (cube (op x x) y))
  have all : ∀ x, x = op (op b b) b := fun x => by
    have := law x b b
    rw [← same x b] at this
    exact this.symm.trans (cube x b)
  exact (all a).trans (all b).symm

/-- A finite part with two elements has a gap. -/
theorem one_le_ncard_gaps (law : Equation374794 op) (finite : S.Finite) (two : 1 < S.ncard) :
    1 ≤ (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).ncard := by
  have calls : {a : Fin 2 → D | ∀ i, a i ∈ S}.Finite := by
    simpa [Set.pi] using Set.Finite.pi' (ι := Fin 2) (t := fun _ => S) fun _ => finite
  have finiteGaps : (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).Finite :=
    calls.subset fun _ h => h.1
  by_contra few
  have none : gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S = ∅ :=
    (Set.ncard_eq_zero finiteGaps).mp (by omega)
  have closed : ∀ x y, x ∈ S → y ∈ S → op x y ∈ S := fun x y hx hy => by
    by_contra out
    have : ![x, y] ∈ gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S :=
      ⟨fun i => by fin_cases i <;> assumption, out⟩
    rwa [none] at this
  let inner : S → S → S := fun x y => ⟨op x y, closed x y x.2 y.2⟩
  have innerLaw : Equation374794 inner := fun x y z => Subtype.ext (law x y z)
  have : Finite S := finite
  have inverse : ∀ x y z, inner (inner (inner y y) y) (inner x (inner (inner y y) z)) = x := by
    intro x y z
    have left : Function.LeftInverse (inner · (inner (inner y y) z)) (inner (inner (inner y y) y)) :=
      fun x => innerLaw x y z
    exact left.rightInverse_of_surjective (Finite.injective_iff_surjective.mp left.injective) x
  obtain ⟨a, ha, b, hb, different⟩ := (Set.one_lt_ncard finite).mp two
  exact different (congrArg Subtype.val (innerLaw.eq_of_inverse inverse ⟨a, ha⟩ ⟨b, hb⟩))

/-- The elements of a model in which one gap is enough: `base` is the cube `(yy)y` of most
elements, and multiplication by it from the left keeps every `mark i`. -/
inductive Point
  | base
  | mark (i : ℕ)
  | up (t : Point)
  | down (t : Point)
  deriving DecidableEq

namespace Point

/-- The square of most elements. -/
abbrev square : Point := .up .base

/-- Multiplication by `base` from the left. -/
def timesBase : Point → Point
  | .mark i => .mark i
  | t => .up t

/-- Multiplication by `up square` from the left. -/
def timesUp : Point → Point
  | .base => square
  | t => .down t

/-- The partial inverse of `timesBase`. -/
def underBase : Point → Option Point
  | .mark i => some (.mark i)
  | .up (.mark _) => none
  | .up t => some t
  | _ => none

/-- The partial inverse of `timesUp`. -/
def underUp : Point → Option Point
  | .up .base => some .base
  | .down .base => none
  | .down t => some t
  | _ => none

/-- The operation of the model. -/
def mul (u v : Point) : Point :=
  if u = square then .base
  else if u = .base then timesBase v
  else if u = .up square then timesUp v
  else if u = v then square
  else if v = .base then (underBase u).getD square
  else if (underBase v).isSome then (underUp u).getD square
  else square

theorem mul_timesBase_base (x : Point) : mul (timesBase x) .base = x := by
  rcases x with _ | i | t | t
  · rfl
  · simp [mul, timesBase, underBase]
  · rcases t with _ | i | t | t <;> simp [mul, timesBase, timesUp, underBase]
  · simp [mul, timesBase, underBase]

theorem mul_timesUp (x : Point) {v : Point} (h : (underBase v).isSome) : mul (timesUp x) v = x := by
  rcases x with _ | i | t | t
  · rfl
  all_goals
    have away : ∀ w, Point.down w ≠ v := by rintro w rfl; simp [underBase] at h
    have proper : v ≠ .base := by rintro rfl; simp [underBase] at h
    simp [mul, timesUp, underUp, away, proper, h]

theorem equation : Equation374794 mul := by
  intro x y z
  by_cases hr : y = square
  · subst hr
    have : (underBase (timesBase z)).isSome := by
      rcases z with _ | i | t | t <;> simp [timesBase, underBase]
    exact mul_timesUp x this
  by_cases hg : y = .up square
  · subst hg
    have : (underBase (mul (.down (.up square)) z)).isSome := by
      by_cases h : (underBase z).isSome
      · rw [show mul (.down (.up square)) z = .up square from mul_timesUp (.up square) h]
        rfl
      · have : mul (.down (.up square)) z = square := by
          simp only [mul, h]
          split_ifs <;> simp_all [underBase]
        rw [this]
        rfl
    exact mul_timesUp x this
  have own : mul y y = square := by
    by_cases hb : y = .base
    · subst hb; rfl
    · simp [mul, hr, hg, hb]
  have constant : ∀ w, mul square w = .base := fun w => by simp [mul]
  rw [own, constant, constant]
  exact mul_timesBase_base x

/-- `base`, its square and `k` marked elements. -/
def part (k : ℕ) : Set Point := {.base, square} ∪ Point.mark '' Set.Iio k

theorem finite_part (k : ℕ) : (part k).Finite :=
  (Set.toFinite _).union ((Set.finite_Iio k).image _)

theorem ncard_part (k : ℕ) : (part k).ncard = k + 2 := by
  rw [part, Set.ncard_union_eq _ (Set.toFinite _) ((Set.finite_Iio k).image _),
    Set.ncard_pair (by simp), Set.ncard_image_of_injective _ (fun i j h => by simpa using h)]
  · simp [Set.ncard_eq_toFinset_card', add_comm]
  · rw [Set.disjoint_left]
    rintro _ (rfl | rfl) ⟨i, -, h⟩ <;> simp at h

/-- Only `base * square` leads out. -/
theorem gaps_part (k : ℕ) :
    gaps (fun a : Fin 2 → Point => mul (a 0) (a 1)) (part k) = {![.base, square]} := by
  have base_mem : Point.base ∈ part k := Or.inl (Or.inl rfl)
  have square_mem : square ∈ part k := Or.inl (Or.inr rfl)
  ext a
  simp only [gaps, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h0, h1⟩, out⟩
    suffices a 0 = .base ∧ a 1 = square from
      funext fun i => by fin_cases i <;> simp [this.1, this.2]
    generalize a 0 = u at *
    generalize a 1 = v at *
    rcases h0 with (rfl | rfl) | ⟨i, hi, rfl⟩
    · refine ⟨rfl, ?_⟩
      rcases h1 with (rfl | rfl) | ⟨j, hj, rfl⟩
      · exact absurd square_mem out
      · rfl
      · exact absurd (Or.inr ⟨j, hj, rfl⟩) out
    · exact absurd base_mem out
    · exfalso
      rcases h1 with (rfl | rfl) | ⟨j, hj, rfl⟩
      · exact out (Or.inr ⟨i, hi, by simp [mul, underBase]⟩)
      · exact out (by simpa [mul, underBase, underUp] using square_mem)
      · refine out ?_
        have : mul (.mark i) (.mark j) = square := by simp [mul, underBase, underUp]
        rwa [this]
  · rintro rfl
    refine ⟨⟨base_mem, square_mem⟩, ?_⟩
    rintro ((h | h) | ⟨i, -, h⟩) <;> simp [mul, timesBase] at h

end Point

/-- **One gap is enough at every size.** One model of the law has, for each `n` from 2 on, a part
with `n` elements in which a single call is open. -/
theorem exists_one_gap : ∃ (D : Type) (op : D → D → D), Equation374794 op ∧
    ∀ n, 2 ≤ n → ∃ S : Set D, S.Finite ∧ S.ncard = n ∧
      (gaps (fun a : Fin 2 → D => op (a 0) (a 1)) S).ncard = 1 := by
  refine ⟨Point, Point.mul, Point.equation, fun n hn => ⟨Point.part (n - 2),
    Point.finite_part _, ?_, ?_⟩⟩
  · rw [Point.ncard_part]; omega
  · rw [Point.gaps_part, Set.ncard_singleton]

end Equation374794

end OnlyInfinite

/-! ## Few gaps, or two copies of everything -/

section Doubling

variable {ι : Type u} [Fintype ι] [DecidableEq D]

/-- The calls `(i, x)` of the functions `act i` on `P` whose result is not in `P`. -/
def openCalls (act : ι → D → D) (P : Finset D) : Finset (ι × D) :=
  {call ∈ Finset.univ ×ˢ P | act call.1 call.2 ∉ P}

theorem mem_openCalls {act : ι → D → D} {P : Finset D} {i : ι} {x : D} :
    (i, x) ∈ openCalls act P ↔ x ∈ P ∧ act i x ∉ P := by
  simp [openCalls]

/-- `P` and all results of calls on `P`. -/
def spread (act : ι → D → D) (P : Finset D) : Finset D :=
  P ∪ Finset.univ.biUnion fun i => P.image (act i)

theorem mem_spread {act : ι → D → D} {P : Finset D} {y : D} :
    y ∈ spread act P ↔ y ∈ P ∨ ∃ i, ∃ x ∈ P, act i x = y := by
  simp [spread]

theorem subset_spread (act : ι → D → D) (P : Finset D) : P ⊆ spread act P :=
  Finset.subset_union_left

theorem spread_mono (act : ι → D → D) : Monotone (spread act) := by
  intro P Q sub y h
  rw [mem_spread] at h ⊢
  exact h.imp (fun h => sub h) fun ⟨i, x, hx, same⟩ => ⟨i, x, sub hx, same⟩

theorem subset_iterate_spread (act : ι → D → D) (k : ℕ) (P : Finset D) :
    P ⊆ (spread act)^[k] P := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_spread act _)

theorem spread_union (act : ι → D → D) (P Q : Finset D) :
    spread act (P ∪ Q) = spread act P ∪ spread act Q := by
  ext y
  simp only [mem_spread, Finset.mem_union]
  constructor
  · rintro ((h | h) | ⟨i, x, h | h, same⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr ⟨i, x, h, same⟩)
    · exact .inr (.inr ⟨i, x, h, same⟩)
  · rintro ((h | ⟨i, x, h, same⟩) | (h | ⟨i, x, h, same⟩))
    · exact .inl (.inl h)
    · exact .inr ⟨i, x, .inl h, same⟩
    · exact .inl (.inr h)
    · exact .inr ⟨i, x, .inr h, same⟩

/-- What is reached from `P` is what is reached from its elements. -/
theorem iterate_spread_eq_biUnion (act : ι → D → D) (k : ℕ) (P : Finset D) :
    (spread act)^[k] P = P.biUnion fun x => (spread act)^[k] {x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext y
    simp only [Function.iterate_succ_apply', mem_spread, Finset.mem_biUnion]
    rw [ih]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨i, z, ⟨x, hx, h⟩, same⟩)
      · exact ⟨x, hx, .inl h⟩
      · exact ⟨x, hx, .inr ⟨i, z, h, same⟩⟩
    · rintro ⟨x, hx, h | ⟨i, z, h, same⟩⟩
      · exact .inl ⟨x, hx, h⟩
      · exact .inr ⟨i, z, ⟨x, hx, h⟩, same⟩

theorem card_spread_le (act : ι → D → D) (P : Finset D) :
    (spread act P).card ≤ (Fintype.card ι + 1) * P.card := by
  calc _ ≤ P.card + (Finset.univ.biUnion fun i => P.image (act i)).card :=
        Finset.card_union_le _ _
    _ ≤ P.card + Fintype.card ι * P.card :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
          Finset.card_image_le) _
    _ = _ := by ring

theorem card_iterate_spread_le (act : ι → D → D) (k : ℕ) (P : Finset D) :
    ((spread act)^[k] P).card ≤ (Fintype.card ι + 1) ^ k * P.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc _ ≤ (Fintype.card ι + 1) * ((spread act)^[k] P).card := card_spread_le act _
      _ ≤ (Fintype.card ι + 1) * ((Fintype.card ι + 1) ^ k * P.card) :=
          Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- Within `k` steps every element reaches two others, and all these are different. -/
def Doubling (act : ι → D → D) : Prop :=
  ∃ k, ∃ f : D × Bool → D, Function.Injective f ∧ ∀ x b, f (x, b) ∈ (spread act)^[k] {x}

/-- A doubling keeps a fixed share of the calls on every finite part open. -/
theorem Doubling.exists_card_le {act : ι → D → D} (h : Doubling act) :
    ∃ c, ∀ P : Finset D, P.card ≤ c * (openCalls act P).card := by
  obtain ⟨k, f, injective, reached⟩ := h
  refine ⟨(Fintype.card ι + 1) ^ k, fun P => ?_⟩
  let left := (openCalls act P).image fun call => act call.1 call.2
  have inside : ∀ k, (spread act)^[k] P ⊆ P ∪ (spread act)^[k] left := by
    intro k
    induction k with
    | zero => exact Finset.subset_union_left
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (spread_mono act ih).trans ?_
      rw [spread_union]
      refine Finset.union_subset (fun y h => ?_) Finset.subset_union_right
      by_cases kept : y ∈ P
      · exact Finset.mem_union_left _ kept
      · obtain ⟨i, x, hx, same⟩ := (mem_spread.1 h).resolve_left kept
        refine Finset.mem_union_right _ (subset_spread act _ (subset_iterate_spread act k _ ?_))
        exact Finset.mem_image.2 ⟨(i, x), mem_openCalls.2 ⟨hx, same ▸ kept⟩, same⟩
  have targets : (P ×ˢ (Finset.univ : Finset Bool)).image f ⊆ P ∪ (spread act)^[k] left := by
    intro y hy
    obtain ⟨⟨x, b⟩, member, rfl⟩ := Finset.mem_image.1 hy
    refine inside k ?_
    rw [iterate_spread_eq_biUnion]
    exact Finset.mem_biUnion.2 ⟨x, (Finset.mem_product.1 member).1, reached x b⟩
  have count := (Finset.card_le_card targets).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ injective, Finset.card_product, Finset.card_univ,
    Fintype.card_bool] at count
  have far := (card_iterate_spread_le act k left).trans
    (Nat.mul_le_mul_left _ Finset.card_image_le)
  omega

/-- If every finite part leaves a fixed share of its calls open, then everything reached in one
more step is larger by a fixed factor. -/
private theorem card_mul_le_card_spread {act : ι → D → D} {c : ℕ}
    (h : ∀ P : Finset D, P.card ≤ c * (openCalls act P).card) (P : Finset D) :
    (c * Fintype.card ι + 1) * P.card ≤ c * Fintype.card ι * (spread act P).card := by
  have new : openCalls act (spread act P) ⊆ Finset.univ ×ˢ (spread act P \ P) := by
    rintro ⟨i, x⟩ member
    obtain ⟨hx, out⟩ := mem_openCalls.1 member
    refine Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_sdiff.2 ⟨hx, fun old => out ?_⟩⟩
    exact mem_spread.2 (.inr ⟨i, x, old, rfl⟩)
  have count := Finset.card_le_card new
  rw [Finset.card_product, Finset.card_univ,
    Finset.card_sdiff_of_subset (subset_spread act P)] at count
  have grows := Finset.card_le_card (subset_spread act P)
  have bound := (h (spread act P)).trans (Nat.mul_le_mul_left c count)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le grows
  rw [hd] at bound ⊢
  rw [Nat.add_sub_cancel_left] at bound
  nlinarith

private theorem pow_mul_add_le (c k : ℕ) : c ^ k * (c + k) ≤ c * (c + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ = c * (c ^ k * (c + (k + 1))) := by ring
      _ ≤ c ^ k * (c + k) * (c + 1) := by nlinarith [Nat.zero_le (c ^ k * k)]
      _ ≤ c * (c + 1) ^ k * (c + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- If every finite part leaves a fixed share of its calls open, there is a doubling: by Hall's
theorem, since some number of steps leads from every finite set to a set twice as large. -/
theorem doubling_of_card_le {act : ι → D → D} {c : ℕ}
    (h : ∀ P : Finset D, P.card ≤ c * (openCalls act P).card) : Doubling act := by
  let C := c * Fintype.card ι
  have grows : ∀ (k : ℕ) (P : Finset D),
      (C + 1) ^ k * P.card ≤ C ^ k * ((spread act)^[k] P).card := by
    intro k P
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc _ = (C + 1) * ((C + 1) ^ k * P.card) := by ring
        _ ≤ (C + 1) * (C ^ k * ((spread act)^[k] P).card) := Nat.mul_le_mul_left _ ih
        _ = C ^ k * ((C + 1) * ((spread act)^[k] P).card) := by ring
        _ ≤ C ^ k * (C * (spread act ((spread act)^[k] P)).card) :=
            Nat.mul_le_mul_left _ (card_mul_le_card_spread h _)
        _ = _ := by ring
  have twice : ∀ P : Finset D, 2 * P.card ≤ ((spread act)^[C] P).card := by
    intro P
    rcases Nat.eq_zero_or_pos C with zero | positive
    · have none := card_mul_le_card_spread h P
      change (C + 1) * P.card ≤ C * _ at none
      rw [zero] at none ⊢
      simp only [Function.iterate_zero, id]
      omega
    · have factor : 2 * C ^ C ≤ (C + 1) ^ C := by
        refine Nat.le_of_mul_le_mul_left ?_ positive
        calc _ = C ^ C * (C + C) := by ring
          _ ≤ _ := pow_mul_add_le C C
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := C) positive)
      calc _ = 2 * C ^ C * P.card := by ring
        _ ≤ (C + 1) ^ C * P.card := Nat.mul_le_mul_right _ factor
        _ ≤ _ := grows C P
  obtain ⟨f, injective, reached⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun s : D × Bool => (spread act)^[C] {s.1}).1 fun s => by
        have cover : s ⊆ s.image Prod.fst ×ˢ Finset.univ := fun p hp =>
          Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
        have same : (s.biUnion fun s : D × Bool => (spread act)^[C] {s.1}) =
            (spread act)^[C] (s.image Prod.fst) := by
          rw [iterate_spread_eq_biUnion, Finset.image_biUnion]
        calc s.card ≤ 2 * (s.image Prod.fst).card := by
              have := Finset.card_le_card cover
              rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at this
          _ ≤ _ := twice _
          _ = _ := by rw [same]
  exact ⟨C, f, injective, fun x b => reached (x, b)⟩

/-- **Few gaps, or two copies of everything.**  Finite parts can be chosen with as small a share
of open calls as one likes exactly when there is no doubling. -/
theorem forall_exists_lt_iff_not_doubling (act : ι → D → D) :
    (∀ c, ∃ P : Finset D, c * (openCalls act P).card < P.card) ↔ ¬ Doubling act := by
  refine ⟨fun small double => ?_, fun none c => ?_⟩
  · obtain ⟨c, bound⟩ := double.exists_card_le
    obtain ⟨P, less⟩ := small c
    exact absurd (bound P) (not_le.2 less)
  · by_contra large
    push Not at large
    exact none (doubling_of_card_le large)

/-- The finite parts with few open calls can be chosen to contain any given elements, unless some
finite part has no open calls at all. -/
theorem exists_lt_containing {act : ι → D → D}
    (small : ∀ c, ∃ P : Finset D, c * (openCalls act P).card < P.card)
    (unfinished : ∀ P : Finset D, P.Nonempty → (openCalls act P).Nonempty)
    (Q : Finset D) (c : ℕ) :
    ∃ P : Finset D, Q ⊆ P ∧ c * (openCalls act P).card < P.card := by
  classical
  obtain ⟨P, less⟩ := small (c + c * (Fintype.card ι * Q.card))
  refine ⟨P ∪ Q, Finset.subset_union_right, ?_⟩
  have some : 1 ≤ (openCalls act P).card :=
    Finset.card_pos.2 (unfinished P (Finset.card_pos.1 (by omega)))
  have calls : openCalls act (P ∪ Q) ⊆ openCalls act P ∪ Finset.univ ×ˢ Q := by
    rintro ⟨i, x⟩ member
    obtain ⟨hx, out⟩ := mem_openCalls.1 member
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ (mem_openCalls.2
        ⟨hx, fun back => out (Finset.mem_union_left _ back)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_univ i, hx⟩)
  have count := (Finset.card_le_card calls).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_univ] at count
  calc c * (openCalls act (P ∪ Q)).card
      ≤ c * ((openCalls act P).card + Fintype.card ι * Q.card) := Nat.mul_le_mul_left c count
    _ = c * (openCalls act P).card + c * (Fintype.card ι * Q.card) * 1 := by ring
    _ ≤ c * (openCalls act P).card +
        c * (Fintype.card ι * Q.card) * (openCalls act P).card :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ some) _
    _ = (c + c * (Fintype.card ι * Q.card)) * (openCalls act P).card := by ring
    _ < P.card := less
    _ ≤ _ := Finset.card_le_card Finset.subset_union_left

end Doubling

/-! ## Events in their order, and their numbers -/

section Events

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A finite nonempty set of sequences of events leaves at least one call for each of its members
open for every kind of event but one, and one more.  With two kinds of events that is more than
half of the calls. -/
theorem card_mul_lt_card_openCalls_cons {P : Finset (List ι)} (nonempty : P.Nonempty) :
    Fintype.card ι * P.card < (openCalls List.cons P).card + P.card := by
  obtain ⟨shortest, member, least⟩ := P.exists_min_image List.length nonempty
  have closed : ((Finset.univ ×ˢ P) \ openCalls List.cons P).card ≤ (P.erase shortest).card := by
    refine Finset.card_le_card_of_injOn (fun call => call.1 :: call.2) ?_ ?_
    · rintro ⟨i, x⟩ h
      obtain ⟨inside, notOpen⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 h)
      have hx := (Finset.mem_product.1 inside).2
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, ?_⟩)
      · rintro same
        have := least x hx
        rw [← same] at this
        exact absurd this (by simp)
      · by_contra out
        exact notOpen (mem_openCalls.2 ⟨hx, out⟩)
    · rintro ⟨i, x⟩ - ⟨j, y⟩ - same
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      rfl
  have all : openCalls List.cons P ⊆ Finset.univ ×ˢ P := Finset.filter_subset _ _
  have split := Finset.card_sdiff_add_card_eq_card all
  rw [Finset.card_product, Finset.card_univ] at split
  rw [Finset.card_erase_of_mem member] at closed
  have := Finset.card_pos.2 nonempty
  omega

/-- One more event of kind `i`. -/
def count (i : ι) (numbers : ι → ℕ) : ι → ℕ :=
  Function.update numbers i (numbers i + 1)

/-- The numbers below `n` leave at most one call in `n` open. -/
theorem card_openCalls_count_mul_le (n : ℕ) :
    (openCalls count (Fintype.piFinset fun _ : ι => Finset.range n)).card * n ≤
      Fintype.card ι * (Fintype.piFinset fun _ : ι => Finset.range n).card := by
  have full : ∀ {i : ι} {f : ι → ℕ},
      (i, f) ∈ openCalls count (Fintype.piFinset fun _ : ι => Finset.range n) →
        (∀ j, f j < n) ∧ f i + 1 = n := by
    intro i f member
    obtain ⟨inside, out⟩ := mem_openCalls.1 member
    have small : ∀ j, f j < n := fun j =>
      Finset.mem_range.1 (Fintype.mem_piFinset.1 inside j)
    refine ⟨small, ?_⟩
    by_contra other
    refine out (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
    by_cases h : j = i
    · subst h
      rw [count, Function.update_self]
      have := small j
      omega
    · rw [count, Function.update_of_ne h]
      exact small j
  have injection := Finset.card_le_card_of_injOn
    (s := openCalls count (Fintype.piFinset fun _ : ι => Finset.range n) ×ˢ Finset.range n)
    (t := Finset.univ ×ˢ Fintype.piFinset fun _ : ι => Finset.range n)
    (fun p => (p.1.1, Function.update p.1.2 p.1.1 p.2)) (by
      rintro ⟨⟨i, f⟩, m⟩ h
      obtain ⟨member, hm⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h)
      refine Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_univ i, Fintype.mem_piFinset.2 fun j => ?_⟩)
      by_cases same : j = i
      · subst same
        simpa using hm
      · simpa [Function.update_of_ne same] using (full member).1 j) (by
      rintro ⟨⟨i, f⟩, m⟩ hf ⟨⟨j, g⟩, l⟩ hg same
      have hf := full (Finset.mem_product.1 (Finset.mem_coe.1 hf)).1
      have hg := full (Finset.mem_product.1 (Finset.mem_coe.1 hg)).1
      obtain ⟨rfl, values⟩ := Prod.mk.inj same
      have number : m = l := by simpa using congrFun values i
      have others : f = g := by
        funext j
        by_cases h : j = i
        · subst h
          have left : f j + 1 = n := hf.2
          have right : g j + 1 = n := hg.2
          omega
        · simpa [Function.update_of_ne h] using congrFun values j
      rw [number, others])
  rwa [Finset.card_product, Finset.card_range, Finset.card_product, Finset.card_univ] at injection

/-- **Numbers of events can be recorded with as small a share of gaps as one likes.** -/
theorem exists_card_openCalls_count_lt (c : ℕ) :
    ∃ P : Finset (ι → ℕ), c * (openCalls count P).card < P.card := by
  refine ⟨Fintype.piFinset fun _ => Finset.range (c * Fintype.card ι + 1), ?_⟩
  have bound := card_openCalls_count_mul_le (ι := ι) (c * Fintype.card ι + 1)
  have positive : 0 < (Fintype.piFinset fun _ : ι => Finset.range (c * Fintype.card ι + 1)).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_pos fun _ _ => by simp
  by_contra large
  push Not at large
  have small := bound.trans (Nat.mul_le_mul_left _ large)
  have none : (openCalls count
      (Fintype.piFinset fun _ : ι => Finset.range (c * Fintype.card ι + 1))).card = 0 := by
    nlinarith
  rw [none] at large
  omega

/-- The order of events of two kinds doubles, their numbers do not. -/
theorem doubling_cons_and_not_doubling_count :
    Doubling (List.cons (α := Bool)) ∧ ¬ Doubling (count (ι := Bool)) := by
  refine ⟨⟨1, fun s => s.2 :: s.1, ?_, fun x b => ?_⟩, ?_⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    rfl
  · exact mem_spread.2 (.inr ⟨b, x, Finset.mem_singleton_self x, rfl⟩)
  · exact (forall_exists_lt_iff_not_doubling _).1 exists_card_openCalls_count_lt

end Events

end Mettapedia.Logic.SaturatedModels.FiniteParts
