module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryWithConstants
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Logic.Equiv.Fintype

/-!
# Free groups are residually finite

Mathlib has the class `ResiduallyFinite` and its closure properties, but not this instance.
Elementary proof: write `g ≠ 1` as its reduced word `l₀ ⋯ l_{ℓ-1}`. On the points `0, …, ℓ`,
letter `lᵢ = x^{±1}` asks the permutation of `x` to send `i+1` to `i` (for `x`) or `i` to `i+1`
(for `x⁻¹`). Reducedness (no `x x⁻¹`, no `x⁻¹ x`) makes these requests a partial injection for
each generator; extend it to a permutation (`Equiv.extendSubtype`). Then `g` sends `ℓ` to `0`.

Also: residual finiteness passes to groups with an injective homomorphism into a residually finite
group, and to groups with a residually finite subgroup of finite index; and `ResiduallyFinite`
implies the `ResFin` of `CombLaws.Basics`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.FreeGroups

open Group

/-- A partial injection of `Fin n` extends to a permutation. -/
theorem exists_perm_extending {n : ℕ} (f : Fin n → Option (Fin n))
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a c, f a = some c → σ a = c := by
  classical
  let p : Fin n → Prop := fun a => (f a).isSome
  let q : Fin n → Prop := fun c => ∃ a, f a = some c
  have key : ∀ a : {a // p a}, ∃ c, f a.1 = some c := fun a => Option.isSome_iff_exists.1 a.2
  let g : {a // p a} → {c // q c} := fun a =>
    ⟨Classical.choose (key a), a.1, Classical.choose_spec (key a)⟩
  have hg : ∀ a : {a // p a}, f a.1 = some (g a).1 := fun a => Classical.choose_spec (key a)
  have ginj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply hinj a.1 b.1 (g a).1 (hg a)
    rw [h]
    exact hg b
  have gsurj : Function.Surjective g := by
    rintro ⟨c, a, ha⟩
    have hpa : p a := by simp [p, ha]
    refine ⟨⟨a, hpa⟩, Subtype.ext ?_⟩
    have := hg ⟨a, hpa⟩
    rw [ha] at this
    exact (Option.some_injective _ this).symm
  let e := Equiv.ofBijective g ⟨ginj, gsurj⟩
  refine ⟨e.extendSubtype, fun a c hac => ?_⟩
  have hpa : p a := by simp [p, hac]
  rw [Equiv.extendSubtype_apply_of_mem e a hpa]
  have := hg ⟨a, hpa⟩
  rw [hac] at this
  exact (Option.some_injective _ this).symm

variable {α : Type}

theorem getElem_of_getElem? {L : List (α × Bool)} {i : ℕ} {v : α × Bool} (h : L[i]? = some v) :
    ∃ hi : i < L.length, L[i] = v :=
  List.getElem?_eq_some_iff.1 h

/-- Permutations of `{0, …, ℓ}` in which every letter of a reduced word moves `i+1` to `i`. -/
theorem exists_word_perm [DecidableEq α] (L : List (α × Bool)) (hred : FreeGroup.IsReduced L) :
    ∃ σ : α → Equiv.Perm (Fin (L.length + 1)), ∀ i (hi : i < L.length),
      (cond L[i].2 (σ L[i].1) (σ L[i].1)⁻¹) ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ := by
  classical
  -- adjacent letters with the same generator have the same sign
  have adj : ∀ i j (hj : j < L.length) (e : j = i + 1), L[i].1 = L[j].1 → L[i].2 = L[j].2 := by
    intro i j hj e
    subst e
    exact List.IsChain.getElem hred i hj
  -- a reduced word has no adjacent `(x, false), (x, true)` or `(x, true), (x, false)`
  have noflip : ∀ x i j (hi : i < L.length) (hj : j < L.length), j = i + 1 →
      L[i] = (x, false) → L[j] = (x, true) → False := by
    intro x i j hi hj e h1 h2
    have := adj i j hj e (by rw [h1, h2])
    rw [h1, h2] at this
    simp at this
  have noflip' : ∀ x i j (hi : i < L.length) (hj : j < L.length), j = i + 1 →
      L[i] = (x, true) → L[j] = (x, false) → False := by
    intro x i j hi hj e h1 h2
    have := adj i j hj e (by rw [h1, h2])
    rw [h1, h2] at this
    simp at this
  let f : α → Fin (L.length + 1) → Option (Fin (L.length + 1)) := fun x q =>
    if hp : 1 ≤ q.val ∧ L[q.val - 1]? = some (x, true) then some ⟨q.val - 1, by omega⟩
    else if hn : L[q.val]? = some (x, false) then
      some ⟨q.val + 1, by have := (getElem_of_getElem? hn).1; omega⟩
    else none
  have fchar : ∀ x q c, f x q = some c →
      (1 ≤ q.val ∧ L[q.val - 1]? = some (x, true) ∧ c.val = q.val - 1) ∨
      (L[q.val]? = some (x, false) ∧ c.val = q.val + 1) := by
    intro x q c h
    by_cases hp : 1 ≤ q.val ∧ L[q.val - 1]? = some (x, true)
    · simp only [f, hp, and_self, ↓reduceDIte, Option.some.injEq] at h
      exact Or.inl ⟨hp.1, hp.2, by rw [← h]⟩
    · by_cases hn : L[q.val]? = some (x, false)
      · simp only [f, hp, hn, ↓reduceDIte, Option.some.injEq] at h
        exact Or.inr ⟨hn, by rw [← h]⟩
      · simp [f, hp, hn] at h
  have finj : ∀ x a b c, f x a = some c → f x b = some c → a = b := by
    intro x a b c ha hb
    rcases fchar x a c ha with ⟨a1, a2, a3⟩ | ⟨a2, a3⟩ <;>
      rcases fchar x b c hb with ⟨b1, b2, b3⟩ | ⟨b2, b3⟩
    · exact Fin.ext (by omega)
    · exfalso
      obtain ⟨ha', ha''⟩ := getElem_of_getElem? a2
      obtain ⟨hb', hb''⟩ := getElem_of_getElem? b2
      exact noflip x b.val (a.val - 1) hb' ha' (by omega) hb'' ha''
    · exfalso
      obtain ⟨ha', ha''⟩ := getElem_of_getElem? a2
      obtain ⟨hb', hb''⟩ := getElem_of_getElem? b2
      exact noflip x a.val (b.val - 1) ha' hb' (by omega) ha'' hb''
    · exact Fin.ext (by omega)
  choose σ hσ using fun x => exists_perm_extending (f x) (finj x)
  refine ⟨σ, fun i hi => ?_⟩
  have hLi : L[i] = (L[i].1, L[i].2) := rfl
  cases hb : L[i].2
  · -- letter `x⁻¹`: the permutation of `x` sends `i` to `i+1`
    have hn : L[i]? = some (L[i].1, false) := by
      rw [List.getElem?_eq_getElem hi, hLi, hb]
    have hp : ¬ (1 ≤ i ∧ L[i - 1]? = some (L[i].1, true)) := by
      rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := getElem_of_getElem? h2
      exact noflip' L[i].1 (i - 1) i h3 hi (by omega) h4 (by rw [hLi, hb])
    have hfx : f L[i].1 ⟨i, by omega⟩ = some ⟨i + 1, by omega⟩ := by
      simp only [f, hp, hn, ↓reduceDIte]
    have := hσ _ _ _ hfx
    simp only [Bool.cond_false]
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact this.symm
  · -- letter `x`: the permutation of `x` sends `i+1` to `i`
    have hp : 1 ≤ i + 1 ∧ L[i + 1 - 1]? = some (L[i].1, true) := by
      refine ⟨by omega, ?_⟩
      rw [show i + 1 - 1 = i by omega, List.getElem?_eq_getElem hi, hLi, hb]
    have hfx : f L[i].1 ⟨i + 1, by omega⟩ = some ⟨i, by omega⟩ := by
      simp only [f, hp, and_self, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by simp)
    simp only [Bool.cond_true]
    exact hσ _ _ _ hfx

/-- A product of permutations moving a path backwards: if the `i`-th factor sends point `o+i+1`
to `o+i`, the product sends `o + length` to `o`. -/
theorem prod_path {n : ℕ} (pt : ℕ → Fin n) : ∀ (P : List (Equiv.Perm (Fin n))) (o : ℕ),
    (∀ i (hi : i < P.length), P[i] (pt (o + i + 1)) = pt (o + i)) →
    P.prod (pt (o + P.length)) = pt o
  | [], o, _ => by simp
  | p :: P, o, h => by
      rw [List.prod_cons, Equiv.Perm.mul_apply]
      have ih := prod_path pt P (o + 1) (fun i hi => by
        have := h (i + 1) (by simp only [List.length_cons]; omega)
        rw [List.getElem_cons_succ] at this
        rwa [show o + 1 + i + 1 = o + (i + 1) + 1 by omega, show o + 1 + i = o + (i + 1) by omega])
      rw [show o + (p :: P).length = o + 1 + P.length by simp only [List.length_cons]; omega, ih]
      have := h 0 (by simp)
      simpa using this

/-- Free groups are residually finite. -/
theorem freeGroup_residuallyFinite (α : Type) : ResiduallyFinite (FreeGroup α) := by
  classical
  apply residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  have hred : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  have hne : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.1 h)
  obtain ⟨σ, hσ⟩ := exists_word_perm g.toWord hred
  refine ⟨Equiv.Perm (Fin (g.toWord.length + 1)), inferInstance, inferInstance,
    FreeGroup.lift σ, fun h1 => ?_⟩
  have hg' : FreeGroup.lift σ g =
      (g.toWord.map fun x => cond x.2 (σ x.1) (σ x.1)⁻¹).prod := by
    rw [show FreeGroup.lift σ g = FreeGroup.lift σ (FreeGroup.mk g.toWord) by
      rw [FreeGroup.mk_toWord]]
    exact FreeGroup.lift_mk
  let pt : ℕ → Fin (g.toWord.length + 1) := fun j =>
    ⟨min j g.toWord.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hpath := prod_path pt (g.toWord.map fun x => cond x.2 (σ x.1) (σ x.1)⁻¹) 0
    (fun i hi => by
      rw [List.getElem_map]
      have hi' : i < g.toWord.length := by simpa using hi
      have e1 : pt (0 + i + 1) = ⟨i + 1, by omega⟩ := Fin.ext (by simp [pt]; omega)
      have e2 : pt (0 + i) = ⟨i, by omega⟩ := Fin.ext (by simp [pt]; omega)
      rw [e1, e2]
      exact hσ i hi')
  rw [List.length_map, ← hg', h1] at hpath
  have := congrArg Fin.val hpath
  simp only [Equiv.Perm.coe_one, id_eq, pt, Nat.zero_add, min_self, Nat.zero_min] at this
  exact hne (List.eq_nil_of_length_eq_zero this)

instance (α : Type) : ResiduallyFinite (FreeGroup α) := freeGroup_residuallyFinite α

/-! ## Transfer lemmas -/

/-- Residual finiteness pulls back along injective homomorphisms. -/
theorem residuallyFinite_of_injective {G H : Type} [Group G] [Group H] [ResiduallyFinite H]
    (f : G →* H) (hf : Function.Injective f) : ResiduallyFinite G := by
  rw [residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  obtain ⟨M, hM, hgM⟩ := residuallyFinite_iff_exists_finiteIndex.1 ‹_› (f g)
    (by rwa [ne_eq, map_eq_one_iff f hf])
  exact ⟨M.comap f, inferInstance, hgM⟩

/-- A group with a residually finite subgroup of finite index is residually finite. -/
theorem residuallyFinite_of_finiteIndex {G : Type} [Group G] (K : Subgroup G) [hK : K.FiniteIndex]
    [ResiduallyFinite K] : ResiduallyFinite G := by
  rw [residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  by_cases hgK : g ∈ K
  · obtain ⟨M, hM, hgM⟩ := residuallyFinite_iff_exists_finiteIndex.1 ‹ResiduallyFinite K›
      ⟨g, hgK⟩ (fun h => hg (congrArg Subtype.val h))
    refine ⟨M.map K.subtype, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hM.index_ne_zero hK.index_ne_zero
    · rintro ⟨x, hx, hxg⟩
      apply hgM
      have : x = ⟨g, hgK⟩ := Subtype.ext hxg
      rwa [← this]
  · exact ⟨K, hK, hgK⟩

/-- `ResiduallyFinite` gives the finite separating quotients of `CombLaws.ResFin`. -/
theorem resFin_of_residuallyFinite (H : Type) [Group H] [ResiduallyFinite H] :
    CombLaws.ResFin H := by
  intro g hg
  obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_notMem g hg
  refine ⟨H ⧸ N.toSubgroup, inferInstance, inferInstance, QuotientGroup.mk' N.toSubgroup, ?_⟩
  rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.FreeGroups
