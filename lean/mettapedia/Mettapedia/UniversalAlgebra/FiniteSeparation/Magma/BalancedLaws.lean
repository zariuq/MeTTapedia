module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.Range

/-!
# Balanced laws have the finite separation property

A law `l ≈ r` is *balanced* if every variable occurs equally often on both sides
(`leaves l` is a permutation of `leaves r`). Recognizer: sort and compare the leaf lists.

**Theorem** (`balanced_finSep_iff`). If every law of `E` is balanced, then for all terms
`s, t`:  `FinSepM E s t  ↔  ¬ Derives E s t`.

Witness: let `N = max(|s|, |t|)` (size = number of leaves) and `V` the variables of `s, t`.
The carrier is `{⊥} ∪ {[u] : |u| ≤ N, vars(u) ⊆ V}`, classes of the free algebra; the
product of two classes is their product class when the sizes add up to at most `N`, and `⊥`
otherwise. Balanced derivations preserve the multiset of leaves, so size and variables are
class invariants and the operation is well defined; every law holds for all assignments,
including those that hit `⊥` (both sides overflow together, because both sides have the
same leaves). Size of the witness: one plus the number of classes of terms with at most
`N` leaves over `|V|` variables.

The same invariant makes each class finite, so `Derives E` is decidable for balanced `E`
(enumerate the class of `s` among terms with the same leaves); that algorithm is not
formalized here.

Balance is needed (`Encodings.ExchangeRules.balanced_needed`): the one-variable translation of the exchange system is
regular (both sides have the same variable) but not balanced, and the equivalence fails:
`b(a(x)) ≈ x` is not derivable, yet no finite model separates it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.BalancedLaws

def leaves : MagmaTerm → List ℕ
  | .var n => [n]
  | .ap a b => leaves a ++ leaves b

def size (t : MagmaTerm) : ℕ := (leaves t).length

theorem size_ap (a b : MagmaTerm) : size (.ap a b) = size a + size b := by
  simp [size, leaves]

theorem size_pos : ∀ t : MagmaTerm, 1 ≤ size t
  | .var _ => by simp [size, leaves]
  | .ap a b => by have := size_pos a; rw [size_ap]; omega

/-- Every law has the same leaves, up to order, on both sides. -/
def Balanced (E : List (MagmaTerm × MagmaTerm)) : Prop := ∀ r ∈ E, (leaves r.1).Perm (leaves r.2)

instance (E : List (MagmaTerm × MagmaTerm)) : Decidable (Balanced E) := by
  unfold Balanced
  infer_instance

theorem leaves_subst (σ : ℕ → MagmaTerm) :
    ∀ t : MagmaTerm, leaves (t.subst σ) = (leaves t).flatMap (fun n => leaves (σ n))
  | .var n => by simp [MagmaTerm.subst, leaves]
  | .ap a b => by simp [MagmaTerm.subst, leaves, leaves_subst σ a, leaves_subst σ b, List.flatMap_append]

variable {E : List (MagmaTerm × MagmaTerm)}

/-- Balanced derivations preserve the multiset of leaves. -/
theorem derives_perm (hB : Balanced E) {s t : MagmaTerm} (h : Derives E s t) :
    (leaves s).Perm (leaves t) := by
  induction h with
  | ax hr σ => rw [leaves_subst, leaves_subst]; exact (hB _ hr).flatMap_right _
  | refl => exact List.Perm.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => exact ih1.append ih2

/-- Substituting derivably equal terms at the leaves gives derivably equal results. -/
theorem derives_subst_on {σ τ : ℕ → MagmaTerm} : ∀ t : MagmaTerm, (∀ n ∈ leaves t, Derives E (σ n) (τ n)) →
    Derives E (t.subst σ) (t.subst τ)
  | .var n, h => h n (by simp [leaves])
  | .ap a b, h => Derives.cong (derives_subst_on a (fun n hn => h n (by simp [leaves, hn])))
      (derives_subst_on b (fun n hn => h n (by simp [leaves, hn])))

/-- Size is a class invariant. -/
def csize (hB : Balanced E) : FreeE E → ℕ :=
  Quotient.lift size (fun _ _ h => (derives_perm hB h).length_eq)

theorem csize_cls (hB : Balanced E) (u : MagmaTerm) : csize hB (cls E u) = size u := rfl

/-! ## The truncation model -/

/-- Terms with at most `N` leaves, all in `V`. -/
def Bnd (N : ℕ) (V : Finset ℕ) : Set MagmaTerm := {u | size u ≤ N ∧ ∀ n ∈ leaves u, n ∈ V}

theorem bnd_finite (V : Finset ℕ) : ∀ N, (Bnd N V).Finite
  | 0 => Set.finite_empty.subset (fun u hu => absurd hu.1 (by have := size_pos u; omega))
  | N + 1 => by
      refine ((V.finite_toSet.image MagmaTerm.var).union
        ((bnd_finite V N).image2 MagmaTerm.ap (bnd_finite V N))).subset ?_
      intro u hu
      obtain ⟨hs, hl⟩ := hu
      cases u with
      | var n => exact Or.inl ⟨n, hl n (by simp [leaves]), rfl⟩
      | ap a b =>
          right
          have ha := size_pos a
          have hb := size_pos b
          rw [size_ap] at hs
          refine ⟨a, ⟨by omega, fun n hn => hl n (by simp [leaves, hn])⟩, b,
            ⟨by omega, fun n hn => hl n (by simp [leaves, hn])⟩, rfl⟩

/-- Classes of bounded terms. -/
abbrev TQ (E : List (MagmaTerm × MagmaTerm)) (N : ℕ) (V : Finset ℕ) : Type := ↥(cls E '' Bnd N V)

instance (N : ℕ) (V : Finset ℕ) : Finite (TQ E N V) :=
  ((bnd_finite V N).image (cls E)).to_subtype

theorem csize_le (hB : Balanced E) {N : ℕ} {V : Finset ℕ} (x : TQ E N V) : csize hB x.1 ≤ N := by
  obtain ⟨u, hu, hx⟩ := x.2
  rw [← hx, csize_cls]
  exact hu.1

theorem mem_op (hB : Balanced E) {N : ℕ} {V : Finset ℕ} {x y : FreeE E}
    (hx : x ∈ cls E '' Bnd N V) (hy : y ∈ cls E '' Bnd N V) (h : csize hB x + csize hB y ≤ N) :
    freeOp E x y ∈ cls E '' Bnd N V := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨.ap u v, ⟨?_, ?_⟩, rfl⟩
  · rw [size_ap]; simpa [csize_cls] using h
  · intro n hn
    simp only [leaves, List.mem_append] at hn
    rcases hn with hn | hn
    exacts [hu.2 n hn, hv.2 n hn]

/-- The truncated product; `none` is the overflow element `⊥`. -/
def tqOp (hB : Balanced E) (N : ℕ) (V : Finset ℕ) :
    Option (TQ E N V) → Option (TQ E N V) → Option (TQ E N V)
  | some x, some y =>
      if h : csize hB x.1 + csize hB y.1 ≤ N then some ⟨freeOp E x.1 y.1, mem_op hB x.2 y.2 h⟩
      else none
  | _, _ => none

theorem tqOp_some (hB : Balanced E) {N : ℕ} {V : Finset ℕ} (x y : TQ E N V)
    (h : csize hB x.1 + csize hB y.1 ≤ N) :
    tqOp hB N V (some x) (some y) = some ⟨freeOp E x.1 y.1, mem_op hB x.2 y.2 h⟩ := by
  simp [tqOp, h]

theorem tqOp_big (hB : Balanced E) {N : ℕ} {V : Finset ℕ} (x y : TQ E N V)
    (h : ¬ (csize hB x.1 + csize hB y.1 ≤ N)) : tqOp hB N V (some x) (some y) = none := by
  simp [tqOp, h]

/-- Representatives of an assignment. -/
noncomputable def θof {N : ℕ} {V : Finset ℕ} (γ : ℕ → Option (TQ E N V)) (n : ℕ) : MagmaTerm :=
  match γ n with
  | some x => x.1.out
  | none => .var 0

theorem eval_good (hB : Balanced E) {N : ℕ} {V : Finset ℕ} (γ : ℕ → Option (TQ E N V)) :
    ∀ t : MagmaTerm, (∀ n ∈ leaves t, (γ n).isSome) → size (t.subst (θof γ)) ≤ N →
      ∃ q, t.eval (tqOp hB N V) γ = some q ∧ q.1 = cls E (t.subst (θof γ))
  | .var n, hd, _ => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hd n (by simp [leaves]))
      refine ⟨x, hx, ?_⟩
      simp only [MagmaTerm.subst, θof, hx]
      exact (Quotient.out_eq _).symm
  | .ap a b, hd, hs => by
      simp only [MagmaTerm.subst] at hs ⊢
      rw [size_ap] at hs
      have ha := size_pos (a.subst (θof γ))
      have hb := size_pos (b.subst (θof γ))
      obtain ⟨qa, hqa, hqa'⟩ := eval_good hB γ a (fun n hn => hd n (by simp [leaves, hn])) (by omega)
      obtain ⟨qb, hqb, hqb'⟩ := eval_good hB γ b (fun n hn => hd n (by simp [leaves, hn])) (by omega)
      have hsum : csize hB qa.1 + csize hB qb.1 ≤ N := by rw [hqa', hqb', csize_cls, csize_cls]; omega
      refine ⟨⟨freeOp E qa.1 qb.1, mem_op hB qa.2 qb.2 hsum⟩, ?_, ?_⟩
      · simp only [MagmaTerm.eval, hqa, hqb]
        exact tqOp_some hB qa qb hsum
      · show freeOp E qa.1 qb.1 = _
        rw [hqa', hqb']
        rfl

theorem eval_bad (hB : Balanced E) {N : ℕ} {V : Finset ℕ} (γ : ℕ → Option (TQ E N V)) :
    ∀ t : MagmaTerm, ¬ ((∀ n ∈ leaves t, (γ n).isSome) ∧ size (t.subst (θof γ)) ≤ N) →
      t.eval (tqOp hB N V) γ = none
  | .var n, h => by
      cases hx : γ n with
      | none => exact hx
      | some x =>
          exfalso
          apply h
          refine ⟨fun m hm => by simp [leaves] at hm; subst hm; simp [hx], ?_⟩
          have : csize hB (cls E (θof γ n)) ≤ N := by
            have hout : cls E x.1.out = x.1 := Quotient.out_eq _
            simp only [θof, hx]
            rw [hout]
            exact csize_le hB x
          simpa [MagmaTerm.subst, csize_cls] using this
  | .ap a b, h => by
      by_cases hga : (∀ n ∈ leaves a, (γ n).isSome) ∧ size (a.subst (θof γ)) ≤ N
      · by_cases hgb : (∀ n ∈ leaves b, (γ n).isSome) ∧ size (b.subst (θof γ)) ≤ N
        · obtain ⟨qa, hqa, hqa'⟩ := eval_good hB γ a hga.1 hga.2
          obtain ⟨qb, hqb, hqb'⟩ := eval_good hB γ b hgb.1 hgb.2
          have hbig : ¬ (csize hB qa.1 + csize hB qb.1 ≤ N) := by
            rw [hqa', hqb', csize_cls, csize_cls]
            intro hle
            apply h
            refine ⟨fun n hn => ?_, ?_⟩
            · simp only [leaves, List.mem_append] at hn
              rcases hn with hn | hn
              exacts [hga.1 n hn, hgb.1 n hn]
            · simpa [MagmaTerm.subst, size_ap] using hle
          simp only [MagmaTerm.eval, hqa, hqb]
          exact tqOp_big hB qa qb hbig
        · simp only [MagmaTerm.eval, eval_bad hB γ b hgb]
          cases a.eval (tqOp hB N V) γ <;> rfl
      · simp only [MagmaTerm.eval, eval_bad hB γ a hga, tqOp]

/-- The truncation satisfies every balanced law, for all assignments. -/
theorem tq_models (hB : Balanced E) (N : ℕ) (V : Finset ℕ) : MModels (tqOp hB N V) E := by
  intro r hr γ
  have hp := hB r hr
  have hsz : size (r.1.subst (θof γ)) = size (r.2.subst (θof γ)) := by
    simp only [size, leaves_subst]
    exact (hp.flatMap_right _).length_eq
  have hdef : (∀ n ∈ leaves r.1, (γ n).isSome) ↔ (∀ n ∈ leaves r.2, (γ n).isSome) :=
    ⟨fun h n hn => h n (hp.mem_iff.mpr hn), fun h n hn => h n (hp.mem_iff.mp hn)⟩
  by_cases hg : (∀ n ∈ leaves r.1, (γ n).isSome) ∧ size (r.1.subst (θof γ)) ≤ N
  · obtain ⟨q1, h1, h1'⟩ := eval_good hB γ r.1 hg.1 hg.2
    obtain ⟨q2, h2, h2'⟩ := eval_good hB γ r.2 (hdef.mp hg.1) (hsz ▸ hg.2)
    rw [h1, h2]
    congr 1
    apply Subtype.ext
    rw [h1', h2']
    exact Quotient.sound (Derives.ax hr _)
  · have hg2 : ¬ ((∀ n ∈ leaves r.2, (γ n).isSome) ∧ size (r.2.subst (θof γ)) ≤ N) :=
      fun h => hg ⟨hdef.mpr h.1, hsz ▸ h.2⟩
    rw [eval_bad hB γ r.1 hg, eval_bad hB γ r.2 hg2]

/-- A finite model of balanced laws `E` separates `s` and `t` exactly if `E` does not derive
`s ≈ t`. -/
theorem balanced_finSep_iff (hB : Balanced E) (s t : MagmaTerm) : FinSepM E s t ↔ ¬ Derives E s t := by
  constructor
  · rintro ⟨M, hM, op, hE, γ, hne⟩ hd
    exact hne (sound hd op hE γ)
  · intro hnd
    let N := max (size s) (size t)
    let V : Finset ℕ := (leaves s ++ leaves t).toFinset
    have hN : 1 ≤ N := le_trans (size_pos s) (le_max_left _ _)
    let γ : ℕ → Option (TQ E N V) := fun n =>
      if h : n ∈ V then some ⟨cls E (.var n), .var n, ⟨by simpa [size, leaves] using hN,
        fun m hm => by simp [leaves] at hm; subst hm; exact h⟩, rfl⟩ else none
    have hθ : ∀ n ∈ V, Derives E (θof γ n) (.var n) := by
      intro n hn
      simp only [θof, γ, dite_eq_left hn]
      exact Quotient.exact (Quotient.out_eq (cls E (MagmaTerm.var n)))
    have hsize1 : ∀ n ∈ V, size (θof γ n) = 1 := by
      intro n hn
      show (leaves (θof γ n)).length = 1
      rw [(derives_perm hB (hθ n hn)).length_eq]
      rfl
    have key : ∀ u : MagmaTerm, (∀ n ∈ leaves u, n ∈ V) → size u ≤ N →
        ∃ q, u.eval (tqOp hB N V) γ = some q ∧ q.1 = cls E u := by
      intro u hu hsu
      have hs : size (u.subst (θof γ)) = size u := by
        simp only [size, leaves_subst, List.length_flatMap]
        have hmap : (leaves u).map (fun a => (leaves (θof γ a)).length) = (leaves u).map (fun _ => 1) :=
          List.map_congr_left (fun n hn => by have := hsize1 n (hu n hn); simpa [size] using this)
        rw [hmap]
        simp
      obtain ⟨q, hq, hq'⟩ := eval_good hB γ u (fun n hn => by simp [γ, hu n hn]) (hs ▸ hsu)
      refine ⟨q, hq, ?_⟩
      rw [hq']
      apply Quotient.sound
      have := derives_subst_on (σ := θof γ) (τ := MagmaTerm.var) u (fun n hn => hθ n (hu n hn))
      rwa [subst_var] at this
    obtain ⟨qs, hqs, hqs'⟩ := key s (fun n hn => by simp [V, hn]) (le_max_left _ _)
    obtain ⟨qt, hqt, hqt'⟩ := key t (fun n hn => by simp [V, hn]) (le_max_right _ _)
    refine ⟨Option (TQ E N V), inferInstance, tqOp hB N V, tq_models hB N V, γ, ?_⟩
    rw [hqs, hqt]
    intro heq
    apply hnd
    have := congrArg Subtype.val (Option.some.inj heq)
    rw [hqs', hqt'] at this
    exact Quotient.exact this

/-- Linear (no variable repeated on a side) and regular (same variables on both sides) laws are
balanced, so the theorem above covers them. -/
theorem balanced_of_linear_regular (l r : MagmaTerm) (hl : (leaves l).Nodup) (hr : (leaves r).Nodup)
    (hreg : ∀ x, x ∈ leaves l ↔ x ∈ leaves r) : (leaves l).Perm (leaves r) :=
  (List.perm_ext_iff_of_nodup hl hr).mpr hreg

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.BalancedLaws
