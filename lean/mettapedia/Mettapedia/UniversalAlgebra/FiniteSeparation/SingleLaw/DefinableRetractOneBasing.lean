module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Variables

/-!
# One law instead of finitely many, on a definable part

Tarski packed the laws of a group or a ring into one equation, with the help of an equation for
division. On a whole carrier this excludes absorbing elements (`Encodings.DivisionOneBasing`). Here
the equation is required only on the values of

    r(x) := (x ⋆ x) ⋆ (x ⋆ x).

The Boolean operations `sh a b := r (a ⋆ b)`, `not`, `and`, `or`, `xor` and `one` all have `r`
outermost, so this part is closed under them in every magma.

**Theorem** (`tarskiOneLaw_iff`). Let `E` be a finite list of equations whose sides have `r`
outermost. A magma satisfies the single law `tarskiOneLaw E` if and only if `xor` satisfies Tarski's
equation on the definable part, `a ∧ 1 = a` holds there, `a ∧ 0` does not depend on `a`, and every
equation of `E` holds.

The construction follows Tarski's Theorem 5 and Corollary 10 as presented by McNulty (2003, pp.
7–12).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.DefinableRetractOneBasing

open Magma.Variables Magma

/-! ## 1. Retract `r` and derived Boolean-ring combinators -/

/-- The definable retract term `r(t) = (t ⋆ t) ⋆ (t ⋆ t)`. -/
def rT (t : MagmaTerm) : MagmaTerm := .ap (.ap t t) (.ap t t)

/-- Sheffer stroke projected into `im(r)`: `sh(a, b) = r(a ⋆ b)`. -/
def shT (a b : MagmaTerm) : MagmaTerm := rT (.ap a b)

/-- Negation on `im(r)`: `not(a) = sh(a, a)`. -/
def notT (a : MagmaTerm) : MagmaTerm := shT a a

/-- Meet on `im(r)`: `and(a, b) = not(sh(a, b))`. -/
def andT (a b : MagmaTerm) : MagmaTerm := notT (shT a b)

/-- Join on `im(r)`: `or(a, b) = sh(not(a), not(b))`. -/
def orT (a b : MagmaTerm) : MagmaTerm := shT (notT a) (notT b)

/-- Inner preimage of `xor(a, b)` before the outermost `r`. -/
def xorInnerT (a b : MagmaTerm) : MagmaTerm :=
  .ap (shT a (shT a b)) (shT b (shT a b))

/-- Symmetric difference (right subtraction/division) on `im(r)`. -/
def xorT (a b : MagmaTerm) : MagmaTerm := rT (xorInnerT a b)

/-- Inner preimage of `one(u)` before the outermost `r`. -/
def oneInnerT (u : MagmaTerm) : MagmaTerm := .ap u (notT u)

/-- Constant `1` term on `im(r)`: `one(u) = sh(u, not(u)) = r(oneInner(u))`. -/
def oneT (u : MagmaTerm) : MagmaTerm := rT (oneInnerT u)

/-- Semantic retract and Boolean-ring term operations in any magma `(M, op)`. -/
def rEval {M : Type} (op : M → M → M) (x : M) : M := op (op x x) (op x x)

def shEval {M : Type} (op : M → M → M) (x y : M) : M := rEval op (op x y)

def notEval {M : Type} (op : M → M → M) (x : M) : M := shEval op x x

def andEval {M : Type} (op : M → M → M) (x y : M) : M := notEval op (shEval op x y)

def orEval {M : Type} (op : M → M → M) (x y : M) : M := shEval op (notEval op x) (notEval op y)

def xorInnerEval {M : Type} (op : M → M → M) (x y : M) : M :=
  op (shEval op x (shEval op x y)) (shEval op y (shEval op x y))

def xorEval {M : Type} (op : M → M → M) (x y : M) : M := rEval op (xorInnerEval op x y)

def oneInnerEval {M : Type} (op : M → M → M) (u : M) : M := op u (notEval op u)

def oneEval {M : Type} (op : M → M → M) (u : M) : M := rEval op (oneInnerEval op u)

/-- The definable retract subset `B = Set.range (rEval op)`. -/
def Retract {M : Type} (op : M → M → M) : Set M := Set.range (rEval op)

theorem eval_rT {M : Type} (op : M → M → M) (γ : ℕ → M) (t : MagmaTerm) :
    (rT t).eval op γ = rEval op (t.eval op γ) := rfl

theorem eval_shT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (shT a b).eval op γ = shEval op (a.eval op γ) (b.eval op γ) := rfl

theorem eval_notT {M : Type} (op : M → M → M) (γ : ℕ → M) (a : MagmaTerm) :
    (notT a).eval op γ = notEval op (a.eval op γ) := rfl

theorem eval_andT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (andT a b).eval op γ = andEval op (a.eval op γ) (b.eval op γ) := rfl

theorem eval_orT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (orT a b).eval op γ = orEval op (a.eval op γ) (b.eval op γ) := rfl

theorem eval_xorT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (xorT a b).eval op γ = xorEval op (a.eval op γ) (b.eval op γ) := rfl

theorem eval_oneT {M : Type} (op : M → M → M) (γ : ℕ → M) (u : MagmaTerm) :
    (oneT u).eval op γ = oneEval op (u.eval op γ) := rfl

theorem rEval_mem {M : Type} (op : M → M → M) (x : M) : rEval op x ∈ Retract op := ⟨x, rfl⟩

theorem shEval_mem {M : Type} (op : M → M → M) (x y : M) : shEval op x y ∈ Retract op := ⟨op x y, rfl⟩

theorem notEval_mem {M : Type} (op : M → M → M) (x : M) : notEval op x ∈ Retract op := shEval_mem op x x

theorem andEval_mem {M : Type} (op : M → M → M) (x y : M) : andEval op x y ∈ Retract op := notEval_mem op _

theorem orEval_mem {M : Type} (op : M → M → M) (x y : M) : orEval op x y ∈ Retract op := shEval_mem op _ _

theorem xorEval_mem {M : Type} (op : M → M → M) (x y : M) : xorEval op x y ∈ Retract op :=
  ⟨xorInnerEval op x y, rfl⟩

theorem oneEval_mem {M : Type} (op : M → M → M) (u : M) : oneEval op u ∈ Retract op :=
  ⟨oneInnerEval op u, rfl⟩

/-- `InRetract t` means `t` always evaluates into `Retract op` in every magma. -/
def InRetract (t : MagmaTerm) : Prop :=
  ∀ {M : Type} (op : M → M → M) (γ : ℕ → M), t.eval op γ ∈ Retract op

theorem inRetract_rT (t : MagmaTerm) : InRetract (rT t) := fun op _ => rEval_mem op _

theorem inRetract_shT (a b : MagmaTerm) : InRetract (shT a b) := fun op _ => shEval_mem op _ _

theorem inRetract_notT (a : MagmaTerm) : InRetract (notT a) := fun op _ => notEval_mem op _

theorem inRetract_andT (a b : MagmaTerm) : InRetract (andT a b) := fun op _ => andEval_mem op _ _

theorem inRetract_orT (a b : MagmaTerm) : InRetract (orT a b) := fun op _ => orEval_mem op _ _

theorem inRetract_xorT (a b : MagmaTerm) : InRetract (xorT a b) := fun op _ => xorEval_mem op _ _

theorem inRetract_oneT (u : MagmaTerm) : InRetract (oneT u) := fun op _ => oneEval_mem op _

theorem varsIn_rT {lo hi : ℕ} {t : MagmaTerm} (ht : varsIn lo hi t) : varsIn lo hi (rT t) :=
  ⟨⟨ht, ht⟩, ⟨ht, ht⟩⟩

theorem varsIn_shT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (shT a b) := varsIn_rT ⟨ha, hb⟩

theorem varsIn_notT {lo hi : ℕ} {a : MagmaTerm} (ha : varsIn lo hi a) : varsIn lo hi (notT a) :=
  varsIn_shT ha ha

theorem varsIn_andT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (andT a b) := varsIn_notT (varsIn_shT ha hb)

theorem varsIn_orT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (orT a b) := varsIn_shT (varsIn_notT ha) (varsIn_notT hb)

theorem varsIn_xorT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (xorT a b) :=
  varsIn_rT ⟨varsIn_shT ha (varsIn_shT ha hb), varsIn_shT hb (varsIn_shT ha hb)⟩

theorem varsIn_oneT {lo hi : ℕ} {u : MagmaTerm} (hu : varsIn lo hi u) : varsIn lo hi (oneT u) :=
  varsIn_rT ⟨hu, varsIn_notT hu⟩

theorem occurs_rT (t : MagmaTerm) (n : ℕ) : (rT t).occurs n = t.occurs n := by
  simp [rT, MagmaTerm.occurs]

theorem occurs_shT (a b : MagmaTerm) (n : ℕ) : (shT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp [shT, occurs_rT, MagmaTerm.occurs]

theorem occurs_notT (a : MagmaTerm) (n : ℕ) : (notT a).occurs n = a.occurs n := by
  simp [notT, occurs_shT]

theorem occurs_andT (a b : MagmaTerm) (n : ℕ) : (andT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp [andT, occurs_notT, occurs_shT]

theorem occurs_orT (a b : MagmaTerm) (n : ℕ) : (orT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp [orT, occurs_shT, occurs_notT]

theorem occurs_xorT (a b : MagmaTerm) (n : ℕ) : (xorT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp only [xorT, xorInnerT, occurs_rT, MagmaTerm.occurs, occurs_shT]
  cases a.occurs n <;> cases b.occurs n <;> rfl

theorem occurs_oneT (u : MagmaTerm) (n : ℕ) : (oneT u).occurs n = u.occurs n := by
  simp [oneT, oneInnerT, occurs_rT, MagmaTerm.occurs, occurs_notT]

section SubsetTarski

variable {M : Type} (B : Set M) (d : M → M → M)

variable (hB : ∀ x ∈ B, ∀ y ∈ B, d x y ∈ B)

/-! ## 2. Tarski's Lemmas 6–9 on any closed subset `B` -/

/-- Tarski's equation `(ε)` on a subset `B`. -/
def SubsetEps : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B,
    y = d (d (d z z) (d x y)) (d (d w w) x)

/-- Lemma 6(a): left cancellation on `B`. -/
theorem subset_eps_left_cancel (heps : SubsetEps B d)
    {u a b : M} (hu : u ∈ B) (ha : a ∈ B) (hb : b ∈ B) (h : d u a = d u b) : a = b := by
  have h1 := heps u hu a ha u hu u hu
  have h2 := heps u hu b hb u hu u hu
  rw [h] at h1
  exact h1.trans h2.symm

include hB in

/-- Lemma 6(b): right cancellation on `B`. -/
theorem subset_eps_right_cancel (heps : SubsetEps B d)
    {u a b : M} (hu : u ∈ B) (ha : a ∈ B) (hb : b ∈ B) (h : d a u = d b u) : a = b := by
  have h1 := heps a ha u hu u hu u hu
  have h2 := heps b hb u hu u hu u hu
  have hduu : d u u ∈ B := hB u hu u hu
  have hdbu : d b u ∈ B := hB b hb u hu
  have hstep : d (d (d u u) (d b u)) (d (d u u) a) =
      d (d (d u u) (d b u)) (d (d u u) b) := by
    calc d (d (d u u) (d b u)) (d (d u u) a)
        = d (d (d u u) (d a u)) (d (d u u) a) := by rw [h]
      _ = u := h1.symm
      _ = d (d (d u u) (d b u)) (d (d u u) b) := h2
  have hmid := subset_eps_left_cancel B d heps (hB _ hduu _ hdbu)
    (hB _ hduu _ ha) (hB _ hduu _ hb) hstep
  exact subset_eps_left_cancel B d heps hduu ha hb hmid

include hB in

/-- Lemma 7: constant self-difference, right identity, and involution on `B`. -/
theorem subset_eps_identities (heps : SubsetEps B d) :
    (∀ y ∈ B, ∀ z ∈ B, d y y = d z z) ∧
    (∀ x ∈ B, ∀ z ∈ B, d x (d z z) = x) ∧
    (∀ x ∈ B, ∀ z ∈ B, d (d z z) (d (d z z) x) = x) := by
  have hstar2 : ∀ x ∈ B, ∀ w ∈ B, x = d x (d (d w w) (d w w)) := by
    intro x hx w hw
    have hww : d w w ∈ B := hB w hw w hw
    have hxx : d x x ∈ B := hB x hx x hx
    have h1 := heps (d w w) hww x hx (d x x) hxx w hw
    have h2 := heps x hx x hx x hx w hw
    rw [← h2] at h1
    exact h1
  have hconst : ∀ y ∈ B, ∀ z ∈ B, d y y = d z z := by
    intro y hy z hz
    have hyy : d y y ∈ B := hB y hy y hy
    have hzz : d z z ∈ B := hB z hz z hz
    have h3 := heps (d y y) hyy (d y y) hyy z hz y hy
    have hs := hstar2 (d z z) hzz y hy
    rw [← hs, ← hs] at h3
    exact h3
  refine ⟨hconst, ?_, ?_⟩
  · intro x hx z hz
    have h1 := (hstar2 x hx z hz).symm
    rwa [hconst (d z z) (hB z hz z hz) z hz] at h1
  · intro x hx z hz
    have h2 := (heps x hx x hx x hx z hz).symm
    rwa [hconst (d x x) (hB x hx x hx) z hz] at h2

include hB in

/-- Lemma 8: `d s t = d z z ↔ s = t` on `B`. -/
theorem subset_eps_eq_of_diff_eq_zero (heps : SubsetEps B d)
    {s t z : M} (hs : s ∈ B) (ht : t ∈ B) (hz : z ∈ B) (h : d s t = d z z) : s = t := by
  obtain ⟨hconst, -, -⟩ := subset_eps_identities B d hB heps
  exact subset_eps_right_cancel B d hB heps ht hs ht (h.trans (hconst z hz t ht))

include hB in

/-- Lemma 9 (semantic form on `B`): if `c ∈ B` satisfies `δ` with every `a, b, u ∈ B`,
then `c = d z z` for every `z ∈ B` and `d` satisfies `(ε)` on `B`. -/
theorem subset_lemma9 {c : M} (hc : c ∈ B)
    (hdelta : ∀ a ∈ B, ∀ b ∈ B, ∀ u ∈ B, b = d (d (d u u) (d a b)) (d c a)) :
    (∀ z ∈ B, c = d z z) ∧ SubsetEps B d := by
  have hstar3 : ∀ u ∈ B, u = d u (d c c) := by
    intro u hu
    have huu : d u u ∈ B := hB u hu u hu
    have h1 := hdelta c hc u hu (d u u) huu
    have h2 := hdelta u hu u hu u hu
    rw [← h2] at h1
    exact h1
  have hc_zero : ∀ z ∈ B, c = d z z := by
    intro z hz
    have h3 := hdelta c hc c hc z hz
    have hzz : d z z ∈ B := hB z hz z hz
    have hs := hstar3 (d z z) hzz
    rw [← hs, ← hs] at h3
    exact h3
  refine ⟨hc_zero, ?_⟩
  intro x hx y hy z hz w hw
  have h := hdelta x hx y hy z hz
  rwa [hc_zero w hw] at h

end SubsetTarski

/-! ## 3. Packing a finite list of `Retract` equations into one equation -/

/-- Pack `E` into disjoint variable blocks starting at `off`, each multiplied by a fresh `r(z_i)`.
Returns `(packedPairs, nextFreeVar)`. -/
def packMul (off : ℕ) : List (MagmaTerm × MagmaTerm) → List (MagmaTerm × MagmaTerm) × ℕ
  | [] => ([], off)
  | (p, q) :: rest =>
      let m := max (maxVar p) (maxVar q)
      let z := off + m
      let u := andT (shift off p) (rT (.var z))
      let v := andT (shift off q) (rT (.var z))
      let (rest', off') := packMul (z + 1) rest
      ((u, v) :: rest', off')

/-- Pack `E*` into disjoint variable blocks starting at `off`, each multiplied by
`xor(r(w_i), r(w_i))`. Returns `(packedStarPairs, nextFreeVar)`. -/
def packMulStar (off : ℕ) : List (MagmaTerm × MagmaTerm) → List (MagmaTerm × MagmaTerm) × ℕ
  | [] => ([], off)
  | (p, q) :: rest =>
      let m := max (maxVar p) (maxVar q)
      let w := off + m
      let z0 := xorT (rT (.var w)) (rT (.var w))
      let u := andT (shift off p) z0
      let v := andT (shift off q) z0
      let (rest', off') := packMulStar (w + 1) rest
      ((u, v) :: rest', off')

/-- Right-nested `xorT` fold of a list of term pairs; empty list gives `(r(v3), r(v3))`. -/
def foldXor : List (MagmaTerm × MagmaTerm) → MagmaTerm × MagmaTerm
  | [] => (rT (.var 3), rT (.var 3))
  | [(u, v)] => (u, v)
  | (u, v) :: rest =>
      let (U, V) := foldXor rest
      (xorT u U, xorT v V)

/-- Tarski's single Corollary-10 base equation `Γ` on variables `3, 4, 5, 6, 7`. -/
def pGamma : MagmaTerm := xorT (andT (rT (.var 3)) (oneT (rT (.var 4)))) (rT (.var 3))

def qGamma : MagmaTerm :=
  xorT (andT (rT (.var 5)) (xorT (rT (.var 7)) (rT (.var 7))))
       (andT (rT (.var 6)) (xorT (rT (.var 7)) (rT (.var 7))))

/-- The combined left and right sides `(s, t)` of Theorem 5 + Corollary 10 for `E`. -/
def tarskiPair (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  let (Ulist, off1) := packMul 8 E
  let (UstarList, _) := packMulStar off1 E
  let (U, V) := foldXor Ulist
  let (Ustar, Vstar) := foldXor UstarList
  (xorT pGamma (xorT U Ustar), xorT qGamma (xorT V Vstar))

/-- The single constant-free binary equation combining `(ε)`, `a ∧ 1 = a`, `a ∧ 0 = b ∧ 0`,
and every `Retract`-valued equation in `E`. Variables `0, 1, 2` are the `δ` variables,
`3..7` are `Γ`, and `8..` are the disjoint blocks for `E` and `E*`. -/
def tarskiOneLaw (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  let (s, t) := tarskiPair E
  (rT (.var 1),
   xorT (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1))))
        (xorT (xorT s t) (rT (.var 0))))

/-! ## 4. Variable-range bookkeeping for `packMul`, `packMulStar`, and `foldXor` -/

theorem foldXor_cons_1 (a : MagmaTerm × MagmaTerm) (l : List (MagmaTerm × MagmaTerm)) (hl : l ≠ []) :
    (foldXor (a :: l)).1 = xorT a.1 (foldXor l).1 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem foldXor_cons_2 (a : MagmaTerm × MagmaTerm) (l : List (MagmaTerm × MagmaTerm)) (hl : l ≠ []) :
    (foldXor (a :: l)).2 = xorT a.2 (foldXor l).2 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem packMul_snd_ge (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), off ≤ (packMul off L).2
  | [] => le_refl _
  | (p, q) :: rest => by
      simp only [packMul]
      have h := packMul_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest
      omega

theorem packMulStar_snd_ge (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), off ≤ (packMulStar off L).2
  | [] => le_refl _
  | (p, q) :: rest => by
      simp only [packMulStar]
      have h := packMulStar_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest
      omega

theorem packMul_cons_1 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMul off ((p, q) :: rest)).1 =
      (andT (shift off p) (rT (.var (off + max (maxVar p) (maxVar q)))),
       andT (shift off q) (rT (.var (off + max (maxVar p) (maxVar q))))) ::
        (packMul (off + max (maxVar p) (maxVar q) + 1) rest).1 := rfl

theorem packMul_cons_2 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMul off ((p, q) :: rest)).2 =
      (packMul (off + max (maxVar p) (maxVar q) + 1) rest).2 := rfl

theorem packMulStar_cons_1 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMulStar off ((p, q) :: rest)).1 =
      (andT (shift off p) (xorT (rT (.var (off + max (maxVar p) (maxVar q)))) (rT (.var (off + max (maxVar p) (maxVar q))))),
       andT (shift off q) (xorT (rT (.var (off + max (maxVar p) (maxVar q)))) (rT (.var (off + max (maxVar p) (maxVar q)))))) ::
        (packMulStar (off + max (maxVar p) (maxVar q) + 1) rest).1 := rfl

theorem packMulStar_cons_2 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMulStar off ((p, q) :: rest)).2 =
      (packMulStar (off + max (maxVar p) (maxVar q) + 1) rest).2 := rfl

theorem packMul_varsIn (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMul off L).1,
      varsIn off (packMul off L).2 r.1 ∧ varsIn off (packMul off L).2 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (p, q) :: rest, r, hr => by
      rw [packMul_cons_1, List.mem_cons] at hr
      rw [packMul_cons_2]
      have hge := packMul_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest
      rcases hr with rfl | hr'
      · have hp : varsIn off (off + max (maxVar p) (maxVar q)) (shift off p) :=
          varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
        have hq : varsIn off (off + max (maxVar p) (maxVar q)) (shift off q) :=
          varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
        have hz : varsIn off (packMul (off + max (maxVar p) (maxVar q) + 1) rest).2
            (.var (off + max (maxVar p) (maxVar q))) := ⟨by omega, by omega⟩
        exact ⟨varsIn_andT (varsIn_mono (le_refl _) (by omega) _ hp) (varsIn_rT hz),
               varsIn_andT (varsIn_mono (le_refl _) (by omega) _ hq) (varsIn_rT hz)⟩
      · have ih := packMul_varsIn (off + max (maxVar p) (maxVar q) + 1) rest r hr'
        exact ⟨varsIn_mono (by omega) (le_refl _) _ ih.1,
               varsIn_mono (by omega) (le_refl _) _ ih.2⟩

theorem packMulStar_varsIn (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMulStar off L).1,
      varsIn off (packMulStar off L).2 r.1 ∧ varsIn off (packMulStar off L).2 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (p, q) :: rest, r, hr => by
      rw [packMulStar_cons_1, List.mem_cons] at hr
      rw [packMulStar_cons_2]
      have hge := packMulStar_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest
      rcases hr with rfl | hr'
      · have hp : varsIn off (off + max (maxVar p) (maxVar q)) (shift off p) :=
          varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
        have hq : varsIn off (off + max (maxVar p) (maxVar q)) (shift off q) :=
          varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
        have hw : varsIn off (packMulStar (off + max (maxVar p) (maxVar q) + 1) rest).2
            (.var (off + max (maxVar p) (maxVar q))) := ⟨by omega, by omega⟩
        exact ⟨varsIn_andT (varsIn_mono (le_refl _) (by omega) _ hp) (varsIn_xorT (varsIn_rT hw) (varsIn_rT hw)),
               varsIn_andT (varsIn_mono (le_refl _) (by omega) _ hq) (varsIn_xorT (varsIn_rT hw) (varsIn_rT hw))⟩
      · have ih := packMulStar_varsIn (off + max (maxVar p) (maxVar q) + 1) rest r hr'
        exact ⟨varsIn_mono (by omega) (le_refl _) _ ih.1,
               varsIn_mono (by omega) (le_refl _) _ ih.2⟩

theorem foldXor_varsIn {lo hi : ℕ} :
    ∀ L : List (MagmaTerm × MagmaTerm), L ≠ [] →
      (∀ r ∈ L, varsIn lo hi r.1 ∧ varsIn lo hi r.2) →
      varsIn lo hi (foldXor L).1 ∧ varsIn lo hi (foldXor L).2
  | [], hne, _ => absurd rfl hne
  | [(u, v)], _, hall => hall (u, v) (List.mem_singleton.mpr rfl)
  | (u, v) :: b :: rest, _, hall => by
      have huv := hall (u, v) (List.mem_cons_self ..)
      have ih := foldXor_varsIn (b :: rest) (List.cons_ne_nil _ _)
        (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      simp only [foldXor]
      exact ⟨varsIn_xorT huv.1 ih.1, varsIn_xorT huv.2 ih.2⟩

theorem foldXor_varsIn_any {lo hi : ℕ} (hlo : 3 ≤ lo) (hhi : 4 ≤ hi) :
    ∀ L : List (MagmaTerm × MagmaTerm),
      (∀ r ∈ L, varsIn lo hi r.1 ∧ varsIn lo hi r.2) →
      varsIn 3 hi (foldXor L).1 ∧ varsIn 3 hi (foldXor L).2
  | [], _ => ⟨varsIn_rT ⟨le_refl 3, by omega⟩, varsIn_rT ⟨le_refl 3, by omega⟩⟩
  | (u, v) :: rest, hall => by
      have h := foldXor_varsIn ((u, v) :: rest) (List.cons_ne_nil _ _) hall
      exact ⟨varsIn_mono hlo (le_refl _) _ h.1, varsIn_mono hlo (le_refl _) _ h.2⟩

theorem pGamma_varsIn : varsIn 3 8 pGamma :=
  varsIn_xorT
    (varsIn_andT (varsIn_rT ⟨by omega, by omega⟩) (varsIn_oneT (varsIn_rT ⟨by omega, by omega⟩)))
    (varsIn_rT ⟨by omega, by omega⟩)

theorem qGamma_varsIn : varsIn 3 8 qGamma :=
  varsIn_xorT
    (varsIn_andT (varsIn_rT ⟨by omega, by omega⟩)
      (varsIn_xorT (varsIn_rT ⟨by omega, by omega⟩) (varsIn_rT ⟨by omega, by omega⟩)))
    (varsIn_andT (varsIn_rT ⟨by omega, by omega⟩)
      (varsIn_xorT (varsIn_rT ⟨by omega, by omega⟩) (varsIn_rT ⟨by omega, by omega⟩)))

theorem foldXor_inRetract : ∀ L : List (MagmaTerm × MagmaTerm),
    (∀ r ∈ L, InRetract r.1 ∧ InRetract r.2) →
    InRetract (foldXor L).1 ∧ InRetract (foldXor L).2
  | [], _ => ⟨inRetract_rT _, inRetract_rT _⟩
  | [(u, v)], hall => hall (u, v) (List.mem_singleton.mpr rfl)
  | (_, _) :: _ :: _, _ => ⟨inRetract_xorT _ _, inRetract_xorT _ _⟩

theorem packMul_inRetract (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMul off L).1, InRetract r.1 ∧ InRetract r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (_, _) :: rest, r, hr => by
      simp only [packMul, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨inRetract_andT _ _, inRetract_andT _ _⟩
      · exact packMul_inRetract _ rest r hr'

theorem packMulStar_inRetract (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMulStar off L).1, InRetract r.1 ∧ InRetract r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (_, _) :: rest, r, hr => by
      simp only [packMulStar, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨inRetract_andT _ _, inRetract_andT _ _⟩
      · exact packMulStar_inRetract _ rest r hr'

theorem tarskiPair_varsIn (E : List (MagmaTerm × MagmaTerm)) :
    ∃ hi, 8 ≤ hi ∧ varsIn 3 hi (tarskiPair E).1 ∧ varsIn 3 hi (tarskiPair E).2 := by
  let off1 := (packMul 8 E).2
  let off2 := (packMulStar off1 E).2
  have h1 : 8 ≤ off1 := packMul_snd_ge 8 E
  have h2 : off1 ≤ off2 := packMulStar_snd_ge off1 E
  have hU := foldXor_varsIn_any (lo := 8) (hi := off2) (by omega) (by omega) (packMul 8 E).1
    (fun r hr =>
      let h := packMul_varsIn 8 E r hr
      ⟨varsIn_mono (le_refl _) h2 _ h.1, varsIn_mono (le_refl _) h2 _ h.2⟩)
  have hUs := foldXor_varsIn_any (lo := off1) (hi := off2) (by omega) (by omega)
    (packMulStar off1 E).1 (packMulStar_varsIn off1 E)
  refine ⟨off2, by omega, ?_, ?_⟩
  · exact varsIn_xorT (varsIn_mono (le_refl 3) (by omega) _ pGamma_varsIn)
      (varsIn_xorT hU.1 hUs.1)
  · exact varsIn_xorT (varsIn_mono (le_refl 3) (by omega) _ qGamma_varsIn)
      (varsIn_xorT hU.2 hUs.2)

/-! ## 5. Semantic lemmas for matching `packMul` to `packMulStar` and peeling `foldXor` -/

/-- Given any assignment `γbase`, construct `γ` on `[off1, (packMul off1 L).2)` matching
`packMul off1 L` entrywise to `packMulStar off2 L`, while preserving all variables outside
`[off1, (packMul off1 L).2)`. -/
theorem exists_assign_match_star {M : Type} (op : M → M → M) (γbase : ℕ → M) :
    ∀ (off1 off2 : ℕ) (L : List (MagmaTerm × MagmaTerm)),
      (packMul off1 L).2 ≤ off2 →
      ∃ γ : ℕ → M,
        (∀ n, n < off1 ∨ (packMul off1 L).2 ≤ n → γ n = γbase n) ∧
        (foldXor (packMul off1 L).1).1.eval op γ =
          (foldXor (packMulStar off2 L).1).1.eval op γbase ∧
        (foldXor (packMul off1 L).1).2.eval op γ =
          (foldXor (packMulStar off2 L).1).2.eval op γbase
  | _, _, [], _ => ⟨γbase, fun _ _ => rfl, rfl, rfl⟩
  | off1, off2, (p, q) :: rest, hdisj => by
      set m := max (maxVar p) (maxVar q)
      set z1 := off1 + m
      set w2 := off2 + m
      have hge1 : z1 + 1 ≤ (packMul (z1 + 1) rest).2 := packMul_snd_ge (z1 + 1) rest
      rw [packMul_cons_2] at hdisj
      have hdisj' : (packMul (z1 + 1) rest).2 ≤ w2 + 1 := by
        change (packMul (z1 + 1) rest).2 ≤ off2 at hdisj
        omega
      obtain ⟨γrest, hrest_eq, hrest_1, hrest_2⟩ :=
        exists_assign_match_star op γbase (z1 + 1) (w2 + 1) rest hdisj'
      let γ : ℕ → M := fun n =>
        if off1 ≤ n ∧ n < z1 then γbase (off2 + (n - off1))
        else if n = z1 then xorInnerEval op (rEval op (γbase w2)) (rEval op (γbase w2))
        else γrest n
      have hγ_out : ∀ n, n < off1 ∨ (packMul (z1 + 1) rest).2 ≤ n → γ n = γbase n := by
        intro n hn
        have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
        have h2 : n ≠ z1 := by omega
        simp only [γ, h1, h2, ↓reduceIte]
        exact hrest_eq n (by omega)
      have hγ_p : (shift off1 p).eval op γ = (shift off2 p).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
        intro n hn
        have hcond : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hcond]
        congr 1; omega
      have hγ_q : (shift off1 q).eval op γ = (shift off2 q).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
        intro n hn
        have hcond : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hcond]
        congr 1; omega
      have hγ_z : rEval op (γ z1) = xorEval op (rEval op (γbase w2)) (rEval op (γbase w2)) := by
        have hcond : ¬ (off1 ≤ z1 ∧ z1 < z1) := by omega
        simp only [γ, hcond, ↓reduceIte]
        rfl
      have hhead1 : (andT (shift off1 p) (rT (.var z1))).eval op γ =
          (andT (shift off2 p) (xorT (rT (.var w2)) (rT (.var w2)))).eval op γbase := by
        simp only [eval_andT, eval_rT, eval_xorT, MagmaTerm.eval, hγ_p, hγ_z]
      have hhead2 : (andT (shift off1 q) (rT (.var z1))).eval op γ =
          (andT (shift off2 q) (xorT (rT (.var w2)) (rT (.var w2)))).eval op γbase := by
        simp only [eval_andT, eval_rT, eval_xorT, MagmaTerm.eval, hγ_q, hγ_z]
      refine ⟨γ, ?_, ?_, ?_⟩
      · intro n hn; rw [packMul_cons_2] at hn; exact hγ_out n hn
      · rw [packMul_cons_1, packMulStar_cons_1]
        cases rest with
        | nil =>
            simp only [packMul, packMulStar, foldXor]
            exact hhead1
        | cons r0 rs =>
            have hne1 : (packMul (z1 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul]
            have hne2 : (packMulStar (w2 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar]
            rw [foldXor_cons_1 _ _ hne1, foldXor_cons_1 _ _ hne2, eval_xorT, eval_xorT, hhead1]
            congr 1
            have hvr := foldXor_varsIn (lo := z1 + 1) (hi := (packMul (z1 + 1) (r0 :: rs)).2)
              (packMul (z1 + 1) (r0 :: rs)).1 hne1 (packMul_varsIn (z1 + 1) (r0 :: rs))
            have hcongr : (foldXor (packMul (z1 + 1) (r0 :: rs)).1).1.eval op γ =
                (foldXor (packMul (z1 + 1) (r0 :: rs)).1).1.eval op γrest := by
              apply eval_congr_varsIn op _ hvr.1
              intro n hlo _
              have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
              have h2 : n ≠ z1 := by omega
              simp [γ, h1, h2]
            rw [hcongr, hrest_1]
      · rw [packMul_cons_1, packMulStar_cons_1]
        cases rest with
        | nil =>
            simp only [packMul, packMulStar, foldXor]
            exact hhead2
        | cons r0 rs =>
            have hne1 : (packMul (z1 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul]
            have hne2 : (packMulStar (w2 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar]
            rw [foldXor_cons_2 _ _ hne1, foldXor_cons_2 _ _ hne2, eval_xorT, eval_xorT, hhead2]
            congr 1
            have hvr := foldXor_varsIn (lo := z1 + 1) (hi := (packMul (z1 + 1) (r0 :: rs)).2)
              (packMul (z1 + 1) (r0 :: rs)).1 hne1 (packMul_varsIn (z1 + 1) (r0 :: rs))
            have hcongr : (foldXor (packMul (z1 + 1) (r0 :: rs)).1).2.eval op γ =
                (foldXor (packMul (z1 + 1) (r0 :: rs)).1).2.eval op γrest := by
              apply eval_congr_varsIn op _ hvr.2
              intro n hlo _
              have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
              have h2 : n ≠ z1 := by omega
              simp [γ, h1, h2]
            rw [hcongr, hrest_2]

/-- If `a ∧ (w ⊕ w) = b ∧ (w ⊕ w)` for all `a, b, w ∈ B`, then `foldXor (packMulStar off L)` has
equal left and right sides on every assignment. -/
theorem eval_foldXor_packMulStar_eq {M : Type} (op : M → M → M)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w))
    (off : ℕ) : ∀ (L : List (MagmaTerm × MagmaTerm)),
      (∀ r ∈ L, InRetract r.1 ∧ InRetract r.2) →
      ∀ γ : ℕ → M,
        (foldXor (packMulStar off L).1).1.eval op γ =
          (foldXor (packMulStar off L).1).2.eval op γ
  | [], _, _ => rfl
  | (p, q) :: rest, hR, γ => by
      have hpq := hR (p, q) (List.mem_cons_self ..)
      set w := off + max (maxVar p) (maxVar q)
      have hhead : (andT (shift off p) (xorT (rT (.var w)) (rT (.var w)))).eval op γ =
          (andT (shift off q) (xorT (rT (.var w)) (rT (.var w)))).eval op γ := by
        simp only [eval_andT, eval_xorT, eval_rT, MagmaTerm.eval, eval_shift]
        exact hzero _ (hpq.1 op _) _ (hpq.2 op _) _ (rEval_mem op _)
      rw [packMulStar_cons_1]
      cases rest with
      | nil =>
          simp only [packMulStar, foldXor]
          exact hhead
      | cons r0 rs =>
          have hne : (packMulStar (w + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar]
          rw [foldXor_cons_1 _ _ hne, foldXor_cons_2 _ _ hne, eval_xorT, eval_xorT, hhead]
          congr 1
          exact eval_foldXor_packMulStar_eq op hzero (w + 1) (r0 :: rs)
            (fun r hr => hR r (List.mem_cons_of_mem _ hr)) γ

/-- Peeling `foldXor (packMul off L)`: if both sides agree for all assignments, then each
individual `r ∈ L` holds for all assignments (given `(ε)`, `a ∧ 1 = a`, `a ∧ 0 = b ∧ 0` on `B`). -/
theorem peel_packMul {M : Type} (op : M → M → M)
    (heps : SubsetEps (Retract op) (xorEval op))
    (hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) :
    ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)),
      (∀ r ∈ L, InRetract r.1 ∧ InRetract r.2) →
      (∀ γ : ℕ → M, (foldXor (packMul off L).1).1.eval op γ =
        (foldXor (packMul off L).1).2.eval op γ) →
      MModels op L
  | _, [], _, _, _, hr, _ => absurd hr List.not_mem_nil
  | off, (p, q) :: rest, hR, hfold, r, hr, γ => by
      have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
        fun _ _ _ _ => xorEval_mem op _ _
      have hpq := hR (p, q) (List.mem_cons_self ..)
      set m := max (maxVar p) (maxVar q)
      set z := off + m
      have hhead_mul : ∀ δ : ℕ → M,
          andEval op ((shift off p).eval op δ) (rEval op (δ z)) =
          andEval op ((shift off q).eval op δ) (rEval op (δ z)) := by
        intro δ
        cases rest with
        | nil =>
            have h := hfold δ
            rw [packMul_cons_1] at h
            simpa [packMul, foldXor, eval_andT, eval_rT, MagmaTerm.eval] using h
        | cons r0 rs =>
            let off2 := (packMul (z + 1) (r0 :: rs)).2
            obtain ⟨δ', hδ'_out, hδ'_1, hδ'_2⟩ :=
              exists_assign_match_star op δ (z + 1) off2 (r0 :: rs) (le_refl off2)
            have htail_eq :
                (foldXor (packMul (z + 1) (r0 :: rs)).1).1.eval op δ' =
                (foldXor (packMul (z + 1) (r0 :: rs)).1).2.eval op δ' := by
              rw [hδ'_1, hδ'_2]
              exact eval_foldXor_packMulStar_eq op hzero off2 (r0 :: rs)
                (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) δ
            have hne : (packMul (z + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul]
            have h := hfold δ'
            rw [packMul_cons_1] at h
            rw [foldXor_cons_1 _ _ hne, foldXor_cons_2 _ _ hne, eval_xorT, eval_xorT] at h
            rw [htail_eq] at h
            have htail_mem : (foldXor (packMul (z + 1) (r0 :: rs)).1).2.eval op δ' ∈ Retract op :=
              (foldXor_inRetract _ (packMul_inRetract _ _)).2 op δ'
            have hcancel := subset_eps_right_cancel (Retract op) (xorEval op) hB heps
              htail_mem (andEval_mem op _ _) (andEval_mem op _ _) h
            simp only [eval_rT, MagmaTerm.eval] at hcancel
            have hp_eq : (shift off p).eval op δ' = (shift off p).eval op δ := by
              apply eval_congr_varsIn op _
                (varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p)))
              intro n _ hhi; exact hδ'_out n (Or.inl (by omega))
            have hq_eq : (shift off q).eval op δ' = (shift off q).eval op δ := by
              apply eval_congr_varsIn op _
                (varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q)))
              intro n _ hhi; exact hδ'_out n (Or.inl (by omega))
            have hz_eq : δ' z = δ z := hδ'_out z (Or.inl (by omega))
            rwa [hp_eq, hq_eq, hz_eq] at hcancel
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · let δ : ℕ → M := fun n =>
          if off ≤ n ∧ n < z then γ (n - off)
          else oneInnerEval op (rEval op (γ 0))
        have hmul := hhead_mul δ
        have hpδ : (shift off p).eval op δ = p.eval op γ := by
          rw [eval_shift]
          apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
          intro n hn
          have hc : off ≤ n + off ∧ n + off < z := by omega
          simp only [δ, ite_eq_left hc]
          congr 1; omega
        have hqδ : (shift off q).eval op δ = q.eval op γ := by
          rw [eval_shift]
          apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
          intro n hn
          have hc : off ≤ n + off ∧ n + off < z := by omega
          simp only [δ, ite_eq_left hc]
          congr 1; omega
        have hzδ : rEval op (δ z) = oneEval op (rEval op (γ 0)) := by
          have hc : ¬ (off ≤ z ∧ z < z) := by omega
          simp only [δ, hc, ↓reduceIte]; rfl
        rw [hpδ, hqδ, hzδ, hone _ (hpq.1 op γ) _ (rEval_mem op _),
            hone _ (hpq.2 op γ) _ (rEval_mem op _)] at hmul
        exact hmul
      · have hrest_fold : ∀ δ : ℕ → M,
            (foldXor (packMul (z + 1) rest).1).1.eval op δ =
            (foldXor (packMul (z + 1) rest).1).2.eval op δ := by
          intro δ
          cases rest with
          | nil => rfl
          | cons r0 rs =>
              have hne : (packMul (z + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul]
              have h := hfold δ
              rw [packMul_cons_1] at h
              rw [foldXor_cons_1 _ _ hne, foldXor_cons_2 _ _ hne, eval_xorT, eval_xorT] at h
              have hhm : (andT (shift off p) (rT (.var z))).eval op δ =
                  (andT (shift off q) (rT (.var z))).eval op δ := hhead_mul δ
              rw [hhm] at h
              have hm1 := (foldXor_inRetract _ (packMul_inRetract (z + 1) (r0 :: rs))).1 op δ
              have hm2 := (foldXor_inRetract _ (packMul_inRetract (z + 1) (r0 :: rs))).2 op δ
              exact subset_eps_left_cancel (Retract op) (xorEval op) heps
                (andEval_mem op _ _) hm1 hm2 h
        exact peel_packMul op heps hone hzero (z + 1) rest
          (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) hrest_fold r hr' γ

/-! ## 6. The main theorem -/

/-- Forward direction: if `(Retract op, xor, and, one)` satisfies `(ε)`, `a ∧ 1 = a`,
`a ∧ (w ⊕ w) = b ∧ (w ⊕ w)`, and `op` models `E`, then `op` models the single equation
`tarskiOneLaw E`. -/
theorem models_tarskiOneLaw_of {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (heps : SubsetEps (Retract op) (xorEval op))
    (hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2)
    (hE : MModels op E) : MModels op [tarskiOneLaw E] := by
  have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
    fun _ _ _ _ => xorEval_mem op _ _
  obtain ⟨hconst, -, -⟩ := subset_eps_identities (Retract op) (xorEval op) hB heps
  have hpqG : ∀ γ : ℕ → M, pGamma.eval op γ = qGamma.eval op γ := by
    intro γ
    simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval]
    rw [hone _ (rEval_mem op _) _ (rEval_mem op _),
        hzero _ (rEval_mem op _) _ (rEval_mem op _) _ (rEval_mem op _)]
    exact hconst _ (rEval_mem op _) _ (andEval_mem op _ _)
  have hfoldMul : ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)), MModels op L →
      ∀ γ : ℕ → M, (foldXor (packMul off L).1).1.eval op γ =
        (foldXor (packMul off L).1).2.eval op γ := by
    intro off L hL
    induction L generalizing off with
    | nil => intro _; rfl
    | cons r0 rest ih =>
        obtain ⟨p, q⟩ := r0
        intro γ
        have hpq : (shift off p).eval op γ = (shift off q).eval op γ := by
          rw [eval_shift, eval_shift]
          exact hL (p, q) (List.mem_cons_self ..) _
        set z := off + max (maxVar p) (maxVar q)
        have hhead : (andT (shift off p) (rT (.var z))).eval op γ =
            (andT (shift off q) (rT (.var z))).eval op γ := by
          simp only [eval_andT, eval_rT, hpq]
        rw [packMul_cons_1]
        cases rest with
        | nil => simp only [packMul, foldXor]; exact hhead
        | cons r1 rs =>
            have hne : (packMul (z + 1) (r1 :: rs)).1 ≠ [] := by cases r1; simp [packMul]
            rw [foldXor_cons_1 _ _ hne, foldXor_cons_2 _ _ hne, eval_xorT, eval_xorT, hhead]
            congr 1
            exact ih (z + 1) (fun r hr => hL r (List.mem_cons_of_mem _ hr)) γ
  have hst : ∀ γ : ℕ → M, (tarskiPair E).1.eval op γ = (tarskiPair E).2.eval op γ := by
    intro γ
    simp only [tarskiPair, eval_xorT]
    rw [hpqG γ, hfoldMul 8 E hE γ, eval_foldXor_packMulStar_eq op hzero _ E hR γ]
  intro r hr γ
  simp only [List.mem_singleton] at hr
  subst hr
  simp only [tarskiOneLaw, eval_rT, eval_xorT, MagmaTerm.eval]
  rw [hst γ]
  exact heps _ (rEval_mem op (γ 0)) _ (rEval_mem op (γ 1)) _ (rEval_mem op (γ 2))
    _ (xorEval_mem op _ _)

/-- Every magma that satisfies `tarskiOneLaw E` satisfies `(ε)`, `a ∧ 1 = a` and `a ∧ (w ⊕ w) = b ∧
(w ⊕ w)` on `Retract op`, and every equation of `E`. -/
theorem models_of_tarskiOneLaw {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2)
    (hlaw : MModels op [tarskiOneLaw E]) :
    SubsetEps (Retract op) (xorEval op) ∧
    (∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a) ∧
    (∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) ∧
    MModels op E := by
  have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
    fun _ _ _ _ => xorEval_mem op _ _
  obtain ⟨hi, _, hvar1, hvar2⟩ := tarskiPair_varsIn E
  have hstep1 : ∀ γ₀ : ℕ → M,
      SubsetEps (Retract op) (xorEval op) ∧
      (tarskiPair E).1.eval op γ₀ = (tarskiPair E).2.eval op γ₀ := by
    intro γ₀
    let S := (tarskiPair E).1.eval op γ₀
    let T := (tarskiPair E).2.eval op γ₀
    have hS : S ∈ Retract op := xorEval_mem op _ _
    have hT : T ∈ Retract op := xorEval_mem op _ _
    have hdelta : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ u ∈ Retract op,
        b = xorEval op (xorEval op (xorEval op u u) (xorEval op a b))
              (xorEval op (xorEval op S T) a) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xu, rfl⟩
      let γ : ℕ → M := fun n => if n = 0 then xa else if n = 1 then xb else if n = 2 then xu else γ₀ n
      have h := hlaw _ (List.mem_singleton.mpr rfl) γ
      simp only [tarskiOneLaw, eval_rT, eval_xorT, MagmaTerm.eval] at h
      have hS' : (tarskiPair E).1.eval op γ = S :=
        eval_congr_varsIn op _ hvar1 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      have hT' : (tarskiPair E).2.eval op γ = T :=
        eval_congr_varsIn op _ hvar2 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      simpa [γ, hS', hT'] using h
    obtain ⟨hc_zero, heps⟩ := subset_lemma9 (Retract op) (xorEval op) hB (xorEval_mem op S T) hdelta
    exact ⟨heps, subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps hS hT hT (hc_zero T hT)⟩
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have heps : SubsetEps (Retract op) (xorEval op) := (hstep1 (fun _ => x₀)).1
    have hst : ∀ γ : ℕ → M, (tarskiPair E).1.eval op γ = (tarskiPair E).2.eval op γ :=
      fun γ => (hstep1 γ).2
    obtain ⟨_, hrid, -⟩ := subset_eps_identities (Retract op) (xorEval op) hB heps
    have hgamma : ∀ γ : ℕ → M, pGamma.eval op γ = qGamma.eval op γ := by
      intro γ
      let off1 := (packMul 8 E).2
      obtain ⟨γ', hγ'_out, hU1, hU2⟩ := exists_assign_match_star op γ 8 off1 E (le_refl off1)
      have h := hst γ'
      simp only [tarskiPair, eval_xorT] at h
      have hUs1 : (foldXor (packMulStar off1 E).1).1.eval op γ' =
          (foldXor (packMulStar off1 E).1).1.eval op γ := by
        cases E with
        | nil =>
            simp only [packMulStar, foldXor, eval_rT, MagmaTerm.eval]
            rw [hγ'_out 3 (Or.inl (by omega))]
        | cons r0 rs =>
            have hne : (packMulStar off1 (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar]
            have hv := foldXor_varsIn (lo := off1) (hi := (packMulStar off1 (r0 :: rs)).2)
              _ hne (packMulStar_varsIn off1 (r0 :: rs))
            exact eval_congr_varsIn op _ hv.1 (fun n hlo _ => hγ'_out n (Or.inr hlo))
      have hUs2 : (foldXor (packMulStar off1 E).1).2.eval op γ' =
          (foldXor (packMulStar off1 E).1).2.eval op γ := by
        cases E with
        | nil =>
            simp only [packMulStar, foldXor, eval_rT, MagmaTerm.eval]
            rw [hγ'_out 3 (Or.inl (by omega))]
        | cons r0 rs =>
            have hne : (packMulStar off1 (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar]
            have hv := foldXor_varsIn (lo := off1) (hi := (packMulStar off1 (r0 :: rs)).2)
              _ hne (packMulStar_varsIn off1 (r0 :: rs))
            exact eval_congr_varsIn op _ hv.2 (fun n hlo _ => hγ'_out n (Or.inr hlo))
      have hpG : pGamma.eval op γ' = pGamma.eval op γ :=
        eval_congr_varsIn op _ pGamma_varsIn (fun n _ hhi => hγ'_out n (Or.inl hhi))
      have hqG : qGamma.eval op γ' = qGamma.eval op γ :=
        eval_congr_varsIn op _ qGamma_varsIn (fun n _ hhi => hγ'_out n (Or.inl hhi))
      rw [hpG, hqG, hU1, hU2, hUs1, hUs2] at h
      have hm1 := (foldXor_inRetract _ (packMulStar_inRetract off1 E)).1 op γ
      have hm2 := (foldXor_inRetract _ (packMulStar_inRetract off1 E)).2 op γ
      have hpG_mem : pGamma.eval op γ ∈ Retract op := inRetract_xorT _ _ op γ
      have hqG_mem : qGamma.eval op γ ∈ Retract op := inRetract_xorT _ _ op γ
      rw [hrid (pGamma.eval op γ) hpG_mem _ hm1, hrid (qGamma.eval op γ) hqG_mem _ hm2] at h
      exact h
    have hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xu, rfl⟩
      let γ : ℕ → M := fun n => if n = 4 then xu else xa
      have h := hgamma γ
      simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval, γ] at h
      exact subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps
        (andEval_mem op _ _) (rEval_mem op _) (andEval_mem op _ _) h
    have hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
        andEval op a (xorEval op w w) = andEval op b (xorEval op w w) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xw, rfl⟩
      let γ : ℕ → M := fun n =>
        if n = 5 then xa else if n = 6 then xb else if n = 7 then xw else xa
      have h := hgamma γ
      simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval, γ] at h
      rw [hone _ (rEval_mem op _) _ (rEval_mem op _)] at h
      exact subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps
        (andEval_mem op _ _) (andEval_mem op _ _) (rEval_mem op _) h.symm
    have hUV : ∀ γ : ℕ → M,
        (foldXor (packMul 8 E).1).1.eval op γ = (foldXor (packMul 8 E).1).2.eval op γ := by
      intro γ
      have h := hst γ
      simp only [tarskiPair, eval_xorT] at h
      rw [hgamma γ] at h
      have h1 := subset_eps_left_cancel (Retract op) (xorEval op) heps
        (inRetract_xorT _ _ op γ) (xorEval_mem op _ _) (xorEval_mem op _ _) h
      let off1 := (packMul 8 E).2
      rw [eval_foldXor_packMulStar_eq op hzero off1 E hR γ] at h1
      have hm1 := (foldXor_inRetract _ (packMul_inRetract 8 E)).1 op γ
      have hm2 := (foldXor_inRetract _ (packMul_inRetract 8 E)).2 op γ
      have hms := (foldXor_inRetract _ (packMulStar_inRetract off1 E)).2 op γ
      exact subset_eps_right_cancel (Retract op) (xorEval op) hB heps hms hm1 hm2 h1
    exact ⟨heps, hone, hzero, peel_packMul op heps hone hzero 8 E hR hUV⟩
  · have hempty : ∀ x : M, False := fun x => hM ⟨x⟩
    refine ⟨fun x => (hempty x).elim, fun a => (hempty a).elim,
            fun a => (hempty a).elim, fun _ _ γ => (hempty (γ 0)).elim⟩

/-- Definable-Retract Tarski One-Basing Theorem: exact equivalence for any finite list `E`
of `Retract`-valued equations. -/
theorem tarskiOneLaw_iff {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2) :
    MModels op [tarskiOneLaw E] ↔
      SubsetEps (Retract op) (xorEval op) ∧
      (∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a) ∧
      (∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
        andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) ∧
      MModels op E :=
  ⟨models_of_tarskiOneLaw op E hR, fun ⟨he, h1, h0, hE⟩ =>
    models_tarskiOneLaw_of op E he h1 h0 hR hE⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.DefinableRetractOneBasing
