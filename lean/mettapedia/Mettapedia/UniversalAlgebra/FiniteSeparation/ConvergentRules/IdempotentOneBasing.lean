module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules

/-!
# One law instead of finitely many, compatible with an idempotent

The magmas of `ConvergentRules.InvolutionRows` come from magmas with an element `e ⋆ e = e`. The
packing of `SingleLaw.DefinableRetractOneBasing` excludes such an element, because it defines
negation. This file packs laws without negation and without a constant `1`.

The Boolean operations live on two elements of a magma with three elements (`B3`) in which
`0 ⋆ 0 = 0`; they are given by the terms `rStarT`, `xorStarT`, `andStarT` and `orStarT`. The law
`a ∧ 1 = a` is replaced by `a ∧ (a ∨ b) = a` and `a ∨ b = b ∨ a`.

`idempotentLaw` is the resulting single law for 59 equations: 5 of a Boolean ring, 35 for the data
of the machine and its 19 rules.

* `idempotentLaw_accept`: if the machine accepts `e`, every model of the law identifies the two
  terms.
* `idempotentLaw_reject`: if it rejects `e`, a finite model with an idempotent element separates
  them.
* `idempotentTerms_one_var`, `idempotentInputTerm_ne_acceptTerm`: the terms use one variable and are
  never the same term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.IdempotentOneBasing

open FixedRewriteSystem Relation Turing.ToPartrec Encodings Encodings.BinaryWithConstants Magma
open Encodings.BinaryConstantFree Magma.Variables SingleLaw.DefinableRetractOneBasing
open SingleLaw.Undecidable

/-! ## 1. Boolean operations that are compatible with an idempotent -/

def r3T (t : MagmaTerm) : MagmaTerm := .ap t (.ap t t)
def rStarT (t : MagmaTerm) : MagmaTerm := r3T (.ap t t)
def xorStarT (a b : MagmaTerm) : MagmaTerm := rStarT (.ap a b)
def andInner3T (a b : MagmaTerm) : MagmaTerm := .ap (.ap a b) (rStarT (.ap a b))
def andStarT (a b : MagmaTerm) : MagmaTerm := rStarT (andInner3T a b)
def orInner3T (a b : MagmaTerm) : MagmaTerm := .ap (xorStarT a b) (andStarT a b)
def orStarT (a b : MagmaTerm) : MagmaTerm := rStarT (orInner3T a b)

def r3Eval {M : Type} (op : M → M → M) (x : M) : M := op x (op x x)
def rStarEval {M : Type} (op : M → M → M) (x : M) : M := r3Eval op (op x x)
def xorStarEval {M : Type} (op : M → M → M) (x y : M) : M := rStarEval op (op x y)
def andInner3Eval {M : Type} (op : M → M → M) (x y : M) : M := op (op x y) (rStarEval op (op x y))
def andStarEval {M : Type} (op : M → M → M) (x y : M) : M := rStarEval op (andInner3Eval op x y)
def orInner3Eval {M : Type} (op : M → M → M) (x y : M) : M := op (xorStarEval op x y) (andStarEval op x y)
def orStarEval {M : Type} (op : M → M → M) (x y : M) : M := rStarEval op (orInner3Eval op x y)

def Retract3 {M : Type} (op : M → M → M) : Set M := Set.range (rStarEval op)

def InRetract3 (t : MagmaTerm) : Prop :=
  ∀ {M : Type} (op : M → M → M) (γ : ℕ → M), t.eval op γ ∈ Retract3 op

theorem eval_rStarT {M : Type} (op : M → M → M) (γ : ℕ → M) (t : MagmaTerm) :
    (rStarT t).eval op γ = rStarEval op (t.eval op γ) := rfl
theorem eval_xorStarT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (xorStarT a b).eval op γ = xorStarEval op (a.eval op γ) (b.eval op γ) := rfl
theorem eval_andStarT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (andStarT a b).eval op γ = andStarEval op (a.eval op γ) (b.eval op γ) := rfl
theorem eval_orStarT {M : Type} (op : M → M → M) (γ : ℕ → M) (a b : MagmaTerm) :
    (orStarT a b).eval op γ = orStarEval op (a.eval op γ) (b.eval op γ) := rfl

theorem rStarEval_mem {M : Type} (op : M → M → M) (x : M) : rStarEval op x ∈ Retract3 op := ⟨x, rfl⟩
theorem xorStarEval_mem {M : Type} (op : M → M → M) (x y : M) : xorStarEval op x y ∈ Retract3 op := ⟨op x y, rfl⟩
theorem andStarEval_mem {M : Type} (op : M → M → M) (x y : M) : andStarEval op x y ∈ Retract3 op :=
  ⟨andInner3Eval op x y, rfl⟩
theorem orStarEval_mem {M : Type} (op : M → M → M) (x y : M) : orStarEval op x y ∈ Retract3 op :=
  ⟨orInner3Eval op x y, rfl⟩

theorem inRetract3_rStarT (t : MagmaTerm) : InRetract3 (rStarT t) := fun op _ => rStarEval_mem op _
theorem inRetract3_xorStarT (a b : MagmaTerm) : InRetract3 (xorStarT a b) := fun op _ => xorStarEval_mem op _ _
theorem inRetract3_andStarT (a b : MagmaTerm) : InRetract3 (andStarT a b) := fun op _ => andStarEval_mem op _ _
theorem inRetract3_orStarT (a b : MagmaTerm) : InRetract3 (orStarT a b) := fun op _ => orStarEval_mem op _ _

theorem varsIn_r3T {lo hi : ℕ} {t : MagmaTerm} (ht : varsIn lo hi t) : varsIn lo hi (r3T t) := ⟨ht, ⟨ht, ht⟩⟩
theorem varsIn_rStarT {lo hi : ℕ} {t : MagmaTerm} (ht : varsIn lo hi t) : varsIn lo hi (rStarT t) :=
  varsIn_r3T ⟨ht, ht⟩
theorem varsIn_xorStarT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (xorStarT a b) := varsIn_rStarT ⟨ha, hb⟩
theorem varsIn_andStarT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (andStarT a b) := varsIn_rStarT ⟨⟨ha, hb⟩, varsIn_rStarT ⟨ha, hb⟩⟩
theorem varsIn_orStarT {lo hi : ℕ} {a b : MagmaTerm} (ha : varsIn lo hi a) (hb : varsIn lo hi b) :
    varsIn lo hi (orStarT a b) := varsIn_rStarT ⟨varsIn_xorStarT ha hb, varsIn_andStarT ha hb⟩

theorem occurs_rStarT (t : MagmaTerm) (n : ℕ) : (rStarT t).occurs n = t.occurs n := by
  simp [rStarT, r3T, MagmaTerm.occurs]
theorem occurs_xorStarT (a b : MagmaTerm) (n : ℕ) : (xorStarT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp [xorStarT, occurs_rStarT, MagmaTerm.occurs]
theorem occurs_andStarT (a b : MagmaTerm) (n : ℕ) : (andStarT a b).occurs n = (a.occurs n || b.occurs n) := by
  simp only [andStarT, andInner3T, occurs_rStarT, MagmaTerm.occurs]
  cases a.occurs n <;> cases b.occurs n <;> rfl

/-! ## 2. Packing equations with absorption -/

/-- `pGamma3` and `qGamma3` (variables in `[3, 10)`) pack three laws without `oneT`:
1. `a ∧ (a ∨ b) = a` (vars 3, 4)
2. `x ∨ y = y ∨ x` (vars 5, 6; reflexive at `x = y`)
3. `c ∧ (w ⊕ w) = d ∧ (w ⊕ w)` (vars 7, 8, 9; reflexive at `c = d`). -/
def pGamma3 : MagmaTerm :=
  let a := rStarT (.var 3); let b := rStarT (.var 4)
  let x := rStarT (.var 5); let y := rStarT (.var 6)
  let c := rStarT (.var 7); let w := rStarT (.var 9)
  xorStarT (andStarT a (orStarT a b)) (xorStarT (orStarT x y) (andStarT c (xorStarT w w)))

def qGamma3 : MagmaTerm :=
  let a := rStarT (.var 3)
  let x := rStarT (.var 5); let y := rStarT (.var 6)
  let d := rStarT (.var 8); let w := rStarT (.var 9)
  xorStarT a (xorStarT (orStarT y x) (andStarT d (xorStarT w w)))

theorem pGamma3_varsIn : varsIn 3 10 pGamma3 :=
  varsIn_xorStarT
    (varsIn_andStarT (varsIn_rStarT ⟨by omega, by omega⟩)
      (varsIn_orStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩)))
    (varsIn_xorStarT
      (varsIn_orStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩))
      (varsIn_andStarT (varsIn_rStarT ⟨by omega, by omega⟩)
        (varsIn_xorStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩))))

theorem qGamma3_varsIn : varsIn 3 10 qGamma3 :=
  varsIn_xorStarT
    (varsIn_rStarT ⟨by omega, by omega⟩)
    (varsIn_xorStarT
      (varsIn_orStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩))
      (varsIn_andStarT (varsIn_rStarT ⟨by omega, by omega⟩)
        (varsIn_xorStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩))))

def packMul3 (off : ℕ) : List (MagmaTerm × MagmaTerm) → List (MagmaTerm × MagmaTerm) × ℕ
  | [] => ([], off)
  | (p, q) :: rest =>
      let m := max (maxVar p) (maxVar q)
      let z := off + m
      let (tl, off') := packMul3 (z + 1) rest
      ((andStarT (shift off p) (rStarT (.var z)),
        andStarT (shift off q) (rStarT (.var z))) :: tl, off')

def packMulStar3 (off : ℕ) : List (MagmaTerm × MagmaTerm) → List (MagmaTerm × MagmaTerm) × ℕ
  | [] => ([], off)
  | (p, q) :: rest =>
      let m := max (maxVar p) (maxVar q)
      let w := off + m
      let (tl, off') := packMulStar3 (w + 1) rest
      ((andStarT (shift off p) (xorStarT (rStarT (.var w)) (rStarT (.var w))),
        andStarT (shift off q) (xorStarT (rStarT (.var w)) (rStarT (.var w)))) :: tl, off')

def foldXor3 : List (MagmaTerm × MagmaTerm) → MagmaTerm × MagmaTerm
  | [] => (rStarT (.var 3), rStarT (.var 3))
  | [r] => r
  | r :: rs =>
      let (a, b) := foldXor3 rs
      (xorStarT r.1 a, xorStarT r.2 b)

def tarskiPair3 (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  let (U, off1) := packMul3 10 E
  let (Us, _) := packMulStar3 off1 E
  let (u1, u2) := foldXor3 U
  let (us1, us2) := foldXor3 Us
  (xorStarT pGamma3 (xorStarT u1 us1), xorStarT qGamma3 (xorStarT u2 us2))

/-- One equation, without constants, that packs the list `E`. It uses neither `oneT` nor `notT`. -/
def tarskiOneLaw3 (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  let (S, T) := tarskiPair3 E
  let x := rStarT (.var 0)
  let y := rStarT (.var 1)
  let z := rStarT (.var 2)
  (y, xorStarT (xorStarT (xorStarT z z) (xorStarT x y)) (xorStarT (xorStarT S T) x))

theorem packMul3_snd_ge (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), off ≤ (packMul3 off L).2
  | [] => le_refl off
  | (p, q) :: rest => by
      simp only [packMul3]
      exact le_trans (by omega) (packMul3_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest)

theorem packMulStar3_snd_ge (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), off ≤ (packMulStar3 off L).2
  | [] => le_refl off
  | (p, q) :: rest => by
      simp only [packMulStar3]
      exact le_trans (by omega) (packMulStar3_snd_ge (off + max (maxVar p) (maxVar q) + 1) rest)

theorem packMul3_cons_1 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMul3 off ((p, q) :: rest)).1 =
      (andStarT (shift off p) (rStarT (.var (off + max (maxVar p) (maxVar q)))),
       andStarT (shift off q) (rStarT (.var (off + max (maxVar p) (maxVar q))))) ::
        (packMul3 (off + max (maxVar p) (maxVar q) + 1) rest).1 := rfl

theorem packMul3_cons_2 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMul3 off ((p, q) :: rest)).2 =
      (packMul3 (off + max (maxVar p) (maxVar q) + 1) rest).2 := rfl

theorem packMulStar3_cons_1 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMulStar3 off ((p, q) :: rest)).1 =
      (andStarT (shift off p) (xorStarT (rStarT (.var (off + max (maxVar p) (maxVar q))))
                                        (rStarT (.var (off + max (maxVar p) (maxVar q))))),
       andStarT (shift off q) (xorStarT (rStarT (.var (off + max (maxVar p) (maxVar q))))
                                        (rStarT (.var (off + max (maxVar p) (maxVar q)))))) ::
        (packMulStar3 (off + max (maxVar p) (maxVar q) + 1) rest).1 := rfl

theorem packMulStar3_cons_2 (off : ℕ) (p q : MagmaTerm) (rest : List (MagmaTerm × MagmaTerm)) :
    (packMulStar3 off ((p, q) :: rest)).2 =
      (packMulStar3 (off + max (maxVar p) (maxVar q) + 1) rest).2 := rfl

theorem foldXor3_cons_1 (r : MagmaTerm × MagmaTerm) (rs : List (MagmaTerm × MagmaTerm)) (hne : rs ≠ []) :
    (foldXor3 (r :: rs)).1 = xorStarT r.1 (foldXor3 rs).1 := by
  cases rs with | nil => exact absurd rfl hne | cons _ _ => rfl

theorem foldXor3_cons_2 (r : MagmaTerm × MagmaTerm) (rs : List (MagmaTerm × MagmaTerm)) (hne : rs ≠ []) :
    (foldXor3 (r :: rs)).2 = xorStarT r.2 (foldXor3 rs).2 := by
  cases rs with | nil => exact absurd rfl hne | cons _ _ => rfl

theorem foldXor3_inRetract3 : ∀ L : List (MagmaTerm × MagmaTerm),
    (∀ r ∈ L, InRetract3 r.1 ∧ InRetract3 r.2) →
    InRetract3 (foldXor3 L).1 ∧ InRetract3 (foldXor3 L).2
  | [], _ => ⟨inRetract3_rStarT _, inRetract3_rStarT _⟩
  | [r], h => h r (List.mem_cons_self ..)
  | r :: r' :: rs, h => by
      have ih := foldXor3_inRetract3 (r' :: rs) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact ⟨inRetract3_xorStarT _ _, inRetract3_xorStarT _ _⟩

theorem packMul3_inRetract3 (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMul3 off L).1, InRetract3 r.1 ∧ InRetract3 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (_, _) :: rest, r, hr => by
      simp only [packMul3, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨inRetract3_andStarT _ _, inRetract3_andStarT _ _⟩
      · exact packMul3_inRetract3 _ rest r hr'

theorem packMulStar3_inRetract3 (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMulStar3 off L).1, InRetract3 r.1 ∧ InRetract3 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (_, _) :: rest, r, hr => by
      simp only [packMulStar3, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨inRetract3_andStarT _ _, inRetract3_andStarT _ _⟩
      · exact packMulStar3_inRetract3 _ rest r hr'

theorem packMul3_varsIn (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMul3 off L).1, varsIn off (packMul3 off L).2 r.1 ∧ varsIn off (packMul3 off L).2 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (p, q) :: rest, r, hr => by
      simp only [packMul3_cons_1, packMul3_cons_2, List.mem_cons] at hr ⊢
      set m := max (maxVar p) (maxVar q)
      have hge := packMul3_snd_ge (off + m + 1) rest
      rcases hr with rfl | hr'
      · refine ⟨varsIn_andStarT (varsIn_mono (le_refl off) (by omega) _
                  (varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))))
                  (varsIn_rStarT ⟨by omega, by omega⟩),
                varsIn_andStarT (varsIn_mono (le_refl off) (by omega) _
                  (varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))))
                  (varsIn_rStarT ⟨by omega, by omega⟩)⟩
      · have h := packMul3_varsIn (off + m + 1) rest r hr'
        exact ⟨varsIn_mono (by omega) (le_refl _) _ h.1, varsIn_mono (by omega) (le_refl _) _ h.2⟩

theorem packMulStar3_varsIn (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm),
    ∀ r ∈ (packMulStar3 off L).1,
      varsIn off (packMulStar3 off L).2 r.1 ∧ varsIn off (packMulStar3 off L).2 r.2
  | [], _, hr => absurd hr List.not_mem_nil
  | (p, q) :: rest, r, hr => by
      simp only [packMulStar3_cons_1, packMulStar3_cons_2, List.mem_cons] at hr ⊢
      set m := max (maxVar p) (maxVar q)
      have hge := packMulStar3_snd_ge (off + m + 1) rest
      rcases hr with rfl | hr'
      · refine ⟨varsIn_andStarT (varsIn_mono (le_refl off) (by omega) _
                  (varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))))
                  (varsIn_xorStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩)),
                varsIn_andStarT (varsIn_mono (le_refl off) (by omega) _
                  (varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))))
                  (varsIn_xorStarT (varsIn_rStarT ⟨by omega, by omega⟩) (varsIn_rStarT ⟨by omega, by omega⟩))⟩
      · have h := packMulStar3_varsIn (off + m + 1) rest r hr'
        exact ⟨varsIn_mono (by omega) (le_refl _) _ h.1, varsIn_mono (by omega) (le_refl _) _ h.2⟩

theorem foldXor3_varsIn {lo hi : ℕ} : ∀ L : List (MagmaTerm × MagmaTerm), L ≠ [] →
    (∀ r ∈ L, varsIn lo hi r.1 ∧ varsIn lo hi r.2) →
    varsIn lo hi (foldXor3 L).1 ∧ varsIn lo hi (foldXor3 L).2
  | [], hne, _ => absurd rfl hne
  | [r], _, h => h r (List.mem_cons_self ..)
  | r :: r' :: rs, _, h => by
      have h0 := h r (List.mem_cons_self ..)
      have h1 := foldXor3_varsIn (r' :: rs) (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact ⟨varsIn_xorStarT h0.1 h1.1, varsIn_xorStarT h0.2 h1.2⟩

theorem foldXor3_varsIn_any {lo hi : ℕ} (hlo : 3 ≤ lo) (hhi : 4 ≤ hi) :
    ∀ L : List (MagmaTerm × MagmaTerm), (∀ r ∈ L, varsIn lo hi r.1 ∧ varsIn lo hi r.2) →
      varsIn 3 hi (foldXor3 L).1 ∧ varsIn 3 hi (foldXor3 L).2
  | [], _ => ⟨varsIn_rStarT ⟨le_refl 3, by omega⟩, varsIn_rStarT ⟨le_refl 3, by omega⟩⟩
  | r :: rs, h => by
      have h1 := foldXor3_varsIn (r :: rs) (List.cons_ne_nil _ _) h
      exact ⟨varsIn_mono hlo (le_refl _) _ h1.1, varsIn_mono hlo (le_refl _) _ h1.2⟩

theorem tarskiPair3_varsIn (E : List (MagmaTerm × MagmaTerm)) :
    ∃ hi, 10 ≤ hi ∧ varsIn 3 hi (tarskiPair3 E).1 ∧ varsIn 3 hi (tarskiPair3 E).2 := by
  let off1 := (packMul3 10 E).2
  let off2 := (packMulStar3 off1 E).2
  have h1 : 10 ≤ off1 := packMul3_snd_ge 10 E
  have h2 : off1 ≤ off2 := packMulStar3_snd_ge off1 E
  have hU := foldXor3_varsIn_any (lo := 10) (hi := off2) (by omega) (by omega) (packMul3 10 E).1
    (fun r hr =>
      let h := packMul3_varsIn 10 E r hr
      ⟨varsIn_mono (le_refl _) h2 _ h.1, varsIn_mono (le_refl _) h2 _ h.2⟩)
  have hUs := foldXor3_varsIn_any (lo := off1) (hi := off2) (by omega) (by omega)
    (packMulStar3 off1 E).1 (packMulStar3_varsIn off1 E)
  refine ⟨off2, by omega, ?_, ?_⟩
  · exact varsIn_xorStarT (varsIn_mono (le_refl 3) (by omega) _ pGamma3_varsIn) (varsIn_xorStarT hU.1 hUs.1)
  · exact varsIn_xorStarT (varsIn_mono (le_refl 3) (by omega) _ qGamma3_varsIn) (varsIn_xorStarT hU.2 hUs.2)

/-- `packMul3` takes the value of `packMulStar3` at suitable arguments, by the preimage
`op (rStarEval w) (rStarEval w)`. -/
theorem exists_assign_match_star3 {M : Type} (op : M → M → M) (γbase : ℕ → M) :
    ∀ (off1 off2 : ℕ) (L : List (MagmaTerm × MagmaTerm)),
      (packMul3 off1 L).2 ≤ off2 →
      ∃ γ : ℕ → M,
        (∀ n, n < off1 ∨ (packMul3 off1 L).2 ≤ n → γ n = γbase n) ∧
        (foldXor3 (packMul3 off1 L).1).1.eval op γ =
          (foldXor3 (packMulStar3 off2 L).1).1.eval op γbase ∧
        (foldXor3 (packMul3 off1 L).1).2.eval op γ =
          (foldXor3 (packMulStar3 off2 L).1).2.eval op γbase
  | _, _, [], _ => ⟨γbase, fun _ _ => rfl, rfl, rfl⟩
  | off1, off2, (p, q) :: rest, hdisj => by
      set m := max (maxVar p) (maxVar q)
      set z1 := off1 + m
      set w2 := off2 + m
      have hge1 : z1 + 1 ≤ (packMul3 (z1 + 1) rest).2 := packMul3_snd_ge (z1 + 1) rest
      rw [packMul3_cons_2] at hdisj
      change (packMul3 (z1 + 1) rest).2 ≤ off2 at hdisj
      obtain ⟨γrest, hrest_eq, hrest_1, hrest_2⟩ :=
        exists_assign_match_star3 op γbase (z1 + 1) (w2 + 1) rest (by omega)
      -- Inner preimage of `xorStarEval op a a` is simply `op a a`.
      let γ : ℕ → M := fun n =>
        if off1 ≤ n ∧ n < z1 then γbase (off2 + (n - off1))
        else if n = z1 then op (rStarEval op (γbase w2)) (rStarEval op (γbase w2))
        else γrest n
      have hγ_out : ∀ n, n < off1 ∨ (packMul3 (z1 + 1) rest).2 ≤ n → γ n = γbase n := by
        intro n hn
        have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
        have h2 : n ≠ z1 := by omega
        simp only [γ, h1, h2, ↓reduceIte]
        exact hrest_eq n (by omega)
      have hγ_p : (shift off1 p).eval op γ = (shift off2 p).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
        intro n hn
        have hc : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hc]; congr 1; omega
      have hγ_q : (shift off1 q).eval op γ = (shift off2 q).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
        intro n hn
        have hc : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hc]; congr 1; omega
      have hγ_z : rStarEval op (γ z1) = xorStarEval op (rStarEval op (γbase w2)) (rStarEval op (γbase w2)) := by
        have hc : ¬ (off1 ≤ z1 ∧ z1 < z1) := by omega
        simp only [γ, hc, ↓reduceIte]; rfl
      have hhead1 : (andStarT (shift off1 p) (rStarT (.var z1))).eval op γ =
          (andStarT (shift off2 p) (xorStarT (rStarT (.var w2)) (rStarT (.var w2)))).eval op γbase := by
        simp only [eval_andStarT, eval_rStarT, eval_xorStarT, MagmaTerm.eval, hγ_p, hγ_z]
      have hhead2 : (andStarT (shift off1 q) (rStarT (.var z1))).eval op γ =
          (andStarT (shift off2 q) (xorStarT (rStarT (.var w2)) (rStarT (.var w2)))).eval op γbase := by
        simp only [eval_andStarT, eval_rStarT, eval_xorStarT, MagmaTerm.eval, hγ_q, hγ_z]
      refine ⟨γ, ?_, ?_, ?_⟩
      · intro n hn; rw [packMul3_cons_2] at hn; exact hγ_out n hn
      · rw [packMul3_cons_1, packMulStar3_cons_1]
        cases rest with
        | nil => exact hhead1
        | cons r0 rs =>
            have hne1 : (packMul3 (z1 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul3]
            have hne2 : (packMulStar3 (w2 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar3]
            rw [foldXor3_cons_1 _ _ hne1, foldXor3_cons_1 _ _ hne2, eval_xorStarT, eval_xorStarT, hhead1]
            congr 1
            have hvr := foldXor3_varsIn (lo := z1 + 1) (hi := (packMul3 (z1 + 1) (r0 :: rs)).2)
              _ hne1 (packMul3_varsIn (z1 + 1) (r0 :: rs))
            have hcongr : (foldXor3 (packMul3 (z1 + 1) (r0 :: rs)).1).1.eval op γ =
                (foldXor3 (packMul3 (z1 + 1) (r0 :: rs)).1).1.eval op γrest := by
              apply eval_congr_varsIn op _ hvr.1
              intro n hlo _
              have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
              have h2 : n ≠ z1 := by omega
              simp [γ, h1, h2]
            rw [hcongr, hrest_1]
      · rw [packMul3_cons_1, packMulStar3_cons_1]
        cases rest with
        | nil => exact hhead2
        | cons r0 rs =>
            have hne1 : (packMul3 (z1 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul3]
            have hne2 : (packMulStar3 (w2 + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar3]
            rw [foldXor3_cons_2 _ _ hne1, foldXor3_cons_2 _ _ hne2, eval_xorStarT, eval_xorStarT, hhead2]
            congr 1
            have hvr := foldXor3_varsIn (lo := z1 + 1) (hi := (packMul3 (z1 + 1) (r0 :: rs)).2)
              _ hne1 (packMul3_varsIn (z1 + 1) (r0 :: rs))
            have hcongr : (foldXor3 (packMul3 (z1 + 1) (r0 :: rs)).1).2.eval op γ =
                (foldXor3 (packMul3 (z1 + 1) (r0 :: rs)).1).2.eval op γrest := by
              apply eval_congr_varsIn op _ hvr.2
              intro n hlo _
              have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
              have h2 : n ≠ z1 := by omega
              simp [γ, h1, h2]
            rw [hcongr, hrest_2]

theorem eval_foldXor3_packMulStar3_eq {M : Type} (op : M → M → M)
    (hzero : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ w ∈ Retract3 op,
      andStarEval op a (xorStarEval op w w) = andStarEval op b (xorStarEval op w w))
    (off : ℕ) : ∀ (L : List (MagmaTerm × MagmaTerm)),
      (∀ r ∈ L, InRetract3 r.1 ∧ InRetract3 r.2) →
      ∀ γ : ℕ → M,
        (foldXor3 (packMulStar3 off L).1).1.eval op γ =
          (foldXor3 (packMulStar3 off L).1).2.eval op γ
  | [], _, _ => rfl
  | (p, q) :: rest, hR, γ => by
      have hpq := hR (p, q) (List.mem_cons_self ..)
      set w := off + max (maxVar p) (maxVar q)
      have hhead : (andStarT (shift off p) (xorStarT (rStarT (.var w)) (rStarT (.var w)))).eval op γ =
          (andStarT (shift off q) (xorStarT (rStarT (.var w)) (rStarT (.var w)))).eval op γ := by
        simp only [eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval, eval_shift]
        exact hzero _ (hpq.1 op _) _ (hpq.2 op _) _ (rStarEval_mem op _)
      rw [packMulStar3_cons_1]
      cases rest with
      | nil => exact hhead
      | cons r0 rs =>
          have hne : (packMulStar3 (w + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar3]
          rw [foldXor3_cons_1 _ _ hne, foldXor3_cons_2 _ _ hne, eval_xorStarT, eval_xorStarT, hhead]
          congr 1
          exact eval_foldXor3_packMulStar3_eq op hzero (w + 1) (r0 :: rs)
            (fun r hr => hR r (List.mem_cons_of_mem _ hr)) γ

/-- Splits `packMul3` with the absorption law `and(p, or(p, q)) = p` and `or(p, q) = or(q,
p)`, without `oneT`. -/
theorem peel_packMul3 {M : Type} (op : M → M → M)
    (heps : SubsetEps (Retract3 op) (xorStarEval op))
    (habs : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, andStarEval op a (orStarEval op a b) = a)
    (horc : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, orStarEval op a b = orStarEval op b a)
    (hzero : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ w ∈ Retract3 op,
      andStarEval op a (xorStarEval op w w) = andStarEval op b (xorStarEval op w w)) :
    ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)),
      (∀ r ∈ L, InRetract3 r.1 ∧ InRetract3 r.2) →
      (∀ γ : ℕ → M, (foldXor3 (packMul3 off L).1).1.eval op γ =
        (foldXor3 (packMul3 off L).1).2.eval op γ) →
      MModels op L
  | _, [], _, _, _, hr, _ => absurd hr List.not_mem_nil
  | off, (p, q) :: rest, hR, hfold, r, hr, γ => by
      have hB : ∀ x ∈ Retract3 op, ∀ y ∈ Retract3 op, xorStarEval op x y ∈ Retract3 op :=
        fun _ _ _ _ => xorStarEval_mem op _ _
      have hpq := hR (p, q) (List.mem_cons_self ..)
      set m := max (maxVar p) (maxVar q)
      set z := off + m
      have hhead_mul : ∀ δ : ℕ → M,
          andStarEval op ((shift off p).eval op δ) (rStarEval op (δ z)) =
          andStarEval op ((shift off q).eval op δ) (rStarEval op (δ z)) := by
        intro δ
        cases rest with
        | nil =>
            have h := hfold δ
            rw [packMul3_cons_1] at h
            simpa [packMul3, foldXor3, eval_andStarT, eval_rStarT, MagmaTerm.eval] using h
        | cons r0 rs =>
            let off2 := (packMul3 (z + 1) (r0 :: rs)).2
            obtain ⟨δ', hδ'_out, hδ'_1, hδ'_2⟩ :=
              exists_assign_match_star3 op δ (z + 1) off2 (r0 :: rs) (le_refl off2)
            have htail_eq :
                (foldXor3 (packMul3 (z + 1) (r0 :: rs)).1).1.eval op δ' =
                (foldXor3 (packMul3 (z + 1) (r0 :: rs)).1).2.eval op δ' := by
              rw [hδ'_1, hδ'_2]
              exact eval_foldXor3_packMulStar3_eq op hzero off2 (r0 :: rs)
                (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) δ
            have hne : (packMul3 (z + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul3]
            have h := hfold δ'
            rw [packMul3_cons_1] at h
            rw [foldXor3_cons_1 _ _ hne, foldXor3_cons_2 _ _ hne, eval_xorStarT, eval_xorStarT] at h
            rw [htail_eq] at h
            have htail_mem := (foldXor3_inRetract3 (packMul3 (z + 1) (r0 :: rs)).1
              (packMul3_inRetract3 (z + 1) (r0 :: rs))).2 op δ'
            have hcancel := subset_eps_right_cancel (Retract3 op) (xorStarEval op) hB heps
              htail_mem (andStarEval_mem op _ _) (andStarEval_mem op _ _) h
            simp only [eval_rStarT, MagmaTerm.eval] at hcancel
            have hp_eq : (shift off p).eval op δ' = (shift off p).eval op δ :=
              eval_congr_varsIn op _ (varsIn_shift off p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p)))
                (fun n _ hhi => hδ'_out n (Or.inl (by omega)))
            have hq_eq : (shift off q).eval op δ' = (shift off q).eval op δ :=
              eval_congr_varsIn op _ (varsIn_shift off q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q)))
                (fun n _ hhi => hδ'_out n (Or.inl (by omega)))
            have hz_eq : δ' z = δ z := hδ'_out z (Or.inl (by omega))
            rwa [hp_eq, hq_eq, hz_eq] at hcancel
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · -- Substitute `z := orInner3Eval op (p.eval op γ) (q.eval op γ)` so `rStarEval (δ z) = orStarEval p q`.
        let pv := p.eval op γ
        let qv := q.eval op γ
        let δ : ℕ → M := fun n =>
          if off ≤ n ∧ n < z then γ (n - off)
          else orInner3Eval op pv qv
        have hmul := hhead_mul δ
        have hpδ : (shift off p).eval op δ = pv := by
          rw [eval_shift]
          apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
          intro n hn
          have hc : off ≤ n + off ∧ n + off < z := by omega
          simp only [δ, ite_eq_left hc]; congr 1; omega
        have hqδ : (shift off q).eval op δ = qv := by
          rw [eval_shift]
          apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
          intro n hn
          have hc : off ≤ n + off ∧ n + off < z := by omega
          simp only [δ, ite_eq_left hc]; congr 1; omega
        have hzδ : rStarEval op (δ z) = orStarEval op pv qv := by
          have hc : ¬ (off ≤ z ∧ z < z) := by omega
          simp only [δ, hc, ↓reduceIte]; rfl
        rw [hpδ, hqδ, hzδ, habs pv (hpq.1 op γ) qv (hpq.2 op γ),
            horc pv (hpq.1 op γ) qv (hpq.2 op γ), habs qv (hpq.2 op γ) pv (hpq.1 op γ)] at hmul
        exact hmul
      · have hrest_fold : ∀ δ : ℕ → M,
            (foldXor3 (packMul3 (z + 1) rest).1).1.eval op δ =
            (foldXor3 (packMul3 (z + 1) rest).1).2.eval op δ := by
          intro δ
          cases rest with
          | nil => rfl
          | cons r0 rs =>
              have hne : (packMul3 (z + 1) (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMul3]
              have h := hfold δ
              rw [packMul3_cons_1] at h
              rw [foldXor3_cons_1 _ _ hne, foldXor3_cons_2 _ _ hne, eval_xorStarT, eval_xorStarT] at h
              simp only [eval_andStarT, eval_rStarT, MagmaTerm.eval] at h
              rw [hhead_mul δ] at h
              exact subset_eps_left_cancel (Retract3 op) (xorStarEval op) heps
                (andStarEval_mem op _ _)
                ((foldXor3_inRetract3 _ (packMul3_inRetract3 (z + 1) (r0 :: rs))).1 op δ)
                ((foldXor3_inRetract3 _ (packMul3_inRetract3 (z + 1) (r0 :: rs))).2 op δ) h
        exact peel_packMul3 op heps habs horc hzero (z + 1) rest
          (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) hrest_fold r hr' γ

/-- Absorption-Based Tarski One-Basing Forward Direction. -/
theorem models_tarskiOneLaw3_of {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (heps : SubsetEps (Retract3 op) (xorStarEval op))
    (habs : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, andStarEval op a (orStarEval op a b) = a)
    (horc : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, orStarEval op a b = orStarEval op b a)
    (hzero : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ w ∈ Retract3 op,
      andStarEval op a (xorStarEval op w w) = andStarEval op b (xorStarEval op w w))
    (hR : ∀ r ∈ E, InRetract3 r.1 ∧ InRetract3 r.2)
    (hE : MModels op E) : MModels op [tarskiOneLaw3 E] := by
  have hpqG : ∀ γ : ℕ → M, pGamma3.eval op γ = qGamma3.eval op γ := by
    intro γ
    simp only [pGamma3, qGamma3, eval_xorStarT, eval_andStarT, eval_orStarT, eval_rStarT, MagmaTerm.eval]
    rw [habs _ (rStarEval_mem op _) _ (rStarEval_mem op _),
        horc _ (rStarEval_mem op _) _ (rStarEval_mem op _),
        hzero _ (rStarEval_mem op _) _ (rStarEval_mem op _) _ (rStarEval_mem op _)]
  have hfoldMul : ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)), MModels op L →
      ∀ γ : ℕ → M, (foldXor3 (packMul3 off L).1).1.eval op γ =
        (foldXor3 (packMul3 off L).1).2.eval op γ := by
    intro off L hL
    induction L generalizing off with
    | nil => intro _; rfl
    | cons r0 rest ih =>
        obtain ⟨p, q⟩ := r0
        intro γ
        have hpq : (shift off p).eval op γ = (shift off q).eval op γ := by
          rw [eval_shift, eval_shift]; exact hL (p, q) (List.mem_cons_self ..) _
        set z := off + max (maxVar p) (maxVar q)
        have hhead : (andStarT (shift off p) (rStarT (.var z))).eval op γ =
            (andStarT (shift off q) (rStarT (.var z))).eval op γ := by
          simp only [eval_andStarT, eval_rStarT, hpq]
        rw [packMul3_cons_1]
        cases rest with
        | nil => exact hhead
        | cons r1 rs =>
            have hne : (packMul3 (z + 1) (r1 :: rs)).1 ≠ [] := by cases r1; simp [packMul3]
            rw [foldXor3_cons_1 _ _ hne, foldXor3_cons_2 _ _ hne, eval_xorStarT, eval_xorStarT, hhead]
            congr 1
            exact ih (z + 1) (fun r hr => hL r (List.mem_cons_of_mem _ hr)) γ
  have hst : ∀ γ : ℕ → M, (tarskiPair3 E).1.eval op γ = (tarskiPair3 E).2.eval op γ := by
    intro γ
    simp only [tarskiPair3, eval_xorStarT]
    rw [hpqG γ, hfoldMul 10 E hE γ, eval_foldXor3_packMulStar3_eq op hzero _ E hR γ]
  intro r hr γ
  simp only [List.mem_singleton] at hr; subst hr
  simp only [tarskiOneLaw3, eval_rStarT, eval_xorStarT, MagmaTerm.eval]
  rw [hst γ]
  exact heps _ (rStarEval_mem op (γ 0)) _ (rStarEval_mem op (γ 1)) _ (rStarEval_mem op (γ 2))
    _ (xorStarEval_mem op _ _)

/-- Absorption-Based Tarski One-Basing Backward Direction. -/
theorem models_of_tarskiOneLaw3 {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (hR : ∀ r ∈ E, InRetract3 r.1 ∧ InRetract3 r.2)
    (hlaw : MModels op [tarskiOneLaw3 E]) :
    SubsetEps (Retract3 op) (xorStarEval op) ∧
    (∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, andStarEval op a (orStarEval op a b) = a) ∧
    (∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, orStarEval op a b = orStarEval op b a) ∧
    (∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ w ∈ Retract3 op,
      andStarEval op a (xorStarEval op w w) = andStarEval op b (xorStarEval op w w)) ∧
    MModels op E := by
  have hB : ∀ x ∈ Retract3 op, ∀ y ∈ Retract3 op, xorStarEval op x y ∈ Retract3 op :=
    fun _ _ _ _ => xorStarEval_mem op _ _
  obtain ⟨hi, _, hvar1, hvar2⟩ := tarskiPair3_varsIn E
  have hstep1 : ∀ γ₀ : ℕ → M,
      SubsetEps (Retract3 op) (xorStarEval op) ∧
      (tarskiPair3 E).1.eval op γ₀ = (tarskiPair3 E).2.eval op γ₀ := by
    intro γ₀
    let S := (tarskiPair3 E).1.eval op γ₀
    let T := (tarskiPair3 E).2.eval op γ₀
    have hS : S ∈ Retract3 op := xorStarEval_mem op _ _
    have hT : T ∈ Retract3 op := xorStarEval_mem op _ _
    have hdelta : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ u ∈ Retract3 op,
        b = xorStarEval op (xorStarEval op (xorStarEval op u u) (xorStarEval op a b))
              (xorStarEval op (xorStarEval op S T) a) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xu, rfl⟩
      let γ : ℕ → M := fun n => if n = 0 then xa else if n = 1 then xb else if n = 2 then xu else γ₀ n
      have h := hlaw _ (List.mem_singleton.mpr rfl) γ
      simp only [tarskiOneLaw3, eval_rStarT, eval_xorStarT, MagmaTerm.eval] at h
      have hS' : (tarskiPair3 E).1.eval op γ = S :=
        eval_congr_varsIn op _ hvar1 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      have hT' : (tarskiPair3 E).2.eval op γ = T :=
        eval_congr_varsIn op _ hvar2 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      simpa [γ, hS', hT'] using h
    obtain ⟨hc_zero, heps⟩ := subset_lemma9 (Retract3 op) (xorStarEval op) hB (xorStarEval_mem op S T) hdelta
    exact ⟨heps, subset_eps_eq_of_diff_eq_zero (Retract3 op) (xorStarEval op) hB heps hS hT hT (hc_zero T hT)⟩
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have heps := (hstep1 (fun _ => x₀)).1
    have hst : ∀ γ : ℕ → M, (tarskiPair3 E).1.eval op γ = (tarskiPair3 E).2.eval op γ :=
      fun γ => (hstep1 γ).2
    obtain ⟨_, hrid, -⟩ := subset_eps_identities (Retract3 op) (xorStarEval op) hB heps
    have hgamma : ∀ γ : ℕ → M, pGamma3.eval op γ = qGamma3.eval op γ := by
      intro γ
      let off1 := (packMul3 10 E).2
      obtain ⟨γ', hγ'_out, hU1, hU2⟩ := exists_assign_match_star3 op γ 10 off1 E (le_refl off1)
      have h := hst γ'
      simp only [tarskiPair3, eval_xorStarT] at h
      have hUs1 : (foldXor3 (packMulStar3 off1 E).1).1.eval op γ' =
          (foldXor3 (packMulStar3 off1 E).1).1.eval op γ := by
        cases E with
        | nil => simp only [packMulStar3, foldXor3, eval_rStarT, MagmaTerm.eval]; rw [hγ'_out 3 (Or.inl (by omega))]
        | cons r0 rs =>
            have hne : (packMulStar3 off1 (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar3]
            have hv := foldXor3_varsIn (lo := off1) (hi := (packMulStar3 off1 (r0 :: rs)).2)
              _ hne (packMulStar3_varsIn off1 (r0 :: rs))
            exact eval_congr_varsIn op _ hv.1 (fun n hlo _ => hγ'_out n (Or.inr hlo))
      have hUs2 : (foldXor3 (packMulStar3 off1 E).1).2.eval op γ' =
          (foldXor3 (packMulStar3 off1 E).1).2.eval op γ := by
        cases E with
        | nil => simp only [packMulStar3, foldXor3, eval_rStarT, MagmaTerm.eval]; rw [hγ'_out 3 (Or.inl (by omega))]
        | cons r0 rs =>
            have hne : (packMulStar3 off1 (r0 :: rs)).1 ≠ [] := by cases r0; simp [packMulStar3]
            have hv := foldXor3_varsIn (lo := off1) (hi := (packMulStar3 off1 (r0 :: rs)).2)
              _ hne (packMulStar3_varsIn off1 (r0 :: rs))
            exact eval_congr_varsIn op _ hv.2 (fun n hlo _ => hγ'_out n (Or.inr hlo))
      have hpG : pGamma3.eval op γ' = pGamma3.eval op γ :=
        eval_congr_varsIn op _ pGamma3_varsIn (fun n _ hhi => hγ'_out n (Or.inl hhi))
      have hqG : qGamma3.eval op γ' = qGamma3.eval op γ :=
        eval_congr_varsIn op _ qGamma3_varsIn (fun n _ hhi => hγ'_out n (Or.inl hhi))
      rw [hpG, hqG, hU1, hU2, hUs1, hUs2] at h
      have hm1 := (foldXor3_inRetract3 _ (packMulStar3_inRetract3 off1 E)).1 op γ
      have hm2 := (foldXor3_inRetract3 _ (packMulStar3_inRetract3 off1 E)).2 op γ
      rw [hrid (pGamma3.eval op γ) (inRetract3_xorStarT _ _ op γ) _ hm1,
          hrid (qGamma3.eval op γ) (inRetract3_xorStarT _ _ op γ) _ hm2] at h
      exact h
    -- First `a ∧ (a ∨ b) = a`: identify variables 5 and 6, and 7 and 8.
    have habs : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, andStarEval op a (orStarEval op a b) = a := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩
      let γ : ℕ → M := fun n => if n = 4 then xb else xa
      have h := hgamma γ
      simp only [pGamma3, qGamma3, eval_xorStarT, eval_andStarT, eval_orStarT, eval_rStarT, MagmaTerm.eval, γ] at h
      exact subset_eps_right_cancel (Retract3 op) (xorStarEval op) hB heps
        (xorStarEval_mem op _ _) (andStarEval_mem op _ _) (rStarEval_mem op _) h
    -- Then `x ∨ y = y ∨ x`, from `habs` with variables 7 and 8 identified.
    have horc : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, orStarEval op a b = orStarEval op b a := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩
      let γ : ℕ → M := fun n => if n = 5 then xa else if n = 6 then xb else xa
      have h := hgamma γ
      simp only [pGamma3, qGamma3, eval_xorStarT, eval_andStarT, eval_orStarT, eval_rStarT, MagmaTerm.eval, γ] at h
      rw [habs _ (rStarEval_mem op _) _ (rStarEval_mem op _)] at h
      have h1 := subset_eps_left_cancel (Retract3 op) (xorStarEval op) heps
        (rStarEval_mem op _) (xorStarEval_mem op _ _) (xorStarEval_mem op _ _) h
      exact subset_eps_right_cancel (Retract3 op) (xorStarEval op) hB heps
        (andStarEval_mem op _ _) (orStarEval_mem op _ _) (orStarEval_mem op _ _) h1
    -- Then `c ∧ (w ⊕ w) = d ∧ (w ⊕ w)`, from `habs` and `horc`.
    have hzero : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ w ∈ Retract3 op,
        andStarEval op a (xorStarEval op w w) = andStarEval op b (xorStarEval op w w) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xw, rfl⟩
      let γ : ℕ → M := fun n => if n = 7 then xa else if n = 8 then xb else if n = 9 then xw else xa
      have h := hgamma γ
      simp only [pGamma3, qGamma3, eval_xorStarT, eval_andStarT, eval_orStarT, eval_rStarT, MagmaTerm.eval, γ] at h
      rw [habs _ (rStarEval_mem op _) _ (rStarEval_mem op _),
          horc _ (rStarEval_mem op _) _ (rStarEval_mem op _)] at h
      have h1 := subset_eps_left_cancel (Retract3 op) (xorStarEval op) heps
        (rStarEval_mem op _) (xorStarEval_mem op _ _) (xorStarEval_mem op _ _) h
      exact subset_eps_left_cancel (Retract3 op) (xorStarEval op) heps
        (orStarEval_mem op _ _) (andStarEval_mem op _ _) (andStarEval_mem op _ _) h1
    have hUV : ∀ γ : ℕ → M,
        (foldXor3 (packMul3 10 E).1).1.eval op γ = (foldXor3 (packMul3 10 E).1).2.eval op γ := by
      intro γ
      have h := hst γ
      simp only [tarskiPair3, eval_xorStarT] at h
      rw [hgamma γ] at h
      have h1 := subset_eps_left_cancel (Retract3 op) (xorStarEval op) heps
        (inRetract3_xorStarT _ _ op γ) (xorStarEval_mem op _ _) (xorStarEval_mem op _ _) h
      let off1 := (packMul3 10 E).2
      rw [eval_foldXor3_packMulStar3_eq op hzero off1 E hR γ] at h1
      exact subset_eps_right_cancel (Retract3 op) (xorStarEval op) hB heps
        ((foldXor3_inRetract3 _ (packMulStar3_inRetract3 off1 E)).2 op γ)
        ((foldXor3_inRetract3 _ (packMul3_inRetract3 10 E)).1 op γ)
        ((foldXor3_inRetract3 _ (packMul3_inRetract3 10 E)).2 op γ) h1
    exact ⟨heps, habs, horc, hzero, peel_packMul3 op heps habs horc hzero 10 E hR hUV⟩
  · have hempty : ∀ x : M, False := fun x => hM ⟨x⟩
    refine ⟨fun x => (hempty x).elim, fun a => (hempty a).elim, fun a => (hempty a).elim,
            fun a => (hempty a).elim, fun _ _ γ => (hempty (γ 0)).elim⟩

/-! ## 3. The law `idempotentLaw` and its pairs of terms -/

def guardT3 : MagmaTerm := andStarT (rStarT (.var 0)) (rStarT (comb1 1 (.var 0)))
def valT3 (y : MagmaTerm) : MagmaTerm := rStarT (.ap tagVal y)
def obsT3 (t : MagmaTerm) : MagmaTerm := rStarT (.ap tagNb t)

noncomputable def idempotentInputTerm (e : ℕ) : MagmaTerm :=
  andStarT guardT3 (obsT3 (trG1 (enc (inputT (enCode cU) e))))

def idempotentAcceptTerm : MagmaTerm :=
  andStarT guardT3 (obsT3 (trG1 (enc accT)))

theorem idempotentTerms_one_var (e n : ℕ) (hn : n ≠ 0) :
    (idempotentInputTerm e).occurs n = false ∧ idempotentAcceptTerm.occurs n = false := by
  have hg : guardT3.occurs n = false := by
    simp [guardT3, occurs_andStarT, occurs_rStarT, MagmaTerm.occurs, Ne.symm hn, comb1_occurs n hn]
  have ho : ∀ t : MagmaTerm, t.occurs n = false → (obsT3 t).occurs n = false := fun t ht => by
    simp [obsT3, tagNb, occurs_rStarT, MagmaTerm.occurs, comb1_occurs n hn, ht]
  exact ⟨by simp [idempotentInputTerm, occurs_andStarT, hg, ho _ (trG1_occurs n hn _)],
         by simp [idempotentAcceptTerm, occurs_andStarT, hg, ho _ (trG1_occurs n hn _)]⟩

/-- The two terms are different for every `e`. -/
theorem idempotentInputTerm_ne_acceptTerm (e : ℕ) : idempotentInputTerm e ≠ idempotentAcceptTerm := by
  have hnonvar : ∀ t : BT, ∃ a b, trG1 t = .ap a b := fun t => by
    cases t with
    | k s => exact ⟨_, _, rfl⟩
    | ap a b => exact ⟨_, _, rfl⟩
  have htr_ne : trG1 (enc (inputT (enCode cU) e)) ≠ trG1 (enc accT) := by
    intro h
    simp only [inputT, accT, enc, trG1, tag1, List.ofFn_succ, List.ofFn_zero, List.foldl] at h
    have hL := (MagmaTerm.ap.inj h).1
    have hLR := (MagmaTerm.ap.inj hL).2
    obtain ⟨a, b, hab⟩ := hnonvar (enc (![enCode cU, enCont Cont.halt, enList [e], hnilT] (Fin.succ 0).succ))
    rw [hab] at hLR
    cases hLR
  intro h
  have hrStar_inj : Function.Injective rStarT := fun a b hab => by
    have := (MagmaTerm.ap.inj hab).1; exact (MagmaTerm.ap.inj this).1
  have hand_inj : ∀ g o1 o2, andStarT g o1 = andStarT g o2 → o1 = o2 := fun g o1 o2 heq => by
    have h1 := hrStar_inj heq
    have h2 := (MagmaTerm.ap.inj h1).1
    exact (MagmaTerm.ap.inj h2).2
  have ho := hand_inj guardT3 _ _ h
  have hnb := hrStar_inj ho
  exact htr_ne (MagmaTerm.ap.inj hnb).2

def rAssoc3 : MagmaTerm × MagmaTerm :=
  (andStarT (andStarT (rStarT (.var 0)) (rStarT (.var 1))) (rStarT (.var 2)),
   andStarT (rStarT (.var 0)) (andStarT (rStarT (.var 1)) (rStarT (.var 2))))
def rComm3 : MagmaTerm × MagmaTerm :=
  (andStarT (rStarT (.var 0)) (rStarT (.var 1)), andStarT (rStarT (.var 1)) (rStarT (.var 0)))
def rIdem3 : MagmaTerm × MagmaTerm :=
  (andStarT (rStarT (.var 0)) (rStarT (.var 0)), rStarT (.var 0))
def rDistrib3 : MagmaTerm × MagmaTerm :=
  (andStarT (rStarT (.var 0)) (xorStarT (rStarT (.var 1)) (rStarT (.var 2))),
   xorStarT (andStarT (rStarT (.var 0)) (rStarT (.var 1))) (andStarT (rStarT (.var 0)) (rStarT (.var 2))))
def rZero3 : MagmaTerm × MagmaTerm :=
  (andStarT (rStarT (.var 0)) (xorStarT (rStarT (.var 1)) (rStarT (.var 1))),
   xorStarT (rStarT (.var 1)) (rStarT (.var 1)))

def ringLaws3 : List (MagmaTerm × MagmaTerm) := [rAssoc3, rComm3, rIdem3, rDistrib3, rZero3]

def valGuard3 (k : ℕ) : MagmaTerm := (argVars k).foldl (fun acc v => andStarT acc (valT3 v)) guardT3

/-- The closure law for data, without `oneT`: `valGuard ∧ val(appData) = valGuard`. -/
def dataLaw3 (s : MSym) : MagmaTerm × MagmaTerm :=
  (andStarT (valGuard3 (MSym.ar s)) (valT3 (appDataT s)), valGuard3 (MSym.ar s))

def dataLaws3 : List (MagmaTerm × MagmaTerm) := dataSyms.map dataLaw3

/-- The guard of a machine rule, without `sigmaT`: finiteness is used in `enforcingRule` instead. -/
def machineGuard3 : MagmaTerm :=
  (argVars 8).foldl (fun acc v => andStarT acc (valT3 v)) guardT3

def machineLaw3 (a : Fin 19) : MagmaTerm × MagmaTerm :=
  (andStarT machineGuard3 (xorStarT (obsT3 (tr1 (encP (bigP a)))) (obsT3 (tr1 (encP (smallP a))))),
   xorStarT (rStarT (.var 0)) (rStarT (.var 0)))

def machineLaws3 : List (MagmaTerm × MagmaTerm) := (List.finRange 19).map machineLaw3

def baseLaws3 : List (MagmaTerm × MagmaTerm) := ringLaws3 ++ dataLaws3 ++ machineLaws3

/-- A single law that packs 59 equations and has models with an idempotent. -/
def idempotentLaw : MagmaTerm × MagmaTerm := tarskiOneLaw3 baseLaws3

theorem idempotentLaw_both_nonvar : (∃ a b, idempotentLaw.1 = .ap a b) ∧ (∃ a b, idempotentLaw.2 = .ap a b) :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem idempotentTerms_not_var (e : ℕ) : (∃ a b, idempotentInputTerm e = .ap a b) ∧ (∃ a b, idempotentAcceptTerm = .ap a b) :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem valGuard3_inRetract3 (k : ℕ) : InRetract3 (valGuard3 k) := by
  intro M op γ
  unfold valGuard3 guardT3
  have hgen : ∀ (l : List MagmaTerm) (init : MagmaTerm), init.eval op γ ∈ Retract3 op →
      (l.foldl (fun acc v => andStarT acc (valT3 v)) init).eval op γ ∈ Retract3 op := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons _ _ ih => intro _ _; exact ih _ (andStarEval_mem op _ _)
  exact hgen (argVars k) _ (andStarEval_mem op _ _)

theorem baseLaws3_inRetract3 : ∀ r ∈ baseLaws3, InRetract3 r.1 ∧ InRetract3 r.2 := by
  intro r hr
  simp only [baseLaws3, List.mem_append] at hr
  rcases hr with (h | h) | h
  · simp only [ringLaws3, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨inRetract3_andStarT _ _, inRetract3_andStarT _ _⟩
    · exact ⟨inRetract3_andStarT _ _, inRetract3_andStarT _ _⟩
    · exact ⟨inRetract3_andStarT _ _, inRetract3_rStarT _⟩
    · exact ⟨inRetract3_andStarT _ _, inRetract3_xorStarT _ _⟩
    · exact ⟨inRetract3_andStarT _ _, inRetract3_xorStarT _ _⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h
    exact ⟨inRetract3_andStarT _ _, valGuard3_inRetract3 _⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
    exact ⟨inRetract3_andStarT _ _, inRetract3_xorStarT _ _⟩

/-! ## 4. Accepting runs: every model of the law identifies the two terms -/

theorem eval_valGuard3_fold {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ (l : List MagmaTerm) (init : MagmaTerm),
      (l.foldl (fun acc v => andStarT acc (valT3 v)) init).eval op γ =
        l.foldl (fun a v => andStarEval op a ((valT3 v).eval op γ)) (init.eval op γ)
  | [], _ => rfl
  | _ :: xs, init => eval_valGuard3_fold op γ xs (andStarT init _)

theorem foldl_and3_eq_g {M : Type} (op : M → M → M) (g : M)
    (hassoc : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ c ∈ Retract3 op,
      andStarEval op (andStarEval op a b) c = andStarEval op a (andStarEval op b c))
    (hg : g ∈ Retract3 op) :
    ∀ (l : List M), (∀ x ∈ l, andStarEval op g x = g) →
      l.foldl (andStarEval op) g = g
  | [], _ => rfl
  | x :: xs, hx => by
      simp only [List.foldl_cons, hx x (List.mem_cons_self ..)]
      exact foldl_and3_eq_g op g hassoc hg xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem guardT3_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    guardT3.eval op γ = guardT3.eval op γ' := by
  simp [guardT3, eval_andStarT, eval_rStarT, MagmaTerm.eval, h, comb1_eval_congr op h]

/-- If `0 ∈ U e`, every model of the law identifies the two terms. -/
theorem idempotentLaw_accept {e : ℕ} (hacc : 0 ∈ U e) {M : Type} {op : M → M → M}
    (hlaw : MModels op [idempotentLaw]) (γ : ℕ → M) :
    (idempotentInputTerm e).eval op γ = idempotentAcceptTerm.eval op γ := by
  obtain ⟨heps, _, _, _, hBase⟩ := models_of_tarskiOneLaw3 op baseLaws3 baseLaws3_inRetract3 hlaw
  have hB : ∀ x ∈ Retract3 op, ∀ y ∈ Retract3 op, xorStarEval op x y ∈ Retract3 op :=
    fun _ _ _ _ => xorStarEval_mem op _ _
  have hassoc : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ c ∈ Retract3 op,
      andStarEval op (andStarEval op a b) c = andStarEval op a (andStarEval op b c) := by
    rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xc, rfl⟩
    have h := hBase rAssoc3 (by simp [baseLaws3, ringLaws3]) (fun n => match n with | 0 => xa | 1 => xb | _ => xc)
    simpa [rAssoc3, eval_andStarT, eval_rStarT, MagmaTerm.eval] using h
  have hdistrib : ∀ a ∈ Retract3 op, ∀ b ∈ Retract3 op, ∀ c ∈ Retract3 op,
      andStarEval op a (xorStarEval op b c) = xorStarEval op (andStarEval op a b) (andStarEval op a c) := by
    rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xc, rfl⟩
    have h := hBase rDistrib3 (by simp [baseLaws3, ringLaws3]) (fun n => match n with | 0 => xa | 1 => xb | _ => xc)
    simpa [rDistrib3, eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval] using h
  have and_eq_of_xor_zero : ∀ {c p q z : M}, c ∈ Retract3 op → p ∈ Retract3 op → q ∈ Retract3 op →
      z ∈ Retract3 op → andStarEval op c (xorStarEval op p q) = xorStarEval op z z →
      andStarEval op c p = andStarEval op c q := by
    intro c p q z hc hp hq hz h
    rw [hdistrib c hc p hp q hq] at h
    exact subset_eps_eq_of_diff_eq_zero (Retract3 op) (xorStarEval op) hB heps
      (andStarEval_mem op c p) (andStarEval_mem op c q) hz h
  let a₀ : M := γ 0
  let γ0 : ℕ → M := fun _ => a₀
  let g : M := guardT3.eval op γ0
  have hg : g ∈ Retract3 op := andStarEval_mem op _ _
  let valA : M → M := fun y => rStarEval op (op (tagVal.eval op γ0) y)
  let obsA : M → M := fun y => rStarEval op (op (tagNb.eval op γ0) y)
  have hdata : ∀ u : T, dataG u = true →
      andStarEval op g (valA ((trG1 (enc u)).eval op γ0)) = g := by
    intro u hu
    induction u with
    | app s args ih =>
        simp only [dataG, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
          forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hu
        obtain ⟨⟨hp, hnr⟩, hargs⟩ := hu
        have hs_mem : s ∈ dataSyms := mem_dataSyms_of hp hnr
        let δ : ℕ → M := fun n =>
          match n with
          | 0 => a₀
          | k + 1 => if hk : k < MSym.ar s then (trG1 (enc (args ⟨k, hk⟩))).eval op γ0 else a₀
        have hdl := hBase (dataLaw3 s) (by simp only [baseLaws3, List.mem_append]; left; right; exact List.mem_map.mpr ⟨s, hs_mem, rfl⟩) δ
        simp only [dataLaw3, eval_andStarT] at hdl
        have hvg : (valGuard3 (MSym.ar s)).eval op δ = g := by
          rw [valGuard3, eval_valGuard3_fold, guardT3_eval_congr op (γ := δ) (γ' := γ0) rfl]
          have hfm : ∀ (l : List MagmaTerm) (init : M),
              l.foldl (fun a v => andStarEval op a ((valT3 v).eval op δ)) init =
              (l.map fun v => (valT3 v).eval op δ).foldl (andStarEval op) init := by
            intro l init; induction l generalizing init with | nil => rfl | cons _ _ ihl => simp [ihl]
          rw [hfm]
          apply foldl_and3_eq_g op g hassoc hg
          intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
          have hv_eq : (valT3 (.var (i.val + 1))).eval op δ = valA ((trG1 (enc (args i))).eval op γ0) := by
            simp only [valT3, eval_rStarT, MagmaTerm.eval, tagVal_eval_congr op (γ := δ) (γ' := γ0) rfl, valA]
            simp [δ, i.isLt]
          rw [hv_eq]
          exact ih i (hargs i)
        have happ : (appDataT s).eval op δ = (trG1 (enc (.app s args))).eval op γ0 := by
          rw [appDataT, enc, trG1_foldl, eval_foldl, eval_foldl,
              tag1_eval_congr op (γ := δ) (γ' := γ0) rfl]
          congr 1
          simp only [argVars, List.map_map, List.map_ofFn]
          rw [List.ofFn_eq_map]
          apply List.map_congr_left
          intro i _; simp [δ, i.isLt, MagmaTerm.eval]
        have hvt_eq : (valT3 (appDataT s)).eval op δ = valA ((trG1 (enc (.app s args))).eval op γ0) := by
          simp only [valT3, eval_rStarT, MagmaTerm.eval, valA, happ, tagVal_eval_congr op (γ := δ) (γ' := γ0) rfl]
        rwa [hvg, hvt_eq] at hdl
  have hmach_inst : ∀ (a : Fin 19) (θ : ℕ → T), (∀ k < 8, dataG (θ k) = true) →
      andStarEval op g (obsA ((trG1 (enc ((bigP a).subst θ))).eval op γ0)) =
      andStarEval op g (obsA ((trG1 (enc ((smallP a).subst θ))).eval op γ0)) := by
    intro a θ hθ
    let δ : ℕ → M := fun n =>
      match n with
      | 0 => a₀
      | k + 1 => (trG1 (enc (θ k))).eval op γ0
    have hml := hBase (machineLaw3 a) (by simp only [baseLaws3, List.mem_append]; right; exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩) δ
    simp only [machineLaw3, eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval] at hml
    have hmg : machineGuard3.eval op δ = g := by
      rw [machineGuard3, eval_valGuard3_fold, guardT3_eval_congr op (γ := δ) (γ' := γ0) rfl]
      have hfm : ∀ (l : List MagmaTerm) (init : M),
          l.foldl (fun a v => andStarEval op a ((valT3 v).eval op δ)) init =
          (l.map fun v => (valT3 v).eval op δ).foldl (andStarEval op) init := by
        intro l init; induction l generalizing init with | nil => rfl | cons _ _ ihl => simp [ihl]
      rw [hfm]
      apply foldl_and3_eq_g op g hassoc hg
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      have hv_eq : (valT3 (.var (i.val + 1))).eval op δ = valA ((trG1 (enc (θ i.val))).eval op γ0) := by
        simp only [valT3, eval_rStarT, MagmaTerm.eval, tagVal_eval_congr op (γ := δ) (γ' := γ0) rfl, valA, δ]
      rw [hv_eq]
      exact hdata (θ i.val) (hθ i.val i.isLt)
    have htr_sub : ∀ p : PT,
        (tr1 (encP p)).eval op δ = (trG1 (enc (p.subst θ))).eval op γ0 := by
      intro p
      induction p with
      | var k => rfl
      | app s ps ih =>
          rw [Pat.subst, encP, enc, tr1_foldl, trG1_foldl, eval_foldl, eval_foldl]
          simp only [tr1, trG1, List.map_ofFn]
          rw [tag1_eval_congr op (γ := δ) (γ' := γ0) rfl]
          congr 1; apply congrArg List.ofFn; funext i; exact ih i
    rw [hmg, obsT3, obsT3, eval_rStarT, eval_rStarT, MagmaTerm.eval, MagmaTerm.eval,
        tagNb_eval_congr op (γ := δ) (γ' := γ0) rfl, htr_sub (bigP a), htr_sub (smallP a)] at hml
    exact and_eq_of_xor_zero hg (rStarEval_mem op _) (rStarEval_mem op _) (rStarEval_mem op _) hml
  have hstep : ∀ {c c' : T}, MStep c c' → cfgG c = true →
      cfgG c' = true ∧
      andStarEval op g (obsA ((trG1 (enc c)).eval op γ0)) =
      andStarEval op g (obsA ((trG1 (enc c')).eval op γ0)) := by
    intro c c' hst hc
    obtain ⟨b, θ, rfl, rfl⟩ := hst
    obtain ⟨hcfgL, hcfgR⟩ := check_m_cfg b
    let θ' : ℕ → T := fun x => if (mL b).occ x ≠ 0 then θ x else tz
    have hθ'_data : ∀ x, dataG (θ' x) = true := by
      intro x
      by_cases hx : (mL b).occ x ≠ 0
      · simp only [θ', ite_eq_left hx]
        exact dataG_of_cfgB_subst θ (mL b) hcfgL hc x hx
      · simp only [θ', ite_eq_right hx]
        exact dataG_tz
    have hL_eq : (mL b).subst θ = (mL b).subst θ' :=
      subst_congr_occ (mL b) (fun x hx => by simp [θ', hx])
    have hR_eq : (mR b).subst θ = (mR b).subst θ' :=
      subst_congr_occ (mR b) (fun x hx => by
        have hx' : (mL b).occ x ≠ 0 := (mvars b x).mpr hx
        simp [θ', hx'])
    rw [hL_eq, hR_eq]
    refine ⟨cfgG_subst_of_cfgB θ' hθ'_data (mR b) hcfgR, ?_⟩
    have hm := hmach_inst ⟨b.val, by omega⟩ θ' (fun k _ => hθ'_data k)
    simp only [bigP, smallP, show (⟨b.val, by omega⟩ : Fin 19).val < 18 from b.isLt, dite_eq_left] at hm
    exact hm.symm
  have hmrun : ∀ {c c' : T}, MRun c c' → cfgG c = true →
      cfgG c' = true ∧
      andStarEval op g (obsA ((trG1 (enc c)).eval op γ0)) =
      andStarEval op g (obsA ((trG1 (enc c')).eval op γ0)) := by
    intro c c' hr hc
    induction hr with
    | refl => exact ⟨hc, rfl⟩
    | tail _ hs ih =>
        obtain ⟨hc1, he1⟩ := ih
        obtain ⟨hc2, he2⟩ := hstep hs hc1
        exact ⟨hc2, he1.trans he2⟩
  obtain ⟨H, hrun⟩ := halt_sim cU [e] [0] hnilT (halts_of_U cU_spec hacc)
  obtain ⟨hcfg_end, heq_run⟩ := hmrun hrun (cfgG_inputT e)
  have hH_data : dataG H = true := dataG_of_cfgG_cR H hcfg_end
  let θ18 := sub8 tz tz tz tz tz tz tz H
  have hθ18 : ∀ k < 8, dataG (θ18 k) = true := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [θ18, sub8, dataG_tz, hH_data]
  have h18 := hmach_inst 18 θ18 hθ18
  have e1 : cR .halt [0] H = (bigP 18).subst θ18 := by
    simp [bigP, pR, pkhalt, pcons, pz, pnil, V, Pat.subst, θ18, sub8, cR, enCont, enList, enNum]
  have e2 : accT = (smallP 18).subst θ18 := by
    simp [smallP, pacc, Pat.subst, accT]
  rw [← e1, ← e2] at h18
  have hfinal : andStarEval op g (obsA ((trG1 (enc (inputT (enCode cU) e))).eval op γ0)) =
      andStarEval op g (obsA ((trG1 (enc accT)).eval op γ0)) := heq_run.trans h18
  simp only [idempotentInputTerm, idempotentAcceptTerm, eval_andStarT, obsT3, eval_rStarT, MagmaTerm.eval]
  rw [guardT3_eval_congr op (γ := γ) (γ' := γ0) rfl,
      tagNb_eval_congr op (γ := γ) (γ' := γ0) rfl,
      trG1_eval_congr op (γ := γ) (γ' := γ0) rfl,
      trG1_eval_congr op (γ := γ) (γ' := γ0) rfl]
  exact hfinal

/-! ## 5. Rejecting runs: a finite model with the idempotent `.inl 0` -/

/-- The magma `B3 = Fin 3`, with `b3Op 0 0 = 0`. -/
def b3Op : Fin 3 → Fin 3 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨0, by omega⟩

theorem b3Op_zero_idem : b3Op ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
theorem b3_rStar_range : ∀ x : Fin 3, rStarEval b3Op x = ⟨0, by omega⟩ ∨ rStarEval b3Op x = ⟨1, by omega⟩ := by decide
theorem b3_rStar_zero : rStarEval b3Op ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
theorem b3_rStar_one : rStarEval b3Op ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
theorem b3_rStar_two : rStarEval b3Op ⟨2, by omega⟩ = ⟨0, by omega⟩ := rfl
theorem b3_r3_zero : r3Eval b3Op ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
theorem b3_r3_one : r3Eval b3Op ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl

theorem b3_eps : ∀ x y z w : Fin 3,
    (x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩) →
    (y = ⟨0, by omega⟩ ∨ y = ⟨1, by omega⟩) →
    (z = ⟨0, by omega⟩ ∨ z = ⟨1, by omega⟩) →
    (w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩) →
    y = xorStarEval b3Op (xorStarEval b3Op (xorStarEval b3Op z z) (xorStarEval b3Op x y))
          (xorStarEval b3Op (xorStarEval b3Op w w) x) := by decide

theorem b3_abs : ∀ a b : Fin 3,
    (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) → (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) →
    andStarEval b3Op a (orStarEval b3Op a b) = a := by decide

theorem b3_or_comm : ∀ a b : Fin 3,
    (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) → (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) →
    orStarEval b3Op a b = orStarEval b3Op b a := by decide

theorem b3_and_zero_const : ∀ a b w : Fin 3,
    (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) → (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) →
    (w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩) →
    andStarEval b3Op a (xorStarEval b3Op w w) = andStarEval b3Op b (xorStarEval b3Op w w) := by decide

theorem b3_ring : ∀ a b c : Fin 3,
    (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) → (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) →
    (c = ⟨0, by omega⟩ ∨ c = ⟨1, by omega⟩) →
    andStarEval b3Op (andStarEval b3Op a b) c = andStarEval b3Op a (andStarEval b3Op b c) ∧
    andStarEval b3Op a b = andStarEval b3Op b a ∧
    andStarEval b3Op a a = a ∧
    andStarEval b3Op a (xorStarEval b3Op b c) = xorStarEval b3Op (andStarEval b3Op a b) (andStarEval b3Op a c) ∧
    andStarEval b3Op a (xorStarEval b3Op b b) = xorStarEval b3Op b b ∧
    andStarEval b3Op ⟨0, by omega⟩ a = ⟨0, by omega⟩ ∧
    andStarEval b3Op ⟨1, by omega⟩ a = a ∧
    xorStarEval b3Op a a = ⟨0, by omega⟩ := by decide

section ModelB3

variable {D : Type} (A : Alg msig D) (bot : D)

def rVal3 : ME1 D → Fin 3
  | .c => ⟨1, by omega⟩
  | .sig n => if n.val = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  | .valOut => ⟨1, by omega⟩
  | .nbOut => ⟨1, by omega⟩
  | _ => ⟨0, by omega⟩

theorem rVal3_mem01 (e : ME1 D) : rVal3 e = ⟨0, by omega⟩ ∨ rVal3 e = ⟨1, by omega⟩ := by
  cases e with
  | sig n => by_cases h : n.val = 1 <;> simp [rVal3, h]
  | _ => simp [rVal3]

theorem b3_r3_rVal3 (e : ME1 D) : r3Eval b3Op (rVal3 e) = rVal3 e := by
  rcases rVal3_mem01 e with h | h <;> rw [h] <;> rfl

open Classical in
noncomputable def me1Op3 : (Fin 3 ⊕ ME1 D) → (Fin 3 ⊕ ME1 D) → (Fin 3 ⊕ ME1 D)
  | .inl b1, .inl b2 => .inl (b3Op b1 b2)
  | .inl _, .inr _ => .inr .junk0
  | .inr e, .inl _ => match e with | .c => .inr (.sig 0) | _ => .inr .junk0
  | .inr e1, .inr e2 =>
      if e1 = e2 then .inl (rVal3 e1)
      else
        match e1 with
        | .sig n =>
            match e2 with
            | .c => if h : n.val + 1 < 82 then .inr (.sig ⟨n.val + 1, h⟩) else .inr .junk0
            | .sig m =>
                if m.val = 0 ∧ 1 ≤ n.val ∧ n.val ≤ 76 then
                  match decode (n.val - 1) with
                  | some s => .inr (.cg ((curAlg A bot).cst s))
                  | none => .inr .junk0
                else .inr .junk0
            | .cg y =>
                if n.val = 78 then
                  if y.1.isVal then .inr .valOut else .inr .junk0
                else if n.val = 77 then
                  match y.1 with
                  | .val d => if d = bot then .inr .junk0 else .inr .nbOut
                  | .pap _ _ => .inr .junk0
                else .inr .junk0
            | _ => .inr .junk0
        | .cg x =>
            match e2 with
            | .cg y => .inr (.cg (if isGuardPap x.1 then vbot bot else (curAlg A bot).op x y))
            | _ => .inr .junk0
        | _ => .inr .junk0

theorem me1Op3_zero_idem : me1Op3 A bot (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩ := rfl

theorem rStar_me1Op3_inl (b : Fin 3) :
    rStarEval (me1Op3 A bot) (.inl b) = .inl (rStarEval b3Op b) := rfl

theorem rStar_me1Op3_inr (e : ME1 D) :
    rStarEval (me1Op3 A bot) (.inr e) = .inl (rVal3 e) := by
  simp only [rStarEval, r3Eval, me1Op3, ↓reduceIte]
  exact congrArg Sum.inl (b3_r3_rVal3 e)

theorem retract3_me1Op3_iff (x : Fin 3 ⊕ ME1 D) :
    x ∈ Retract3 (me1Op3 A bot) ↔
      ∃ b : Fin 3, (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) ∧ x = .inl b := by
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | inl b => exact ⟨rStarEval b3Op b, b3_rStar_range b, rfl⟩
    | inr e => exact ⟨rVal3 e, rVal3_mem01 e, rStar_me1Op3_inr A bot e⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨.inl b, ?_⟩
    rcases hb with rfl | rfl <;> rfl

theorem xorStar_me1Op3_inl (b1 b2 : Fin 3) :
    xorStarEval (me1Op3 A bot) (.inl b1) (.inl b2) = .inl (xorStarEval b3Op b1 b2) := rfl
theorem andStar_me1Op3_inl (b1 b2 : Fin 3) :
    andStarEval (me1Op3 A bot) (.inl b1) (.inl b2) = .inl (andStarEval b3Op b1 b2) := rfl
theorem orStar_me1Op3_inl (b1 b2 : Fin 3) :
    orStarEval (me1Op3 A bot) (.inl b1) (.inl b2) = .inl (orStarEval b3Op b1 b2) := rfl

open Classical in
theorem guardT3_me1Op3_eval (x : Fin 3 ⊕ ME1 D) :
    guardT3.eval (me1Op3 A bot) (fun _ => x) =
      if x = .inr .c then (.inl ⟨1, by omega⟩ : Fin 3 ⊕ ME1 D) else .inl ⟨0, by omega⟩ := by
  simp only [guardT3, comb1, eval_andStarT, eval_rStarT, MagmaTerm.eval]
  cases x with
  | inl b =>
      have hne : (Sum.inl b : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
      rw [ite_eq_right hne]
      change (Sum.inl (andStarEval b3Op (rStarEval b3Op b) (rStarEval b3Op (b3Op (b3Op b (b3Op b b)) b))) : Fin 3 ⊕ ME1 D) = _
      fin_cases b <;> rfl
  | inr e =>
      cases e with
      | c =>
          simp only [↓reduceIte, rStar_me1Op3_inr, rVal3]
          have h0 : me1Op3 A bot (.inr .c) (me1Op3 A bot (.inr .c) (.inr .c)) = .inr (.sig 0) := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr (.sig 0)) (.inr .c) = .inr (.sig 1) := by
            simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]
          rfl
      | junk0 =>
          have hne : (Sum.inr ME1.junk0 : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr .junk0) (me1Op3 A bot (.inr .junk0) (.inr .junk0)) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr .junk0) = .inl ⟨0, by omega⟩ := by
            simp [me1Op3, rVal3]
          rw [h0, h1, rStar_me1Op3_inl]; rfl
      | sig n =>
          have hne : (Sum.inr (ME1.sig n) : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr (.sig n)) (me1Op3 A bot (.inr (.sig n)) (.inr (.sig n))) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr (.sig n)) = .inr .junk0 := by simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]
          rcases rVal3_mem01 (.sig n : ME1 D) with hr | hr <;> rw [hr] <;> rfl
      | cg z =>
          have hne : (Sum.inr (ME1.cg z) : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr (.cg z)) (me1Op3 A bot (.inr (.cg z)) (.inr (.cg z))) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr (.cg z)) = .inr .junk0 := by simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]; rfl
      | valOut =>
          have hne : (Sum.inr ME1.valOut : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr .valOut) (me1Op3 A bot (.inr .valOut) (.inr .valOut)) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr .valOut) = .inr .junk0 := by simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]; rfl
      | nbOut =>
          have hne : (Sum.inr ME1.nbOut : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr .nbOut) (me1Op3 A bot (.inr .nbOut) (.inr .nbOut)) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr .nbOut) = .inr .junk0 := by simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]; rfl
      | junk1 =>
          have hne : (Sum.inr ME1.junk1 : Fin 3 ⊕ ME1 D) ≠ .inr .c := by simp
          rw [ite_eq_right hne, rStar_me1Op3_inr]
          have h0 : me1Op3 A bot (.inr .junk1) (me1Op3 A bot (.inr .junk1) (.inr .junk1)) = .inr .junk0 := by
            simp [me1Op3]
          have h1 : me1Op3 A bot (.inr .junk0) (.inr .junk1) = .inr .junk0 := by simp [me1Op3]
          rw [h0, h1, rStar_me1Op3_inr]; rfl

theorem comb1_me1Op3_at_c (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) :
    ∀ n (hn : n < 82), (comb1 n (.var 0)).eval (me1Op3 A bot) γ = .inr (.sig ⟨n, hn⟩)
  | 0, _ => by
      simp only [comb1, MagmaTerm.eval, hc]
      have hcc : me1Op3 A bot (.inr .c) (.inr .c) = .inl ⟨1, by omega⟩ := by simp [me1Op3, rVal3]
      rw [hcc]; simp [me1Op3]
  | n + 1, hn => by
      simp only [comb1, MagmaTerm.eval]
      rw [comb1_me1Op3_at_c γ hc n (by omega), hc]
      simp [me1Op3, hn]

theorem tag1_me1Op3_at_c (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) (s : MSym) :
    (tag1 s).eval (me1Op3 A bot) γ = .inr (.cg ((curAlg A bot).cst s)) := by
  have hs := code_lt s
  simp only [tag1, MagmaTerm.eval]
  rw [comb1_me1Op3_at_c A bot γ hc (code s + 1) (by omega),
      comb1_me1Op3_at_c A bot γ hc 0 (by omega)]
  simp [me1Op3, show code s + 1 ≤ 76 by omega, decode_code]

open Classical in
theorem valT3_me1Op3_at_c (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) (y : Fin 3 ⊕ ME1 D) :
    rStarEval (me1Op3 A bot) (me1Op3 A bot (tagVal.eval (me1Op3 A bot) γ) y) =
      if (∃ d : D, y = .inr (.cg ⟨.val d, trivial⟩)) then (.inl ⟨1, by omega⟩ : Fin 3 ⊕ ME1 D)
      else .inl ⟨0, by omega⟩ := by
  rw [tagVal, comb1_me1Op3_at_c A bot γ hc 78 (by omega)]
  cases y with
  | inl b => simp [me1Op3, rStar_me1Op3_inr, rVal3]
  | inr e =>
      cases e with
      | cg x =>
          obtain ⟨x, hx⟩ := x
          cases x with
          | val d =>
              rw [ite_eq_left (⟨d, rfl⟩ : ∃ d' : D, (Sum.inr (ME1.cg ⟨.val d, hx⟩) : Fin 3 ⊕ ME1 D) = .inr (.cg ⟨.val d', trivial⟩))]
              simp [me1Op3, Cur.isVal, rStar_me1Op3_inr, rVal3]
          | pap s l =>
              have hnv : ¬ ∃ d' : D, (Sum.inr (ME1.cg ⟨.pap s l, hx⟩) : Fin 3 ⊕ ME1 D) = .inr (.cg ⟨.val d', trivial⟩) := by
                rintro ⟨d', hd'⟩; cases hd'
              rw [ite_eq_right hnv]
              simp [me1Op3, Cur.isVal, rStar_me1Op3_inr, rVal3]
      | sig m =>
          have hnv : ¬ ∃ d' : D, (Sum.inr (ME1.sig m) : Fin 3 ⊕ ME1 D) = .inr (.cg ⟨.val d', trivial⟩) := by
            rintro ⟨_, h⟩; cases h
          rw [ite_eq_right hnv]
          by_cases hm : m = ⟨78, by omega⟩
          · subst hm
            simp [me1Op3, rVal3, rStar_me1Op3_inl]; rfl
          · have hne : (ME1.sig ⟨78, by omega⟩ : ME1 D) ≠ .sig m := fun h => by cases h; exact hm rfl
            have hstep : me1Op3 A bot (.inr (.sig ⟨78, by omega⟩)) (.inr (.sig m)) = .inr .junk0 := by
              simp only [me1Op3, ite_eq_right hne]; simp
            rw [hstep, rStar_me1Op3_inr]; simp [rVal3]
      | c => simp [me1Op3, rStar_me1Op3_inr, rVal3]
      | valOut => simp [me1Op3, rStar_me1Op3_inr, rVal3]
      | nbOut => simp [me1Op3, rStar_me1Op3_inr, rVal3]
      | junk0 => simp [me1Op3, rStar_me1Op3_inr, rVal3]
      | junk1 => simp [me1Op3, rStar_me1Op3_inr, rVal3]

theorem fold_me1Op3_pap (s : MSym) (hs : isGuard s = false) :
    ∀ (rest : List D) (l : List D) (_h1 : l.length + rest.length = MSym.ar s) (h2 : l.length < MSym.ar s),
      (rest.map fun d => (Sum.inr (.cg ⟨.val d, trivial⟩) : Fin 3 ⊕ ME1 D)).foldl (me1Op3 A bot)
        (.inr (.cg ⟨.pap s l, h2⟩)) =
      .inr (.cg ⟨.val (A.fn s fun i => (l ++ rest).getD i bot), trivial⟩)
  | [], l, h1, h2 => by simp at h1; omega
  | d :: rest, l, h1, h2 => by
      simp only [List.map_cons, List.foldl_cons]
      have hne : (ME1.cg ⟨.pap s l, h2⟩ : ME1 D) ≠ .cg ⟨.val d, trivial⟩ := fun h => by cases h
      have hstep : me1Op3 A bot (.inr (.cg ⟨.pap s l, h2⟩)) (.inr (.cg ⟨.val d, trivial⟩)) =
          .inr (.cg ((curAlg A bot).op ⟨.pap s l, h2⟩ ⟨.val d, trivial⟩)) := by
        simp [me1Op3, hne, isGuardPap, hs]
      rw [hstep]
      by_cases hr : rest = []
      · subst hr
        simp only [List.length_nil, List.length_cons] at h1
        have hnot : ¬ (l.length + 1 < MSym.ar s) := by omega
        simp [curAlg, curOp, hnot]
      · simp only [List.length_cons] at h1
        have hlt : l.length + 1 < MSym.ar s := by have := List.length_pos_of_ne_nil hr; omega
        have hcur : (curAlg A bot).op ⟨.pap s l, h2⟩ ⟨.val d, trivial⟩ =
            ⟨.pap s (l ++ [d]), by simpa [Cur.ok] using hlt⟩ := by
          apply Subtype.ext; simp [curAlg, curOp, hlt]
        rw [hcur]
        simpa [List.append_assoc] using fold_me1Op3_pap s hs rest (l ++ [d]) (by simp; omega) (by simpa using hlt)

theorem app_me1Op3_values (s : MSym) (hs : isGuard s = false) (d : Fin (MSym.ar s) → D) :
    ((List.ofFn d).map fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : Fin 3 ⊕ ME1 D)).foldl
      (me1Op3 A bot) (.inr (.cg ((curAlg A bot).cst s))) =
      .inr (.cg ⟨.val (A.fn s d), trivial⟩) := by
  by_cases har : MSym.ar s = 0
  · have hnil : List.ofFn d = [] := by rw [List.ofFn_eq_nil_iff]; exact har
    rw [hnil, List.map_nil, List.foldl_nil]
    congr 1; congr 1; apply Subtype.ext
    simp only [curAlg, curCst, har, ↓reduceIte]
    congr 1; apply congrArg (A.fn s); funext i; exact absurd i.2 (by omega)
  · have hpos : 0 < MSym.ar s := by omega
    have hcst : (curAlg A bot).cst s = ⟨.pap s [], by simpa [Cur.ok] using hpos⟩ := by
      apply Subtype.ext; simp [curAlg, curCst, har]
    rw [hcst, fold_me1Op3_pap A bot s hs (List.ofFn d) [] (by simp) hpos]
    congr 1; congr 1; apply Subtype.ext
    simp only [List.nil_append]
    congr 1; apply congrArg (A.fn s); funext i; exact getD_ofFn bot d i

theorem eval_tr1_values3 (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) (β : ℕ → D)
    (hβ : ∀ n, n < 8 → γ (n + 1) = .inr (.cg ⟨.val (β n), trivial⟩)) :
    ∀ p : PT, p.hasGuardB = false → p.varsLtB 8 = true →
      (tr1 (encP p)).eval (me1Op3 A bot) γ = .inr (.cg ⟨.val (A.evalP β p), trivial⟩)
  | .var n, _, hv => by
      simp only [Pat.varsLtB, decide_eq_true_eq] at hv
      simpa [encP, tr1, MagmaTerm.eval, Alg.evalP] using hβ n hv
  | .app s ps, hg, hv => by
      simp only [Pat.hasGuardB, Bool.or_eq_false_iff, List.any_eq_false, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.not_eq_true] at hg
      simp only [Pat.varsLtB, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hv
      rw [encP, tr1_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [tr1]
      rw [tag1_me1Op3_at_c A bot γ hc s]
      have hmap : List.ofFn ((MagmaTerm.eval (me1Op3 A bot) γ ∘ tr1) ∘ fun i => encP (ps i)) =
          (List.ofFn fun i => A.evalP β (ps i)).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : Fin 3 ⊕ ME1 D)) := by
        rw [List.map_ofFn]; apply congrArg List.ofFn; funext i
        exact eval_tr1_values3 γ hc β hβ (ps i) (hg.2 i) (hv i)
      rw [hmap]
      exact app_me1Op3_values A bot s hg.1 _

theorem eval_trG1_values3 (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) :
    ∀ t : T, ¬ t.hasGuard →
      (trG1 (enc t)).eval (me1Op3 A bot) γ = .inr (.cg ⟨.val (A.evalG t), trivial⟩)
  | .app s args, hg => by
      simp only [GT.hasGuard, not_or, not_exists] at hg
      have hs : isGuard s = false := by simpa using hg.1
      rw [enc, trG1_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [trG1]
      rw [tag1_me1Op3_at_c A bot γ hc s]
      have hmap : List.ofFn ((MagmaTerm.eval (me1Op3 A bot) γ ∘ trG1) ∘ fun i => enc (args i)) =
          (List.ofFn fun i => A.evalG (args i)).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : Fin 3 ⊕ ME1 D)) := by
        rw [List.map_ofFn]; apply congrArg List.ofFn; funext i
        exact eval_trG1_values3 γ hc (args i) (hg.2 i)
      rw [hmap]
      exact app_me1Op3_values A bot s hs _

open Classical in
theorem obsT3_me1Op3_at_c (γ : ℕ → Fin 3 ⊕ ME1 D) (hc : γ 0 = .inr .c) (d : D) :
    rStarEval (me1Op3 A bot) (me1Op3 A bot (tagNb.eval (me1Op3 A bot) γ) (.inr (.cg ⟨.val d, trivial⟩))) =
      if d = bot then (.inl ⟨0, by omega⟩ : Fin 3 ⊕ ME1 D) else .inl ⟨1, by omega⟩ := by
  rw [tagNb, comb1_me1Op3_at_c A bot γ hc 77 (by omega)]
  by_cases hd : d = bot
  · subst hd; simp [me1Op3, rStar_me1Op3_inr, rVal3]
  · simp [me1Op3, hd, rStar_me1Op3_inr, rVal3]

private theorem check_varsLt8_3 : ∀ a : Fin 19,
    (bigP a).varsLtB 8 = true ∧ (smallP a).varsLtB 8 = true := by decide

theorem me1Op3_models_idempotentLaw
    (hMach : ∀ (a : Fin 19) (β : ℕ → D), A.evalP β (bigP a) = A.evalP β (smallP a)) :
    MModels (me1Op3 A bot) [idempotentLaw] := by
  apply models_tarskiOneLaw3_of (me1Op3 A bot) baseLaws3
  · intro x1 hx1 x2 hx2 x3 hx3 x4 hx4
    obtain ⟨b1, hb1, rfl⟩ := (retract3_me1Op3_iff A bot x1).mp hx1
    obtain ⟨b2, hb2, rfl⟩ := (retract3_me1Op3_iff A bot x2).mp hx2
    obtain ⟨b3, hb3, rfl⟩ := (retract3_me1Op3_iff A bot x3).mp hx3
    obtain ⟨b4, hb4, rfl⟩ := (retract3_me1Op3_iff A bot x4).mp hx4
    exact congrArg Sum.inl (b3_eps b1 b2 b3 b4 hb1 hb2 hb3 hb4)
  · intro x1 hx1 x2 hx2
    obtain ⟨b1, hb1, rfl⟩ := (retract3_me1Op3_iff A bot x1).mp hx1
    obtain ⟨b2, hb2, rfl⟩ := (retract3_me1Op3_iff A bot x2).mp hx2
    exact congrArg Sum.inl (b3_abs b1 b2 hb1 hb2)
  · intro x1 hx1 x2 hx2
    obtain ⟨b1, hb1, rfl⟩ := (retract3_me1Op3_iff A bot x1).mp hx1
    obtain ⟨b2, hb2, rfl⟩ := (retract3_me1Op3_iff A bot x2).mp hx2
    exact congrArg Sum.inl (b3_or_comm b1 b2 hb1 hb2)
  · intro x1 hx1 x2 hx2 x3 hx3
    obtain ⟨b1, hb1, rfl⟩ := (retract3_me1Op3_iff A bot x1).mp hx1
    obtain ⟨b2, hb2, rfl⟩ := (retract3_me1Op3_iff A bot x2).mp hx2
    obtain ⟨b3, hb3, rfl⟩ := (retract3_me1Op3_iff A bot x3).mp hx3
    exact congrArg Sum.inl (b3_and_zero_const b1 b2 b3 hb1 hb2 hb3)
  · exact baseLaws3_inRetract3
  · intro r hr γ
    simp only [baseLaws3, List.mem_append] at hr
    rcases hr with (h | h) | h
    · simp only [ringLaws3, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨b0, hb0, hr0⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) (γ 0))
      obtain ⟨b1, hb1, hr1⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) (γ 1))
      obtain ⟨b2, hb2, hr2⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) (γ 2))
      have hrg := b3_ring b0 b1 b2 hb0 hb1 hb2
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp only [rAssoc3, eval_andStarT, eval_rStarT, MagmaTerm.eval, hr0, hr1, hr2, andStar_me1Op3_inl]
        exact congrArg Sum.inl hrg.1
      · simp only [rComm3, eval_andStarT, eval_rStarT, MagmaTerm.eval, hr0, hr1, andStar_me1Op3_inl]
        exact congrArg Sum.inl hrg.2.1
      · simp only [rIdem3, eval_andStarT, eval_rStarT, MagmaTerm.eval, hr0, andStar_me1Op3_inl]
        exact congrArg Sum.inl hrg.2.2.1
      · simp only [rDistrib3, eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval, hr0, hr1, hr2,
          andStar_me1Op3_inl, xorStar_me1Op3_inl]
        exact congrArg Sum.inl hrg.2.2.2.1
      · simp only [rZero3, eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval, hr0, hr1,
          andStar_me1Op3_inl, xorStar_me1Op3_inl]
        exact congrArg Sum.inl hrg.2.2.2.2.1
    · -- Data laws: `andStarT (valGuard3 k) (valT3 (appDataT s)) = valGuard3 k`
      obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.mp h
      obtain ⟨-, -, hsg⟩ := dataSyms_plain hs_mem
      simp only [dataLaw3, eval_andStarT]
      have hfold_zero : ∀ (l : List MagmaTerm),
          l.foldl (fun a v => andStarEval (me1Op3 A bot) a ((valT3 v).eval (me1Op3 A bot) γ)) (.inl ⟨0, by omega⟩) =
            .inl ⟨0, by omega⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons v vs ih =>
            simp only [List.foldl_cons]
            obtain ⟨bv, hbv, hrv⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) _)
            rw [valT3, eval_rStarT, hrv, andStar_me1Op3_inl, (b3_ring bv bv bv hbv hbv hbv).2.2.2.2.2.1, ih]
      by_cases hc : γ 0 = .inr .c
      · by_cases hall : ∀ i : Fin (MSym.ar s), ∃ d : D, γ (i.val + 1) = .inr (.cg ⟨.val d, trivial⟩)
        · choose d hd using hall
          have hvg_one : (valGuard3 (MSym.ar s)).eval (me1Op3 A bot) γ = .inl ⟨1, by omega⟩ := by
            rw [valGuard3, eval_valGuard3_fold,
                guardT3_eval_congr (me1Op3 A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
                guardT3_me1Op3_eval, ite_eq_left hc]
            have hstep : ∀ (l : List MagmaTerm), (∀ v ∈ l, (valT3 v).eval (me1Op3 A bot) γ = .inl ⟨1, by omega⟩) →
                l.foldl (fun a v => andStarEval (me1Op3 A bot) a ((valT3 v).eval (me1Op3 A bot) γ)) (.inl ⟨1, by omega⟩) =
                  .inl ⟨1, by omega⟩ := by
              intro l hl; induction l with
              | nil => rfl
              | cons v vs ih =>
                  simp only [List.foldl_cons, hl v (List.mem_cons_self ..), andStar_me1Op3_inl]
                  exact ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
            apply hstep
            intro v hv
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            simp only [valT3, eval_rStarT, MagmaTerm.eval]
            rw [valT3_me1Op3_at_c A bot γ hc (γ (i.val + 1)), ite_eq_left ⟨d i, hd i⟩]
          have happ : (appDataT s).eval (me1Op3 A bot) γ = .inr (.cg ⟨.val (A.fn s d), trivial⟩) := by
            rw [appDataT, eval_foldl, tag1_me1Op3_at_c A bot γ hc s]
            have hmap : (argVars (MSym.ar s)).map (MagmaTerm.eval (me1Op3 A bot) γ) =
                (List.ofFn d).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : Fin 3 ⊕ ME1 D)) := by
              simp only [argVars, List.map_map, List.map_ofFn]
              rw [List.ofFn_eq_map]; apply List.map_congr_left; intro i _; exact hd i
            rw [hmap]
            exact app_me1Op3_values A bot s hsg d
          rw [hvg_one, valT3, eval_rStarT, MagmaTerm.eval, happ, valT3_me1Op3_at_c A bot γ hc,
              ite_eq_left ⟨A.fn s d, rfl⟩]; rfl
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hvg_zero : (valGuard3 (MSym.ar s)).eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩ := by
            rw [valGuard3, eval_valGuard3_fold]
            have hkill : ∀ (l : List MagmaTerm) (init : Fin 3 ⊕ ME1 D), init ∈ Retract3 (me1Op3 A bot) →
                (∃ v ∈ l, (valT3 v).eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩) →
                l.foldl (fun a v => andStarEval (me1Op3 A bot) a ((valT3 v).eval (me1Op3 A bot) γ)) init =
                  .inl ⟨0, by omega⟩ := by
              intro l init hinit ⟨v0, hv0, hv0z⟩
              induction l generalizing init with
              | nil => exact absurd hv0 List.not_mem_nil
              | cons v vs ih =>
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hv0 with rfl | hv'
                  · obtain ⟨bi, hbi, rfl⟩ := (retract3_me1Op3_iff A bot init).mp hinit
                    rw [hv0z, andStar_me1Op3_inl, (b3_ring bi ⟨0, by omega⟩ bi hbi (Or.inl rfl) hbi).2.1,
                        (b3_ring bi bi bi hbi hbi hbi).2.2.2.2.2.1]
                    exact hfold_zero vs
                  · exact ih _ (andStarEval_mem _ _ _) hv'
            apply hkill _ _ (andStarEval_mem _ _ _)
            refine ⟨.var (i₀.val + 1), List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩, ?_⟩
            simp only [valT3, eval_rStarT, MagmaTerm.eval]
            rw [valT3_me1Op3_at_c A bot γ hc (γ (i₀.val + 1)), ite_eq_right (by push Not; exact hi₀)]
          rw [hvg_zero]
          obtain ⟨bv, hbv, hrv⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) _)
          rw [valT3, eval_rStarT, hrv, andStar_me1Op3_inl, (b3_ring bv bv bv hbv hbv hbv).2.2.2.2.2.1]
      · have hvg_zero : (valGuard3 (MSym.ar s)).eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩ := by
          rw [valGuard3, eval_valGuard3_fold,
              guardT3_eval_congr (me1Op3 A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
              guardT3_me1Op3_eval, ite_eq_right hc]
          exact hfold_zero _
        rw [hvg_zero]
        obtain ⟨bv, hbv, hrv⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) _)
        rw [valT3, eval_rStarT, hrv, andStar_me1Op3_inl, (b3_ring bv bv bv hbv hbv hbv).2.2.2.2.2.1]
    · -- 19 guarded machine laws
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨-, -, -, -, -, -, -, -, hgb, hgs⟩ := check_shapes a
      obtain ⟨hvb, hvs⟩ := check_varsLt8_3 a
      simp only [machineLaw3, eval_andStarT, eval_xorStarT, eval_rStarT, MagmaTerm.eval]
      obtain ⟨b0, hb0, hr0⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) (γ 0))
      rw [hr0, xorStar_me1Op3_inl, (b3_ring b0 b0 b0 hb0 hb0 hb0).2.2.2.2.2.2.2]
      have hfold_zero : ∀ (l : List MagmaTerm),
          l.foldl (fun acc v => andStarEval (me1Op3 A bot) acc ((valT3 v).eval (me1Op3 A bot) γ)) (.inl ⟨0, by omega⟩) =
            .inl ⟨0, by omega⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons v vs ih =>
            simp only [List.foldl_cons]
            obtain ⟨bv, hbv, hrv⟩ := (retract3_me1Op3_iff A bot _).mp (rStarEval_mem (me1Op3 A bot) _)
            rw [valT3, eval_rStarT, hrv, andStar_me1Op3_inl, (b3_ring bv bv bv hbv hbv hbv).2.2.2.2.2.1, ih]
      by_cases hc : γ 0 = .inr .c
      · by_cases hall : ∀ i : Fin 8, ∃ d : D, γ (i.val + 1) = .inr (.cg ⟨.val d, trivial⟩)
        · choose d hd using hall
          let β : ℕ → D := fun n => if h : n < 8 then d ⟨n, h⟩ else bot
          have hβ : ∀ n, n < 8 → γ (n + 1) = .inr (.cg ⟨.val (β n), trivial⟩) := fun n hn => by
            simpa [β, hn] using hd ⟨n, hn⟩
          have hbig := eval_tr1_values3 A bot γ hc β hβ (bigP a) hgb hvb
          have hsmall := eval_tr1_values3 A bot γ hc β hβ (smallP a) hgs hvs
          simp only [obsT3, eval_rStarT, MagmaTerm.eval]
          rw [hbig, hsmall, obsT3_me1Op3_at_c A bot γ hc, obsT3_me1Op3_at_c A bot γ hc, hMach a β]
          split_ifs <;> (
            simp only [xorStar_me1Op3_inl]
            obtain ⟨bg, hbg, hrg⟩ := (retract3_me1Op3_iff A bot _).mp
              (show machineGuard3.eval (me1Op3 A bot) γ ∈ Retract3 (me1Op3 A bot) from valGuard3_inRetract3 8 _ γ)
            rw [hrg, andStar_me1Op3_inl]
            rcases hbg with rfl | rfl <;> rfl)
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hmg_zero : machineGuard3.eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩ := by
            rw [machineGuard3, eval_valGuard3_fold]
            have hkill : ∀ (l : List MagmaTerm) (init : Fin 3 ⊕ ME1 D), init ∈ Retract3 (me1Op3 A bot) →
                (∃ v ∈ l, (valT3 v).eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩) →
                l.foldl (fun acc v => andStarEval (me1Op3 A bot) acc ((valT3 v).eval (me1Op3 A bot) γ)) init =
                  .inl ⟨0, by omega⟩ := by
              intro l init hinit ⟨v0, hv0, hv0z⟩
              induction l generalizing init with
              | nil => exact absurd hv0 List.not_mem_nil
              | cons v vs ih =>
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hv0 with rfl | hv'
                  · obtain ⟨bi, hbi, rfl⟩ := (retract3_me1Op3_iff A bot init).mp hinit
                    rw [hv0z, andStar_me1Op3_inl, (b3_ring bi ⟨0, by omega⟩ bi hbi (Or.inl rfl) hbi).2.1,
                        (b3_ring bi bi bi hbi hbi hbi).2.2.2.2.2.1]
                    exact hfold_zero vs
                  · exact ih _ (andStarEval_mem _ _ _) hv'
            apply hkill _ _ (andStarEval_mem _ _ _)
            refine ⟨.var (i₀.val + 1), List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩, ?_⟩
            simp only [valT3, eval_rStarT, MagmaTerm.eval]
            rw [valT3_me1Op3_at_c A bot γ hc (γ (i₀.val + 1)), ite_eq_right (by push Not; exact hi₀)]
          rw [hmg_zero]
          obtain ⟨bx, hbx, hrx⟩ := (retract3_me1Op3_iff A bot _).mp (xorStarEval_mem (me1Op3 A bot) _ _)
          rw [hrx, andStar_me1Op3_inl, (b3_ring bx bx bx hbx hbx hbx).2.2.2.2.2.1]
      · have hmg_zero : machineGuard3.eval (me1Op3 A bot) γ = .inl ⟨0, by omega⟩ := by
          rw [machineGuard3, eval_valGuard3_fold,
              guardT3_eval_congr (me1Op3 A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
              guardT3_me1Op3_eval, ite_eq_right hc]
          exact hfold_zero _
        rw [hmg_zero]
        obtain ⟨bx, hbx, hrx⟩ := (retract3_me1Op3_iff A bot _).mp (xorStarEval_mem (me1Op3 A bot) _ _)
        rw [hrx, andStar_me1Op3_inl, (b3_ring bx bx bx hbx hbx hbx).2.2.2.2.2.1]

theorem me1Op3_separates (e : ℕ)
    (hin : A.evalG (inputT (enCode cU) e) ≠ bot) (hacc : A.evalG accT = bot) :
    (idempotentInputTerm e).eval (me1Op3 A bot) (fun _ => .inr .c) ≠
      idempotentAcceptTerm.eval (me1Op3 A bot) (fun _ => .inr .c) := by
  simp only [idempotentInputTerm, idempotentAcceptTerm, eval_andStarT, obsT3, eval_rStarT, MagmaTerm.eval]
  rw [guardT3_me1Op3_eval, ite_eq_left rfl,
      eval_trG1_values3 A bot _ rfl _ (inputT_noGuard _ (dataG_enCode cU) e),
      eval_trG1_values3 A bot _ rfl _ (by simp [accT, GT.hasGuard, isGuard]),
      obsT3_me1Op3_at_c A bot _ rfl, obsT3_me1Op3_at_c A bot _ rfl,
      ite_eq_right hin, ite_eq_left hacc]
  rw [andStar_me1Op3_inl, andStar_me1Op3_inl]
  intro h; exact absurd (Sum.inl.inj h) (by decide)

end ModelB3

/-- If `1 ∈ U e`, a finite model of the law with an element `e0` such that `opA e0 e0 = e0`
separates the two terms. -/
theorem idempotentLaw_reject {e : ℕ} (h : 1 ∈ U e) :
    ∃ (A : Type) (_ : Finite A) (_ : DecidableEq A) (opA : A → A → A) (e0 : A),
      opA e0 e0 = e0 ∧ MModels opA [idempotentLaw] ∧
      ∃ γ : ℕ → A, (idempotentInputTerm e).eval opA γ ≠ idempotentAcceptTerm.eval opA γ := by
  classical
  obtain ⟨D, hD, A, bot, hS, hfg, hne⟩ := strict_finite_of_reject h
  have _ : Finite D := hD
  let encSum : Fin 3 ⊕ ME1 D → Fin 3 × Option (ME1 D) := fun x => match x with
    | .inl b => (b, none)
    | .inr e => (⟨0, by omega⟩, some e)
  have hfinSum : Finite (Fin 3 ⊕ ME1 D) :=
    Finite.of_injective encSum (by
      intro x y hxy; cases x <;> cases y <;> simp [encSum] at hxy <;> simp [hxy])
  refine ⟨Fin 3 ⊕ ME1 D, hfinSum, inferInstance, me1Op3 A bot, .inl ⟨0, by omega⟩,
    me1Op3_zero_idem A bot, ?_, fun _ => .inr .c, ?_⟩
  · apply me1Op3_models_idempotentLaw
    intro a β
    have hm := hS.models (gRule a) (mem_gRule a) β
    rwa [show (gRule a).lhs = guardP a (bigP a) from rfl,
         show (gRule a).rhs = guardP a (smallP a) from rfl,
         evalP_guardP A (fun ρ args => (hfg ρ args).1) a β,
         evalP_guardP A (fun ρ args => (hfg ρ args).1) a β] at hm
  · have hacc_bot : A.evalG accT = bot := by
      rw [← hS.acc]; simp only [Alg.evalG, accT]
      congr 1; funext i; exact absurd i.2 (by simp [MSym.ar])
    have hin_ne : A.evalG (inputT (enCode cU) e) ≠ bot := by rwa [← hacc_bot]
    exact me1Op3_separates A bot e hin_ne hacc_bot

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.IdempotentOneBasing
