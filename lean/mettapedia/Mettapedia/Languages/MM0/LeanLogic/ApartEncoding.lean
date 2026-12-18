module

public import Mettapedia.Languages.MM0.LeanLogic.Encoding
public import Mettapedia.Languages.MM0.LeanLogic.Binding
public import Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness

/-!
# Globally binder-apart MM0 encoding of Lean expressions

Unlike `Encoding.term`, which reuses `fresh d` inside a binder's domain and therefore
can place a binder variable inside its own domain (for higher-order types such as
`(p → p) → p → p`), `apartTerm` threads a strictly increasing fresh-variable counter
across both domains and bodies.

Every `lam` and `pi` binder produced by `apartTerm` is strictly greater than every
variable in its own domain and in the ambient substitution, and strictly less than
every binder allocated inside its body. This guarantees:
1. `ApartExpr` (no `lam`/`pi` binder occurs in its own domain), which directly bridges
   to `core.mm0`'s `instLam`/`instPi` DV constraint and Package 2a's `WorldHypReady`;
2. exact `Binding.Reads` readback in every scope for closed terms (`exprApart_reads`),
   injectivity (`exprApart_injective`), and `AlphaReads` equivalence to `Encoding.expr 0`
   (`exprApart_alphaReads`);
3. exact commutation with level instantiation (`exprApart_instL`);
4. `World`-reflection for apart-encoded world facts (`reflect_constant_apart`,
   `reflect_equation_apart`).

This module imports no derivation search, proof compiler, or proof renderer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ApartEncoding

open Lean4Lean Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness

/-! ## Binder count and threaded fresh-apart encoding -/

/-- Maximum `lam`/`forallE` binder nesting depth of a `VExpr`. -/
def binderCount : VExpr → Nat
  | .bvar _ | .sort _ | .const _ _ => 0
  | .app f a => max (binderCount f) (binderCount a)
  | .lam A b | .forallE A b => 1 + max (binderCount A) (binderCount b)

theorem binderCount_instL (ls : List VLevel) (e : VExpr) :
    binderCount (e.instL ls) = binderCount e := by
  induction e with
  | bvar _ | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.instL, binderCount, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [VExpr.instL, binderCount, ihA, ihb]

/-- Encode `e` with scoped binder-apart variables starting at `next`:
- sibling subexpressions of `.app` reuse `next`;
- `.lam A b` and `.forallE A b` bind `next` and encode both `A` and `b` starting at `next + 1`,
  keeping `next` strictly absent from `A` (`¬ Occurs next tA`) and strictly above all ambient
  variables in `σ` (zero shadowing along every path).
Variable `0` is reserved for `world`; expression variables start at `1`. -/
def apartTerm (σ : Nat → Term) (next : Nat) : VExpr → Term × Nat
  | .bvar i => (σ i, next)
  | .sort l => (op .univ [level l], next)
  | .const c ls => (op .constant [encodeName c, levels ls], next)
  | .app f a =>
    let (tf, n1) := apartTerm σ next f
    let (ta, n2) := apartTerm σ next a
    (op .app [tf, ta], max n1 n2)
  | .lam A b =>
    let (tA, n1) := apartTerm σ (next + 1) A
    let (tb, n2) := apartTerm (bind (.var next) σ) (next + 1) b
    (op .lam [.var next, tA, tb], max n1 n2)
  | .forallE A b =>
    let (tA, n1) := apartTerm σ (next + 1) A
    let (tb, n2) := apartTerm (bind (.var next) σ) (next + 1) b
    (op .pi [.var next, tA, tb], max n1 n2)

/-- Closed binder-apart MM0 encoding of a Lean expression (binders in `1 .. binderCount e`). -/
def exprApart (e : VExpr) : Term :=
  (apartTerm (fun _ => .var 1) 1 e).1

/-- Binder-apart `has` world fact for a constant declaration. -/
def declarationApart (c : Lean.Name) (ci : VConstant) : Term :=
  op .has [world, encodeName c, num ci.uvars, exprApart ci.type]

/-- Binder-apart `equation` world fact for a definitional equality declaration. -/
def equationApart (df : VDefEq) : Term :=
  op .equation [world, num df.uvars, exprApart df.lhs, exprApart df.rhs, exprApart df.type]

/-- Binder-apart empty-context `eq` conclusion. -/
def judgmentApart (U : Nat) (l r A : VExpr) : Term :=
  op .eq [world, num U, op .empty, exprApart l, exprApart r, exprApart A]

theorem apartTerm_snd (σ : Nat → Term) (next : Nat) (e : VExpr) :
    (apartTerm σ next e).2 = next + binderCount e := by
  induction e generalizing σ next with
  | bvar _ | sort _ | const _ _ => simp [apartTerm, binderCount]
  | app f a ihf iha =>
    simp only [apartTerm, binderCount]
    rw [iha, ihf]
    omega
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [apartTerm, binderCount]
    rw [ihb, ihA]
    omega

/-! ## Variable range bounds and syntactic freshness -/

/-- Every variable index occurring in `t` lies in `[lo, hi)`. -/
def AllVarsIn (lo hi : Nat) : Term → Prop
  | .var i => lo ≤ i ∧ i < hi
  | .term _ => True
  | .app f a => AllVarsIn lo hi f ∧ AllVarsIn lo hi a

theorem allVarsIn_mono {lo₁ lo₂ hi₁ hi₂ : Nat} {t : Term}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) (ht : AllVarsIn lo₁ hi₁ t) :
    AllVarsIn lo₂ hi₂ t := by
  induction t with
  | var i => exact ⟨Nat.le_trans hlo ht.1, Nat.lt_of_lt_of_le ht.2 hhi⟩
  | term _ => trivial
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩

theorem not_occurs_of_allVarsIn_ge {lo hi v : Nat} {t : Term}
    (ht : AllVarsIn lo hi t) (hv : hi ≤ v) : ¬ Occurs v t := by
  induction t with
  | var i =>
    intro h
    simp only [Occurs] at h
    exact absurd h (by have := ht.2; omega)
  | term _ => intro h; exact h
  | app f a ihf iha =>
    intro h
    rcases h with hf | ha
    · exact ihf ht.1 hf
    · exact iha ht.2 ha

theorem not_occurs_of_allVarsIn_lt {lo hi v : Nat} {t : Term}
    (ht : AllVarsIn lo hi t) (hv : v < lo) : ¬ Occurs v t := by
  induction t with
  | var i =>
    intro h
    simp only [Occurs] at h
    exact absurd h (by have := ht.1; omega)
  | term _ => intro h; exact h
  | app f a ihf iha =>
    intro h
    rcases h with hf | ha
    · exact ihf ht.1 hf
    · exact iha ht.2 ha

theorem allVarsIn_op {lo hi : Nat} {s : Symbol} {xs : List Term}
    (h : ∀ t ∈ xs, AllVarsIn lo hi t) : AllVarsIn lo hi (op s xs) := by
  unfold op
  suffices ∀ acc, AllVarsIn lo hi acc → (∀ t ∈ xs, AllVarsIn lo hi t) →
      AllVarsIn lo hi (xs.foldl Preterm.app acc) by
    exact this (.term s.ctorIdx) trivial h
  clear h
  intro acc hacc hxs
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (Preterm.app acc x) ⟨hacc, hxs x (List.mem_cons_self ..)⟩
      (fun t ht => hxs t (List.mem_cons_of_mem _ ht))

theorem allVarsIn_num (lo hi n : Nat) : AllVarsIn lo hi (num n) := by
  induction n with
  | zero => exact allVarsIn_op (by simp)
  | succ n ih => exact allVarsIn_op (by intro t ht; simp at ht; subst ht; exact ih)

theorem allVarsIn_word (lo hi n : Nat) : AllVarsIn lo hi (word n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [word]; exact allVarsIn_op (by simp)
    | succ k =>
      rw [word]
      exact allVarsIn_op (by
        intro t ht; simp at ht; subst ht
        exact ih ((k + 1) / 2) (by omega))

theorem allVarsIn_encodeName (lo hi : Nat) (n : Lean.Name) :
    AllVarsIn lo hi (encodeName n) := by
  induction n with
  | anonymous => exact allVarsIn_op (by simp)
  | str p s ih =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact ih
      · exact allVarsIn_word lo hi _)
  | num p k ih =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact ih
      · exact allVarsIn_word lo hi _)

theorem allVarsIn_level (lo hi : Nat) (l : VLevel) : AllVarsIn lo hi (level l) := by
  induction l with
  | zero => exact allVarsIn_op (by simp)
  | param i => exact allVarsIn_op (by intro t ht; simp at ht; subst ht; exact allVarsIn_num lo hi i)
  | succ l ih => exact allVarsIn_op (by intro t ht; simp at ht; subst ht; exact ih)
  | max a b iha ihb | imax a b iha ihb =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact iha
      · exact ihb)

theorem allVarsIn_levels (lo hi : Nat) (ls : List VLevel) : AllVarsIn lo hi (levels ls) := by
  induction ls with
  | nil => exact allVarsIn_op (by simp)
  | cons l ls ih =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_level lo hi l
      · exact ih)

theorem apartTerm_allVarsIn {σ : Nat → Term} {m next : Nat} {e : VExpr}
    (hnext : 1 ≤ next)
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, AllVarsIn 1 next (σ i)) :
    AllVarsIn 1 (next + binderCount e) (apartTerm σ next e).1 := by
  induction e generalizing σ m next with
  | bvar i =>
    simpa [apartTerm, binderCount] using hσ i hcl
  | sort l =>
    exact allVarsIn_op (by intro t ht; simp at ht; subst ht; exact allVarsIn_level _ _ l)
  | const c ls =>
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_encodeName _ _ c
      · exact allVarsIn_levels _ _ ls)
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, binderCount]
    have h1 := ihf hnext hcl.1 hσ
    have h2 := iha hnext hcl.2 hσ
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_mono le_rfl (by omega) h1
      · exact allVarsIn_mono le_rfl (by omega) h2)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, binderCount]
    have hσA : ∀ i < m, AllVarsIn 1 (next + 1) (σ i) := fun i hi =>
      allVarsIn_mono le_rfl (by omega) (hσ i hi)
    have hA := ihA (by omega) hcl.1 hσA
    have hσ' : ∀ i < m + 1, AllVarsIn 1 (next + 1) (bind (.var next) σ i) := by
      rintro (_ | i) hi
      · exact ⟨by omega, by omega⟩
      · exact allVarsIn_mono le_rfl (by omega) (hσ i (by omega))
    have hb := ihb (by omega) hcl.2 hσ'
    exact allVarsIn_op (by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
      · exact ⟨by omega, by omega⟩
      · exact allVarsIn_mono le_rfl (by omega) hA
      · exact allVarsIn_mono le_rfl (by omega) hb)

/-- Any variable `w < next` that does not occur in `σ 0 .. σ (m - 1)` never occurs in
`(apartTerm σ next e).1`. In particular, a `lam`/`pi` binder `next` never occurs in its own
domain encoded at `next + 1`. -/
theorem apartTerm_not_occurs {σ : Nat → Term} {m next w : Nat} {e : VExpr}
    (hw : w < next) (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ¬ Occurs w (σ i)) :
    ¬ Occurs w (apartTerm σ next e).1 := by
  induction e generalizing σ m next with
  | bvar i =>
    simpa [apartTerm] using hσ i hcl
  | sort l =>
    exact not_occurs_of_allVarsIn_ge (allVarsIn_op (lo := 0) (hi := 0) (by
      intro t ht; simp at ht; subst ht; exact allVarsIn_level 0 0 l)) (Nat.zero_le w)
  | const c ls =>
    exact not_occurs_of_allVarsIn_ge (allVarsIn_op (lo := 0) (hi := 0) (by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact allVarsIn_encodeName 0 0 c
      · exact allVarsIn_levels 0 0 ls)) (Nat.zero_le w)
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, Occurs]
    rintro ((h | hf) | ha)
    · exact h
    · exact ihf hw hcl.1 hσ hf
    · exact iha hw hcl.2 hσ ha
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, Occurs]
    have hσ' : ∀ i < m + 1, ¬ Occurs w (bind (.var next) σ i) := by
      rintro (_ | i) hi
      · simp [bind, Occurs]; omega
      · exact hσ i (by omega)
    rintro (((h | hx) | hA) | hb)
    · exact h
    · omega
    · exact ihA (by omega) hcl.1 hσ hA
    · exact ihb (by omega) hcl.2 hσ' hb

theorem exprApart_allVarsIn {e : VExpr} (hcl : e.ClosedN 0) :
    AllVarsIn 1 (1 + binderCount e) (exprApart e) :=
  apartTerm_allVarsIn le_rfl hcl (fun _ h => absurd h (Nat.not_lt_zero _))

/-! ## Structural binder-apart predicate (`ApartExpr`) -/

/-- An encoded MM0 expression is `ApartExpr` when every `lam`/`pi` binder is positive
and does not occur (free or bound) in its own domain. This matches `core.mm0`'s
`instLam`/`instPi` DV constraint and Package 2a's `InstReady`. -/
inductive ApartExpr : Term → Prop where
  | var {x : Nat} : 0 < x → ApartExpr (.var x)
  | sort (l : VLevel) : ApartExpr (op .univ [level l])
  | const (c : Lean.Name) (ls : List VLevel) : ApartExpr (op .constant [encodeName c, levels ls])
  | app {f a : Term} : ApartExpr f → ApartExpr a → ApartExpr (op .app [f, a])
  | lam {x : Nat} {A b : Term} : 0 < x → ¬ Occurs x A → ApartExpr A → ApartExpr b →
      ApartExpr (op .lam [.var x, A, b])
  | pi {x : Nat} {A b : Term} : 0 < x → ¬ Occurs x A → ApartExpr A → ApartExpr b →
      ApartExpr (op .pi [.var x, A, b])

theorem apartTerm_apartExpr {σ : Nat → Term} {m next : Nat} {e : VExpr}
    (hnext : 1 ≤ next)
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next) :
    ApartExpr (apartTerm σ next e).1 := by
  have hσIn : ∀ i < m, AllVarsIn 1 next (σ i) := by
    intro i hi
    obtain ⟨v, hv, h1, h2⟩ := hσ i hi
    rw [hv]; exact ⟨h1, h2⟩
  induction e generalizing σ m next with
  | bvar i =>
    obtain ⟨v, hv, h1, _⟩ := hσ i hcl
    simp only [apartTerm, hv]
    exact .var (by omega)
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm]
    exact .app (ihf hnext hcl.1 hσ hσIn) (iha hnext hcl.2 hσ hσIn)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm]
    have hno : ¬ Occurs next (apartTerm σ (next + 1) A).1 :=
      apartTerm_not_occurs (Nat.lt_succ_self next) hcl.1 fun i hi =>
        not_occurs_of_allVarsIn_ge (hσIn i hi) le_rfl
    have hσA : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next + 1 := by
      intro i hi; obtain ⟨v, hv, h1, h2⟩ := hσ i hi; exact ⟨v, hv, h1, by omega⟩
    have hσInA : ∀ i < m, AllVarsIn 1 (next + 1) (σ i) := fun i hi =>
      allVarsIn_mono le_rfl (by omega) (hσIn i hi)
    have hσ' : ∀ i < m + 1, ∃ v, bind (.var next) σ i = .var v ∧
        1 ≤ v ∧ v < next + 1 := by
      rintro (_ | i) hi
      · exact ⟨next, rfl, by omega, by omega⟩
      · obtain ⟨v, hv, h1, h2⟩ := hσ i (by omega)
        exact ⟨v, hv, h1, by omega⟩
    have hσIn' : ∀ i < m + 1, AllVarsIn 1 (next + 1) (bind (.var next) σ i) := by
      intro i hi
      obtain ⟨v, hv, h1, h2⟩ := hσ' i hi
      rw [hv]; exact ⟨h1, h2⟩
    have hA := ihA (by omega) hcl.1 hσA hσInA
    have hb := ihb (by omega) hcl.2 hσ' hσIn'
    first | exact .lam (by omega) hno hA hb | exact .pi (by omega) hno hA hb

theorem exprApart_apartExpr {e : VExpr} (hcl : e.ClosedN 0) :
    ApartExpr (exprApart e) :=
  apartTerm_apartExpr le_rfl hcl (fun _ h => absurd h (Nat.not_lt_zero _))

/-! ## Exact `Binding.Reads` readback, injectivity, and `AlphaReads` equivalence -/

theorem apartTerm_reads {ρ : Binding.Scope} {σ : Nat → Term} {m next : Nat} {e : VExpr}
    (hnext : 1 ≤ next)
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next ∧ ρ v = some i) :
    Binding.Reads ρ (apartTerm σ next e).1 e := by
  induction e generalizing ρ σ m next with
  | bvar i =>
    obtain ⟨v, hv, _, _, hρ⟩ := hσ i hcl
    simp only [apartTerm, hv]
    exact .var hρ
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm]
    exact .app (ihf hnext hcl.1 hσ) (iha hnext hcl.2 hσ)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    simp only [apartTerm]
    have hxPos : 0 < next := by omega
    have hσA : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v < next + 1 ∧ ρ v = some i := by
      intro i hi; obtain ⟨v, hv, h1, h2, h3⟩ := hσ i hi; exact ⟨v, hv, h1, by omega, h3⟩
    have hσ' : ∀ i < m + 1, ∃ v, bind (.var next) σ i = .var v ∧
        1 ≤ v ∧ v < next + 1 ∧ Binding.push next ρ v = some i := by
      rintro (_ | i) hi
      · exact ⟨next, rfl, by omega, by omega, by simp [Binding.push]⟩
      · obtain ⟨v, hv, h1, h2, h3⟩ := hσ i (by omega)
        have hvx : v ≠ next := by omega
        exact ⟨v, hv, h1, by omega, by simp [Binding.push, hvx, h3]⟩
    first | exact .lam hxPos (ihA (by omega) hcl.1 hσA) (ihb (by omega) hcl.2 hσ')
          | exact .pi hxPos (ihA (by omega) hcl.1 hσA) (ihb (by omega) hcl.2 hσ')

/-- Closed `exprApart e` reads back to `e` in EVERY scope `ρ`. -/
theorem exprApart_reads (ρ : Binding.Scope) {e : VExpr} (hcl : e.ClosedN 0) :
    Binding.Reads ρ (exprApart e) e :=
  apartTerm_reads le_rfl hcl (fun _ h => absurd h (Nat.not_lt_zero _))

/-- Injectivity of `exprApart` on closed Lean expressions. -/
theorem exprApart_injective {e₁ e₂ : VExpr}
    (h₁ : e₁.ClosedN 0) (h₂ : e₂.ClosedN 0)
    (heq : exprApart e₁ = exprApart e₂) : e₁ = e₂ :=
  (exprApart_reads (Binding.ambient 0) h₁).unique (exprApart_reads (Binding.ambient 0) h₂) heq

/-- Closed `Encoding.expr 0 e` reads back to `e` in EVERY scope `ρ`. -/
private theorem term_reads_closed {ρ : Binding.Scope} {σ : Nat → Term} {m d : Nat} {e : VExpr}
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, ∃ v, σ i = .var v ∧ 1 ≤ v ∧ v ≤ d ∧ ρ v = some i) :
    Binding.Reads ρ (term σ d e) e := by
  induction e generalizing ρ σ m d with
  | bvar i =>
    obtain ⟨v, hv, _, _, hρ⟩ := hσ i hcl
    simp only [term, hv]
    exact .var hρ
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    exact .app (ihf hcl.1 hσ) (iha hcl.2 hσ)
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    have hσ' : ∀ i < m + 1, ∃ v, bind (fresh d) σ i = .var v ∧
        1 ≤ v ∧ v ≤ d + 1 ∧ Binding.push (d + 1) ρ v = some i := by
      rintro (_ | i) hi
      · exact ⟨d + 1, rfl, by omega, by omega, by simp [Binding.push]⟩
      · obtain ⟨v, hv, h1, h2, h3⟩ := hσ i (by omega)
        have hne : v ≠ d + 1 := by omega
        exact ⟨v, hv, h1, by omega, by simp [Binding.push, hne, h3]⟩
    first | exact .lam (Nat.succ_pos d) (ihA hcl.1 hσ) (ihb hcl.2 hσ')
          | exact .pi (Nat.succ_pos d) (ihA hcl.1 hσ) (ihb hcl.2 hσ')

theorem expr0_reads_any (ρ : Binding.Scope) {e : VExpr} (hcl : e.ClosedN 0) :
    Binding.Reads ρ (expr 0 e) e :=
  term_reads_closed hcl (fun _ h => absurd h (Nat.not_lt_zero _))

/-- **Alpha-equivalence to `Encoding.expr 0` (`AlphaReads`)**: for every closed `e`,
`exprApart e` and `Encoding.expr 0 e` have identical `Binding.Reads` semantics in every scope. -/
theorem exprApart_alphaReads {e : VExpr} (hcl : e.ClosedN 0) :
    AlphaReads (exprApart e) (expr 0 e) := by
  intro ρ u
  constructor
  · intro h
    have heq := h.unique (exprApart_reads ρ hcl) rfl
    subst heq
    exact expr0_reads_any ρ hcl
  · intro h
    have heq := h.unique (expr0_reads_any ρ hcl) rfl
    subst heq
    exact exprApart_reads ρ hcl

/-! ## Exact commutation with level specialization -/

theorem apartTerm_instL (ls : List VLevel) {σ : Nat → Term} {m next : Nat} {e : VExpr}
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, Binding.specialize (ls.map level) (σ i) = σ i) :
    Binding.specialize (ls.map level) (apartTerm σ next e).1 =
      (apartTerm σ next (e.instL ls)).1 := by
  induction e generalizing σ m next with
  | bvar i => exact hσ i hcl
  | sort l =>
    simp [apartTerm, VExpr.instL, op, Binding.specialize, Symbol.ctorIdx, Binding.specialize_level]
  | const c xs =>
    simp [apartTerm, VExpr.instL, op, Binding.specialize, Symbol.ctorIdx,
      Binding.specialize_name, Binding.specialize_levels]
  | app f a ihf iha =>
    simp only [VExpr.ClosedN] at hcl
    simp [apartTerm, VExpr.instL, op, Binding.specialize, Symbol.ctorIdx,
      ihf hcl.1 hσ, iha hcl.2 hσ]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.ClosedN] at hcl
    have hσ' : ∀ i < m + 1, Binding.specialize (ls.map level)
        (bind (.var next) σ i) =
        bind (.var next) σ i := by
      rintro (_ | i) hi
      · rfl
      · exact hσ i (by omega)
    simp [apartTerm, VExpr.instL, op, Binding.specialize, Symbol.ctorIdx,
      ihA hcl.1 hσ, ihb hcl.2 hσ']

theorem exprApart_instL (ls : List VLevel) {e : VExpr} (hcl : e.ClosedN 0) :
    Binding.specialize (ls.map level) (exprApart e) = exprApart (e.instL ls) :=
  apartTerm_instL ls hcl (fun _ h => absurd h (Nat.not_lt_zero _))

/-! ## Exact commutation with de Bruijn lifting (`VExpr.liftN`) -/

theorem binderCount_liftN (e : VExpr) (n k : Nat) :
    binderCount (e.liftN n k) = binderCount e := by
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, binderCount, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [VExpr.liftN, binderCount, ihA, ihb]

theorem apartTerm_liftN (σ τ : Nat → Term) (n k next : Nat)
    (envEq : ∀ i, τ (if i < k then i else i + n) = σ i) (e : VExpr) :
    apartTerm τ next (e.liftN n k) = apartTerm σ next e := by
  induction e generalizing σ τ k next with
  | bvar i =>
    simp only [VExpr.liftN, liftVar, apartTerm]
    simpa [Nat.add_comm] using congrArg (fun t => (t, next)) (envEq i)
  | sort _ | const _ _ => rfl
  | app f a ihf iha =>
    simp only [VExpr.liftN, apartTerm]
    rw [ihf σ τ k next envEq, iha σ τ k next envEq]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [VExpr.liftN, apartTerm]
    rw [ihA σ τ k (next + 1) envEq]
    have lifted : ∀ i, bind (.var next) τ (if i < k + 1 then i else i + n) =
        bind (.var next) σ i := by
      rintro (_ | i)
      · rfl
      · by_cases h : i < k <;> simpa [Nat.succ_add, bind, h] using envEq i
    rw [ihb _ _ (k + 1) (next + 1) lifted]

/-! ## Injectivity and `World`-reflection for binder-apart world facts -/

private theorem op_args_inj {s : Symbol} :
    ∀ {xs ys : List Term}, xs.length = ys.length → op s xs = op s ys → xs = ys := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys hlen _
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton xs x ih =>
    intro ys hlen heq
    cases ys using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys y =>
      simp only [op, List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
      obtain ⟨hf, ha⟩ := Preterm.app.inj heq
      simp only [List.length_append, List.length_singleton] at hlen
      rw [ih (by omega) hf, ha]

theorem declarationApart_injective {c₁ c₂ : Lean.Name} {ci₁ ci₂ : VConstant}
    (h₁ : ci₁.type.ClosedN 0) (h₂ : ci₂.type.ClosedN 0)
    (heq : declarationApart c₁ ci₁ = declarationApart c₂ ci₂) :
    c₁ = c₂ ∧ ci₁ = ci₂ := by
  have hargs := op_args_inj (s := .has) (by rfl) heq
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hc, hu, hT, _⟩ := hargs
  have hname : c₁ = c₂ := Binding.name_injective hc
  have huv : ci₁.uvars = ci₂.uvars := Universe.num_injective hu
  have hty : ci₁.type = ci₂.type := exprApart_injective h₁ h₂ hT
  cases ci₁; cases ci₂
  simp only at huv hty
  exact ⟨hname, by subst huv hty; rfl⟩

/-- World licensing for binder-apart `has` and `equation` hypotheses. -/
def LicensedApart (env : VEnv) (hs : List Term) : Prop :=
  ∀ h ∈ hs, (∃ c ci, env.constants c = some ci ∧ h = declarationApart c ci) ∨
    (∃ df, env.defeqs df ∧ h = equationApart df)

/-- Reflection of binder-apart `has` facts back to `env.constants` under any
`World.checkTable`-safe rule table (including `core.mm0 + alpha.mm0`). -/
theorem reflect_constant_apart
    {sig : TermSignature} {rules : List TheoremDecl} {ctx : Context}
    {hs : List Term} {env : VEnv}
    (safe : World.checkTable rules = true)
    (closed : Mettapedia.Logic.TierZero.Adequacy.LeanCore.EnvClosed env)
    (licensed : LicensedApart env hs)
    {c : Lean.Name} {ci : VConstant} (scopedType : ci.type.ClosedN 0)
    (proof : Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (declarationApart c ci)) :
    env.constants c = some ci := by
  have mem := (World.constant_iff safe _ _ _ _).mp proof
  rcases licensed _ mem with ⟨d, k, hk, e⟩ | ⟨df, _, e⟩
  · have ⟨hname, hci⟩ := declarationApart_injective scopedType (closed.constants d k hk) e
    rw [hname, hci, hk]
  · simp [equationApart, op] at e

/-- Reflection of binder-apart `equation` facts back to `env.defeqs`. -/
theorem reflect_equation_apart
    {sig : TermSignature} {rules : List TheoremDecl} {ctx : Context}
    {hs : List Term} {env : VEnv}
    (safe : World.checkTable rules = true)
    (closed : Mettapedia.Logic.TierZero.Adequacy.LeanCore.EnvClosed env)
    (licensed : LicensedApart env hs)
    {df : VDefEq} (scopedTerms : df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0)
    (proof : Derives sig (fun _ => none) (fun i => rules[i]?) ctx hs (equationApart df)) :
    env.defeqs df := by
  have mem := (World.equation_iff safe _ _ _ _ _).mp proof
  rcases licensed _ mem with ⟨_, _, _, e⟩ | ⟨d, hd, e⟩
  · simp [declarationApart, op] at e
  · have hargs := op_args_inj (s := .equation) (by rfl) e
    simp only [List.cons.injEq] at hargs
    obtain ⟨_, hu, hl, hr, ht, _⟩ := hargs
    obtain ⟨hdl, hdr, hdt⟩ := closed.defeqs d hd
    have huv := Universe.num_injective hu
    have hle := exprApart_injective scopedTerms.1 hdl hl
    have hre := exprApart_injective scopedTerms.2.1 hdr hr
    have hte := exprApart_injective scopedTerms.2.2 hdt ht
    have same : df = d := by
      cases df; cases d
      simp only at huv hle hre hte
      subst huv hle hre hte
      rfl
    exact same ▸ hd

#print axioms apartTerm_allVarsIn
#print axioms exprApart_apartExpr
#print axioms exprApart_reads
#print axioms exprApart_injective
#print axioms exprApart_alphaReads
#print axioms exprApart_instL
#print axioms binderCount_liftN
#print axioms apartTerm_liftN
#print axioms reflect_constant_apart
#print axioms reflect_equation_apart

end Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
