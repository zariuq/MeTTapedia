module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta

/-!
# Zipper lexicographic delta comparison under structural normalization

This module extends `MultisetLexDelta` from a single flat multiset to arbitrary canonical trees
with rigid constructors, alpha-invariant de Bruijn binders, flattening/unital carriers (bags,
sets, and vectors), and unary cancellations, ordered by exact structural lexicographic order.

## Main results

* **Canonical terms and structural order** (`NormTerm`, `termCmp`, `LinearOrder (NormTerm H)`,
  `SpelledTerm`, `eraseNames`, `AlphaEquiv`, `deBruijnShift`): exact lexicographic order
  `atom < bvar < lam < app` with `List.Lex` on arguments; alpha-invariance of name erasure;
  strict monotonicity of de Bruijn shifting.
* **Collection delta comparators** (`bagDeltaCmp`, `setDeltaCmp`, `vecDeltaCmp`): local delta
  comparators for canonical bags (bridging directly to `MultisetLexDelta.delta_lexLt_iff`),
  canonical sets (accounting for set idempotence and absorption), and flattening vector slices
  (skipping untouched prefixes and suffixes whenever possible).
* **Normalization laws, Huet zippers, and spine-ascent lifting** (`NormLaws`, `normApp`, `Frame`,
  `Zipper`, `normPlug`, `liftMove`, `normPlug_eq_plug_lifted`): lifting a local move up the zipper
  spine across flattening, unit absorption, singleton/empty collapse, set duplicate collision, and
  unary cancellation produces an effective move whose raw plugging equals full normalized plugging.
* **Zipper delta comparison and streaming minimum successor** (`zipperDeltaCmp`,
  `zipperDeltaCmp_eq_termCmp`, `foldMinMove`, `foldMinMove_eq_minSuccessor`): comparing two moves
  at arbitrary places reduces to their lowest common ancestor and local deltas, and folding
  `zipperDeltaCmp` over candidate moves selects an exact least normalized successor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperLexDelta

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta

/-! ## Section 1: Terms, exact structural order, binders, and collection delta laws -/

section Terms

/-- Canonical de Bruijn terms over constructor/atom heads `H`. -/
inductive NormTerm (H : Type*) where
  | atom (a : H) : NormTerm H
  | bvar (idx : ℕ) : NormTerm H
  | lam (body : NormTerm H) : NormTerm H
  | app (head : H) (args : List (NormTerm H)) : NormTerm H
  deriving Repr

mutual
  def normTermDecEq {H : Type*} [DecidableEq H] : (t₁ t₂ : NormTerm H) → Decidable (t₁ = t₂)
    | .atom a₁, .atom a₂ =>
        match decEq a₁ a₂ with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => h (NormTerm.atom.inj heq))
    | .bvar i₁, .bvar i₂ =>
        match decEq i₁ i₂ with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => h (NormTerm.bvar.inj heq))
    | .lam b₁, .lam b₂ =>
        match normTermDecEq b₁ b₂ with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun heq => h (NormTerm.lam.inj heq))
    | .app h₁ xs₁, .app h₂ xs₂ =>
        match decEq h₁ h₂, normTermListDecEq xs₁ xs₂ with
        | isTrue hh, isTrue hxs => isTrue (hh ▸ hxs ▸ rfl)
        | isFalse hh, _ => isFalse (fun heq => hh (NormTerm.app.inj heq).1)
        | _, isFalse hxs => isFalse (fun heq => hxs (NormTerm.app.inj heq).2)
    | .atom _, .bvar _ => isFalse (fun h => nomatch h)
    | .atom _, .lam _ => isFalse (fun h => nomatch h)
    | .atom _, .app _ _ => isFalse (fun h => nomatch h)
    | .bvar _, .atom _ => isFalse (fun h => nomatch h)
    | .bvar _, .lam _ => isFalse (fun h => nomatch h)
    | .bvar _, .app _ _ => isFalse (fun h => nomatch h)
    | .lam _, .atom _ => isFalse (fun h => nomatch h)
    | .lam _, .bvar _ => isFalse (fun h => nomatch h)
    | .lam _, .app _ _ => isFalse (fun h => nomatch h)
    | .app _ _, .atom _ => isFalse (fun h => nomatch h)
    | .app _ _, .bvar _ => isFalse (fun h => nomatch h)
    | .app _ _, .lam _ => isFalse (fun h => nomatch h)

  def normTermListDecEq {H : Type*} [DecidableEq H] :
      (xs₁ xs₂ : List (NormTerm H)) → Decidable (xs₁ = xs₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => nomatch h)
    | _ :: _, [] => isFalse (fun h => nomatch h)
    | x :: xs, y :: ys =>
        match normTermDecEq x y, normTermListDecEq xs ys with
        | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
        | isFalse hx, _ => isFalse (fun heq => hx (List.cons.inj heq).1)
        | _, isFalse hxs => isFalse (fun heq => hxs (List.cons.inj heq).2)
end

instance instDecidableEqNormTerm {H : Type*} [DecidableEq H] : DecidableEq (NormTerm H) :=
  normTermDecEq

/-- Computable three-way comparison derived directly from a `LinearOrder`. -/
def cmpOfLT {α : Type*} [LinearOrder α] (a b : α) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

theorem cmpOfLT_eq_lt {α : Type*} [LinearOrder α] {a b : α} :
    cmpOfLT a b = .lt ↔ a < b := by
  unfold cmpOfLT
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩

theorem cmpOfLT_eq_eq {α : Type*} [LinearOrder α] {a b : α} :
    cmpOfLT a b = .eq ↔ a = b := by
  unfold cmpOfLT
  split_ifs with h1 h2
  · exact ⟨(fun h => nomatch h), fun h => absurd h (ne_of_lt h1)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h2⟩

theorem cmpOfLT_eq_gt {α : Type*} [LinearOrder α] {a b : α} :
    cmpOfLT a b = .gt ↔ b < a := by
  unfold cmpOfLT
  split_ifs with h1 h2
  · exact ⟨(fun h => nomatch h), fun h => absurd (lt_trans h1 h) (lt_irrefl _)⟩
  · subst h2
    exact ⟨(fun h => nomatch h), fun h => absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ => (lt_or_gt_of_ne h2).resolve_left h1, fun _ => rfl⟩

theorem cmpOfLT_self {α : Type*} [LinearOrder α] (a : α) : cmpOfLT a a = .eq :=
  cmpOfLT_eq_eq.mpr rfl

theorem cmpOfLT_swap {α : Type*} [LinearOrder α] (a b : α) :
    cmpOfLT b a = (cmpOfLT a b).swap := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [cmpOfLT_eq_lt.mpr h, cmpOfLT_eq_gt.mpr h]; rfl
  · rw [cmpOfLT_self]; rfl
  · rw [cmpOfLT_eq_gt.mpr h, cmpOfLT_eq_lt.mpr h]; rfl

theorem cmpOfLT_trans_lt {α : Type*} [LinearOrder α] {a b c : α}
    (h₁ : cmpOfLT a b = .lt) (h₂ : cmpOfLT b c = .lt) : cmpOfLT a c = .lt :=
  cmpOfLT_eq_lt.mpr (lt_trans (cmpOfLT_eq_lt.mp h₁) (cmpOfLT_eq_lt.mp h₂))

/-- Three-way lexicographic comparison on lists over a linear order. -/
def listCmp {α : Type*} [LinearOrder α] : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpOfLT x y with
      | .eq => listCmp xs ys
      | o => o

theorem listCmp_eq_lt_iff {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listCmp l₁ l₂ = .lt ↔ LexLt l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [listCmp, LexLt]
    | cons _ _ =>
      simp only [listCmp, true_iff]
      exact List.Lex.nil
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [listCmp, LexLt]
    | cons y ys =>
      simp only [listCmp]
      cases hxy : cmpOfLT x y
      · simp only [true_iff]
        exact List.Lex.rel (cmpOfLT_eq_lt.mp hxy)
      · have heq : x = y := cmpOfLT_eq_eq.mp hxy
        subst heq
        rw [ih ys]
        exact List.lex_cons_iff.symm
      · simp only [reduceCtorEq, false_iff]
        intro hlex
        have hgt : y < x := cmpOfLT_eq_gt.mp hxy
        cases hlex with
        | rel hlt => exact absurd (lt_trans hlt hgt) (lt_irrefl _)
        | cons _ => exact absurd hgt (lt_irrefl _)

theorem listCmp_eq_eq_iff {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listCmp l₁ l₂ = .eq ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp [listCmp]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [listCmp]
    | cons y ys =>
      simp only [listCmp]
      cases hxy : cmpOfLT x y
      · simp only [reduceCtorEq, false_iff]
        intro h
        cases h
        exact absurd (cmpOfLT_eq_lt.mp hxy) (lt_irrefl _)
      · have heq : x = y := cmpOfLT_eq_eq.mp hxy
        subst heq
        simp [ih ys]
      · simp only [reduceCtorEq, false_iff]
        intro h
        cases h
        exact absurd (cmpOfLT_eq_gt.mp hxy) (lt_irrefl _)

theorem listCmp_swap {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listCmp l₂ l₁ = (listCmp l₁ l₂).swap := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> rfl
  | cons x xs ih =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      simp only [listCmp, cmpOfLT_swap x y]
      cases hxy : cmpOfLT x y <;> simp [ih ys]

theorem listCmp_eq_gt_iff {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listCmp l₁ l₂ = .gt ↔ LexLt l₂ l₁ := by
  rw [← listCmp_eq_lt_iff]
  have h := listCmp_swap l₁ l₂
  cases hc : listCmp l₁ l₂ <;> simp_all

theorem listCmp_self {α : Type*} [LinearOrder α] (l : List α) : listCmp l l = .eq :=
  (listCmp_eq_eq_iff l l).mpr rfl

mutual
  /-- Exact structural lexicographic comparison on canonical terms:
  `atom < bvar < lam < app`, comparing heads and argument lists lexicographically. -/
  def termCmp {H : Type*} [LinearOrder H] : NormTerm H → NormTerm H → Ordering
    | .atom a₁, .atom a₂ => cmpOfLT a₁ a₂
    | .atom _, _ => .lt
    | .bvar _, .atom _ => .gt
    | .bvar i₁, .bvar i₂ => cmpOfLT i₁ i₂
    | .bvar _, _ => .lt
    | .lam _, .atom _ => .gt
    | .lam _, .bvar _ => .gt
    | .lam b₁, .lam b₂ => termCmp b₁ b₂
    | .lam _, .app _ _ => .lt
    | .app _ _, .atom _ => .gt
    | .app _ _, .bvar _ => .gt
    | .app _ _, .lam _ => .gt
    | .app h₁ xs₁, .app h₂ xs₂ =>
        match cmpOfLT h₁ h₂ with
        | .eq => listTermCmp xs₁ xs₂
        | o => o

  /-- Mutual lexicographic comparison on lists of canonical terms. -/
  def listTermCmp {H : Type*} [LinearOrder H] : List (NormTerm H) → List (NormTerm H) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
        match termCmp x y with
        | .eq => listTermCmp xs ys
        | o => o
end

mutual
  theorem termCmp_self {H : Type*} [LinearOrder H] : ∀ t : NormTerm H, termCmp t t = .eq
    | .atom a => cmpOfLT_self a
    | .bvar i => cmpOfLT_self i
    | .lam b => termCmp_self b
    | .app h xs => by
        simp only [termCmp, cmpOfLT_self]
        exact listTermCmp_self xs

  theorem listTermCmp_self {H : Type*} [LinearOrder H] :
      ∀ xs : List (NormTerm H), listTermCmp xs xs = .eq
    | [] => rfl
    | x :: xs => by
        simp only [listTermCmp, termCmp_self x]
        exact listTermCmp_self xs
end

mutual
  theorem termCmp_eq_eq_imp {H : Type*} [LinearOrder H] :
      ∀ (t₁ t₂ : NormTerm H), termCmp t₁ t₂ = .eq → t₁ = t₂
    | .atom a₁, .atom a₂, h => congrArg NormTerm.atom (cmpOfLT_eq_eq.mp h)
    | .atom _, .bvar _, h => nomatch h
    | .atom _, .lam _, h => nomatch h
    | .atom _, .app _ _, h => nomatch h
    | .bvar _, .atom _, h => nomatch h
    | .bvar i₁, .bvar i₂, h => congrArg NormTerm.bvar (cmpOfLT_eq_eq.mp h)
    | .bvar _, .lam _, h => nomatch h
    | .bvar _, .app _ _, h => nomatch h
    | .lam _, .atom _, h => nomatch h
    | .lam _, .bvar _, h => nomatch h
    | .lam b₁, .lam b₂, h => congrArg NormTerm.lam (termCmp_eq_eq_imp b₁ b₂ h)
    | .lam _, .app _ _, h => nomatch h
    | .app _ _, .atom _, h => nomatch h
    | .app _ _, .bvar _, h => nomatch h
    | .app _ _, .lam _, h => nomatch h
    | .app h₁ xs₁, .app h₂ xs₂, h => by
        simp only [termCmp] at h
        cases hh : cmpOfLT h₁ h₂
        · rw [hh] at h; cases h
        · rw [hh] at h
          have heqH := cmpOfLT_eq_eq.mp hh
          have heqX := listTermCmp_eq_eq_imp xs₁ xs₂ h
          rw [heqH, heqX]
        · rw [hh] at h; cases h

  theorem listTermCmp_eq_eq_imp {H : Type*} [LinearOrder H] :
      ∀ (xs₁ xs₂ : List (NormTerm H)), listTermCmp xs₁ xs₂ = .eq → xs₁ = xs₂
    | [], [], _ => rfl
    | [], _ :: _, h => nomatch h
    | _ :: _, [], h => nomatch h
    | x :: xs, y :: ys, h => by
        simp only [listTermCmp] at h
        cases hx : termCmp x y
        · rw [hx] at h; cases h
        · rw [hx] at h
          rw [termCmp_eq_eq_imp x y hx, listTermCmp_eq_eq_imp xs ys h]
        · rw [hx] at h; cases h
end

mutual
  theorem termCmp_swap {H : Type*} [LinearOrder H] :
      ∀ (t₁ t₂ : NormTerm H), termCmp t₂ t₁ = (termCmp t₁ t₂).swap
    | .atom a₁, .atom a₂ => cmpOfLT_swap a₁ a₂
    | .atom _, .bvar _ => rfl
    | .atom _, .lam _ => rfl
    | .atom _, .app _ _ => rfl
    | .bvar _, .atom _ => rfl
    | .bvar i₁, .bvar i₂ => cmpOfLT_swap i₁ i₂
    | .bvar _, .lam _ => rfl
    | .bvar _, .app _ _ => rfl
    | .lam _, .atom _ => rfl
    | .lam _, .bvar _ => rfl
    | .lam b₁, .lam b₂ => termCmp_swap b₁ b₂
    | .lam _, .app _ _ => rfl
    | .app _ _, .atom _ => rfl
    | .app _ _, .bvar _ => rfl
    | .app _ _, .lam _ => rfl
    | .app h₁ xs₁, .app h₂ xs₂ => by
        simp only [termCmp, cmpOfLT_swap h₁ h₂]
        cases cmpOfLT h₁ h₂
        · rfl
        · exact listTermCmp_swap xs₁ xs₂
        · rfl

  theorem listTermCmp_swap {H : Type*} [LinearOrder H] :
      ∀ (xs₁ xs₂ : List (NormTerm H)), listTermCmp xs₂ xs₁ = (listTermCmp xs₁ xs₂).swap
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | x :: xs, y :: ys => by
        simp only [listTermCmp, termCmp_swap x y]
        cases termCmp x y
        · rfl
        · exact listTermCmp_swap xs ys
        · rfl
end

mutual
  theorem termCmp_trans_lt {H : Type*} [LinearOrder H] :
      ∀ (t₁ t₂ t₃ : NormTerm H),
        termCmp t₁ t₂ = .lt → termCmp t₂ t₃ = .lt → termCmp t₁ t₃ = .lt
    | .atom a₁, .atom a₂, .atom a₃, h₁, h₂ => cmpOfLT_trans_lt h₁ h₂
    | .atom _, .atom _, .bvar _, _, _ => rfl
    | .atom _, .atom _, .lam _, _, _ => rfl
    | .atom _, .atom _, .app _ _, _, _ => rfl
    | .atom _, .bvar _, .bvar _, _, _ => rfl
    | .atom _, .bvar _, .lam _, _, _ => rfl
    | .atom _, .bvar _, .app _ _, _, _ => rfl
    | .atom _, .lam _, .lam _, _, _ => rfl
    | .atom _, .lam _, .app _ _, _, _ => rfl
    | .atom _, .app _ _, .app _ _, _, _ => rfl
    | .bvar i₁, .bvar i₂, .bvar i₃, h₁, h₂ => cmpOfLT_trans_lt h₁ h₂
    | .bvar _, .bvar _, .lam _, _, _ => rfl
    | .bvar _, .bvar _, .app _ _, _, _ => rfl
    | .bvar _, .lam _, .lam _, _, _ => rfl
    | .bvar _, .lam _, .app _ _, _, _ => rfl
    | .bvar _, .app _ _, .app _ _, _, _ => rfl
    | .lam b₁, .lam b₂, .lam b₃, h₁, h₂ => termCmp_trans_lt b₁ b₂ b₃ h₁ h₂
    | .lam _, .lam _, .app _ _, _, _ => rfl
    | .lam _, .app _ _, .app _ _, _, _ => rfl
    | .app h₁ xs₁, .app h₂ xs₂, .app h₃ xs₃, h12, h23 => by
        simp only [termCmp] at h12 h23 ⊢
        cases hh12 : cmpOfLT h₁ h₂ <;> cases hh23 : cmpOfLT h₂ h₃
        · rw [cmpOfLT_trans_lt hh12 hh23]
        · have heq := cmpOfLT_eq_eq.mp hh23; subst heq; rw [hh12]
        · rw [hh23] at h23; cases h23
        · have heq := cmpOfLT_eq_eq.mp hh12; subst heq; rw [hh23]
        · have heq1 := cmpOfLT_eq_eq.mp hh12
          have heq2 := cmpOfLT_eq_eq.mp hh23
          subst heq1; subst heq2
          rw [hh12] at h12; rw [hh23] at h23
          rw [cmpOfLT_self]
          exact listTermCmp_trans_lt xs₁ xs₂ xs₃ h12 h23
        · rw [hh23] at h23; cases h23
        · rw [hh12] at h12; cases h12
        · rw [hh12] at h12; cases h12
        · rw [hh12] at h12; cases h12
    | .atom _, .bvar _, .atom _, _, h₂ => nomatch h₂
    | .atom _, .lam _, .atom _, _, h₂ => nomatch h₂
    | .atom _, .lam _, .bvar _, _, h₂ => nomatch h₂
    | .atom _, .app _ _, .atom _, _, h₂ => nomatch h₂
    | .atom _, .app _ _, .bvar _, _, h₂ => nomatch h₂
    | .atom _, .app _ _, .lam _, _, h₂ => nomatch h₂
    | .bvar _, .atom _, _, h₁, _ => nomatch h₁
    | .bvar _, .bvar _, .atom _, _, h₂ => nomatch h₂
    | .bvar _, .lam _, .atom _, _, h₂ => nomatch h₂
    | .bvar _, .lam _, .bvar _, _, h₂ => nomatch h₂
    | .bvar _, .app _ _, .atom _, _, h₂ => nomatch h₂
    | .bvar _, .app _ _, .bvar _, _, h₂ => nomatch h₂
    | .bvar _, .app _ _, .lam _, _, h₂ => nomatch h₂
    | .lam _, .atom _, _, h₁, _ => nomatch h₁
    | .lam _, .bvar _, _, h₁, _ => nomatch h₁
    | .lam _, .lam _, .atom _, _, h₂ => nomatch h₂
    | .lam _, .lam _, .bvar _, _, h₂ => nomatch h₂
    | .lam _, .app _ _, .atom _, _, h₂ => nomatch h₂
    | .lam _, .app _ _, .bvar _, _, h₂ => nomatch h₂
    | .lam _, .app _ _, .lam _, _, h₂ => nomatch h₂
    | .app _ _, .atom _, _, h₁, _ => nomatch h₁
    | .app _ _, .bvar _, _, h₁, _ => nomatch h₁
    | .app _ _, .lam _, _, h₁, _ => nomatch h₁
    | .app _ _, .app _ _, .atom _, _, h₂ => nomatch h₂
    | .app _ _, .app _ _, .bvar _, _, h₂ => nomatch h₂
    | .app _ _, .app _ _, .lam _, _, h₂ => nomatch h₂

  theorem listTermCmp_trans_lt {H : Type*} [LinearOrder H] :
      ∀ (xs₁ xs₂ xs₃ : List (NormTerm H)),
        listTermCmp xs₁ xs₂ = .lt → listTermCmp xs₂ xs₃ = .lt → listTermCmp xs₁ xs₃ = .lt
    | [], [], _, h₁, _ => nomatch h₁
    | [], _ :: _, [], _, h₂ => nomatch h₂
    | [], _ :: _, _ :: _, _, _ => rfl
    | _ :: _, [], _, h₁, _ => nomatch h₁
    | _ :: _, _ :: _, [], _, h₂ => nomatch h₂
    | x :: xs, y :: ys, z :: zs, h12, h23 => by
        simp only [listTermCmp] at h12 h23 ⊢
        cases hxy : termCmp x y <;> cases hyz : termCmp y z
        · rw [termCmp_trans_lt x y z hxy hyz]
        · have heq := termCmp_eq_eq_imp y z hyz; subst heq; rw [hxy]
        · rw [hyz] at h23; cases h23
        · have heq := termCmp_eq_eq_imp x y hxy; subst heq; rw [hyz]
        · have heq1 := termCmp_eq_eq_imp x y hxy
          have heq2 := termCmp_eq_eq_imp y z hyz
          subst heq1; subst heq2
          rw [hxy] at h12; rw [hyz] at h23
          rw [termCmp_self]
          exact listTermCmp_trans_lt xs ys zs h12 h23
        · rw [hyz] at h23; cases h23
        · rw [hxy] at h12; cases h12
        · rw [hxy] at h12; cases h12
        · rw [hxy] at h12; cases h12
end

theorem termCmp_eq_eq {H : Type*} [LinearOrder H] {t₁ t₂ : NormTerm H} :
    termCmp t₁ t₂ = .eq ↔ t₁ = t₂ :=
  ⟨termCmp_eq_eq_imp t₁ t₂, fun h => h ▸ termCmp_self t₁⟩

/-- Exact structural lexicographic `LinearOrder` on `NormTerm H`. -/
instance instLinearOrderNormTerm {H : Type*} [LinearOrder H] : LinearOrder (NormTerm H) where
  le a b := termCmp a b ≠ .gt
  lt a b := termCmp a b = .lt
  le_refl a := by rw [termCmp_self]; decide
  le_trans a b c hab hbc := by
    cases h1 : termCmp a b
    · cases h2 : termCmp b c
      · rw [termCmp_trans_lt a b c h1 h2]; decide
      · have heq := termCmp_eq_eq.mp h2; subst heq; rw [h1]; decide
      · exact absurd h2 hbc
    · have heq := termCmp_eq_eq.mp h1; subst heq; exact hbc
    · exact absurd h1 hab
  lt_iff_le_not_ge a b := by
    have hsw := termCmp_swap a b
    cases h : termCmp a b <;> simp [h] at hsw ⊢ <;> simp [hsw]
  le_antisymm a b hab hba := by
    have hsw := termCmp_swap a b
    cases h : termCmp a b
    · rw [h] at hsw; exact absurd hsw hba
    · exact termCmp_eq_eq.mp h
    · exact absurd h hab
  le_total a b := by
    have hsw := termCmp_swap a b
    cases h : termCmp a b
    · left; simp
    · left; simp
    · right; rw [h] at hsw; rw [hsw]; decide
  compare := termCmp
  compare_eq_compareOfLessAndEq a b := by
    change termCmp a b = if termCmp a b = .lt then .lt else if a = b then .eq else .gt
    cases h : termCmp a b
    · simp
    · simp [termCmp_eq_eq.mp h]
    · have hne : a ≠ b := fun heq => by subst heq; rw [termCmp_self] at h; cases h
      simp [hne]
  toDecidableLE a b := inferInstanceAs (Decidable (termCmp a b ≠ .gt))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (termCmp a b = .lt))

theorem termCmp_eq_lt {H : Type*} [LinearOrder H] {t₁ t₂ : NormTerm H} :
    termCmp t₁ t₂ = .lt ↔ t₁ < t₂ :=
  Iff.rfl

theorem termCmp_eq_gt {H : Type*} [LinearOrder H] {t₁ t₂ : NormTerm H} :
    termCmp t₁ t₂ = .gt ↔ t₂ < t₁ := by
  have hsw := termCmp_swap t₁ t₂
  change termCmp t₁ t₂ = .gt ↔ termCmp t₂ t₁ = .lt
  cases h : termCmp t₁ t₂ <;> simp_all

theorem cmpOfLT_normTerm {H : Type*} [LinearOrder H] (t₁ t₂ : NormTerm H) :
    cmpOfLT t₁ t₂ = termCmp t₁ t₂ := by
  cases h : termCmp t₁ t₂
  · exact cmpOfLT_eq_lt.mpr (termCmp_eq_lt.mp h)
  · exact cmpOfLT_eq_eq.mpr (termCmp_eq_eq.mp h)
  · exact cmpOfLT_eq_gt.mpr (termCmp_eq_gt.mp h)

theorem listTermCmp_eq_listCmp {H : Type*} [LinearOrder H] (xs ys : List (NormTerm H)) :
    listTermCmp xs ys = listCmp xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [listTermCmp, listCmp, cmpOfLT_normTerm]
      cases termCmp x y <;> simp [ih ys]

theorem listTermCmp_eq_lt_iff {H : Type*} [LinearOrder H] (xs ys : List (NormTerm H)) :
    listTermCmp xs ys = .lt ↔ LexLt xs ys := by
  rw [listTermCmp_eq_listCmp, listCmp_eq_lt_iff]

theorem atom_lt_iff {H : Type*} [LinearOrder H] {a₁ a₂ : H} :
    NormTerm.atom a₁ < NormTerm.atom a₂ ↔ a₁ < a₂ := by
  change termCmp (.atom a₁) (.atom a₂) = .lt ↔ a₁ < a₂
  exact cmpOfLT_eq_lt

theorem bvar_lt_iff {H : Type*} [LinearOrder H] {i₁ i₂ : ℕ} :
    (NormTerm.bvar i₁ : NormTerm H) < NormTerm.bvar i₂ ↔ i₁ < i₂ := by
  change termCmp (.bvar i₁ : NormTerm H) (.bvar i₂) = .lt ↔ i₁ < i₂
  exact cmpOfLT_eq_lt

theorem lam_lt_iff {H : Type*} [LinearOrder H] {b₁ b₂ : NormTerm H} :
    NormTerm.lam b₁ < NormTerm.lam b₂ ↔ b₁ < b₂ :=
  Iff.rfl

theorem app_lt_iff {H : Type*} [LinearOrder H] {h₁ h₂ : H} {xs₁ xs₂ : List (NormTerm H)} :
    NormTerm.app h₁ xs₁ < NormTerm.app h₂ xs₂ ↔ h₁ < h₂ ∨ (h₁ = h₂ ∧ LexLt xs₁ xs₂) := by
  change termCmp (.app h₁ xs₁) (.app h₂ xs₂) = .lt ↔ _
  simp only [termCmp]
  cases hh : cmpOfLT h₁ h₂
  · have hlt := cmpOfLT_eq_lt.mp hh
    exact ⟨fun _ => Or.inl hlt, fun _ => rfl⟩
  · have heq := cmpOfLT_eq_eq.mp hh
    subst heq
    rw [listTermCmp_eq_lt_iff]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun hlt => absurd hlt (lt_irrefl _)) And.right⟩
  · have hgt := cmpOfLT_eq_gt.mp hh
    exact ⟨(fun h => nomatch h), fun h =>
      h.elim (fun hlt => absurd (lt_trans hlt hgt) (lt_irrefl _))
        (fun ⟨heq, _⟩ => absurd heq (ne_of_gt hgt))⟩

theorem app_same_head_lt_iff {H : Type*} [LinearOrder H] {h : H} {xs₁ xs₂ : List (NormTerm H)} :
    NormTerm.app h xs₁ < NormTerm.app h xs₂ ↔ LexLt xs₁ xs₂ := by
  rw [app_lt_iff]
  exact ⟨fun h => h.elim (fun hlt => absurd hlt (lt_irrefl _)) And.right, fun h => Or.inr ⟨rfl, h⟩⟩

theorem atom_lt_bvar {H : Type*} [LinearOrder H] (a : H) (i : ℕ) :
    NormTerm.atom a < NormTerm.bvar i := rfl

theorem bvar_lt_lam {H : Type*} [LinearOrder H] (i : ℕ) (b : NormTerm H) :
    NormTerm.bvar i < NormTerm.lam b := rfl

theorem lam_lt_app {H : Type*} [LinearOrder H] (b : NormTerm H) (h : H) (xs : List (NormTerm H)) :
    NormTerm.lam b < NormTerm.app h xs := rfl

end Terms

section Binders

/-- Written terms retaining binder variable names. -/
inductive SpelledTerm (H : Type*) where
  | atom (a : H) : SpelledTerm H
  | bvar (idx : ℕ) : SpelledTerm H
  | lam (binderName : String) (body : SpelledTerm H) : SpelledTerm H
  | app (head : H) (args : List (SpelledTerm H)) : SpelledTerm H
  deriving Repr

mutual
  /-- Erase written binder names to canonical de Bruijn `NormTerm`. -/
  def eraseNames {H : Type*} : SpelledTerm H → NormTerm H
    | .atom a => .atom a
    | .bvar i => .bvar i
    | .lam _ body => .lam (eraseNames body)
    | .app h args => .app h (eraseNamesList args)

  /-- Mutual name erasure on argument lists. -/
  def eraseNamesList {H : Type*} : List (SpelledTerm H) → List (NormTerm H)
    | [] => []
    | t :: ts => eraseNames t :: eraseNamesList ts
end

/-- Structural alpha-equivalence on written terms: identical everywhere except possibly
binder variable names. -/
inductive AlphaEquiv {H : Type*} : SpelledTerm H → SpelledTerm H → Prop where
  | atom (a : H) : AlphaEquiv (.atom a) (.atom a)
  | bvar (i : ℕ) : AlphaEquiv (.bvar i) (.bvar i)
  | lam (n₁ n₂ : String) {b₁ b₂ : SpelledTerm H} :
      AlphaEquiv b₁ b₂ → AlphaEquiv (.lam n₁ b₁) (.lam n₂ b₂)
  | app (h : H) {xs₁ xs₂ : List (SpelledTerm H)} :
      List.Forall₂ AlphaEquiv xs₁ xs₂ → AlphaEquiv (.app h xs₁) (.app h xs₂)

mutual
  theorem alphaEquiv_of_eraseNames_eq {H : Type*} :
      ∀ {s₁ s₂ : SpelledTerm H}, eraseNames s₁ = eraseNames s₂ → AlphaEquiv s₁ s₂
    | .atom a₁, .atom a₂, h => by cases h; exact .atom a₁
    | .bvar i₁, .bvar i₂, h => by cases h; exact .bvar i₁
    | .lam n₁ b₁, .lam n₂ b₂, h => by
        simp only [eraseNames, NormTerm.lam.injEq] at h
        exact .lam n₁ n₂ (alphaEquiv_of_eraseNames_eq h)
    | .app h₁ xs₁, .app h₂ xs₂, h => by
        simp only [eraseNames, NormTerm.app.injEq] at h
        rcases h with ⟨rfl, hxs⟩
        exact .app h₁ (alphaEquiv_list_of_eraseNames_eq hxs)
    | .atom _, .bvar _, h => nomatch h
    | .atom _, .lam _ _, h => nomatch h
    | .atom _, .app _ _, h => nomatch h
    | .bvar _, .atom _, h => nomatch h
    | .bvar _, .lam _ _, h => nomatch h
    | .bvar _, .app _ _, h => nomatch h
    | .lam _ _, .atom _, h => nomatch h
    | .lam _ _, .bvar _, h => nomatch h
    | .lam _ _, .app _ _, h => nomatch h
    | .app _ _, .atom _, h => nomatch h
    | .app _ _, .bvar _, h => nomatch h
    | .app _ _, .lam _ _, h => nomatch h

  theorem alphaEquiv_list_of_eraseNames_eq {H : Type*} :
      ∀ {xs₁ xs₂ : List (SpelledTerm H)},
        eraseNamesList xs₁ = eraseNamesList xs₂ → List.Forall₂ AlphaEquiv xs₁ xs₂
    | [], [], _ => .nil
    | [], _ :: _, h => nomatch h
    | _ :: _, [], h => nomatch h
    | x :: xs, y :: ys, h => by
        simp only [eraseNamesList, List.cons.injEq] at h
        exact .cons (alphaEquiv_of_eraseNames_eq h.1) (alphaEquiv_list_of_eraseNames_eq h.2)
end

mutual
  theorem eraseNames_eq_of_alphaEquiv {H : Type*} :
      ∀ {s₁ s₂ : SpelledTerm H}, AlphaEquiv s₁ s₂ → eraseNames s₁ = eraseNames s₂
    | _, _, .atom _ => rfl
    | _, _, .bvar _ => rfl
    | _, _, .lam _ _ hb => congrArg NormTerm.lam (eraseNames_eq_of_alphaEquiv hb)
    | _, _, .app h hxs => congrArg (NormTerm.app h) (eraseNamesList_eq_of_alphaEquiv hxs)

  theorem eraseNamesList_eq_of_alphaEquiv {H : Type*} :
      ∀ {xs₁ xs₂ : List (SpelledTerm H)},
        List.Forall₂ AlphaEquiv xs₁ xs₂ → eraseNamesList xs₁ = eraseNamesList xs₂
    | _, _, .nil => rfl
    | _, _, .cons hx hxs =>
        congrArg₂ List.cons (eraseNames_eq_of_alphaEquiv hx) (eraseNamesList_eq_of_alphaEquiv hxs)
end

theorem alphaEquiv_iff_eraseNames_eq {H : Type*} {s₁ s₂ : SpelledTerm H} :
    AlphaEquiv s₁ s₂ ↔ eraseNames s₁ = eraseNames s₂ :=
  ⟨eraseNames_eq_of_alphaEquiv, alphaEquiv_of_eraseNames_eq⟩

/-- Alpha-equivalent spelled terms have identical erased form and compare `.eq` under `termCmp`. -/
theorem eraseNames_alpha_invariant {H : Type*} [LinearOrder H] {s₁ s₂ : SpelledTerm H}
    (h : AlphaEquiv s₁ s₂) :
    eraseNames s₁ = eraseNames s₂ ∧ termCmp (eraseNames s₁) (eraseNames s₂) = .eq := by
  have heq := eraseNames_eq_of_alphaEquiv h
  exact ⟨heq, by rw [heq, termCmp_self]⟩

mutual
  /-- Standard de Bruijn shift lifting indices `≥ cutoff` by `delta`. -/
  def deBruijnShift {H : Type*} (cutoff delta : ℕ) : NormTerm H → NormTerm H
    | .atom a => .atom a
    | .bvar i => .bvar (if cutoff ≤ i then i + delta else i)
    | .lam body => .lam (deBruijnShift (cutoff + 1) delta body)
    | .app h args => .app h (deBruijnShiftList cutoff delta args)

  /-- Mutual de Bruijn shift on argument lists. -/
  def deBruijnShiftList {H : Type*} (cutoff delta : ℕ) : List (NormTerm H) → List (NormTerm H)
    | [] => []
    | t :: ts => deBruijnShift cutoff delta t :: deBruijnShiftList cutoff delta ts
end

mutual
  theorem termCmp_deBruijnShift {H : Type*} [LinearOrder H] (cutoff delta : ℕ) :
      ∀ (t₁ t₂ : NormTerm H),
        termCmp (deBruijnShift cutoff delta t₁) (deBruijnShift cutoff delta t₂) = termCmp t₁ t₂
    | .atom _, .atom _ => rfl
    | .atom _, .bvar _ => rfl
    | .atom _, .lam _ => rfl
    | .atom _, .app _ _ => rfl
    | .bvar _, .atom _ => rfl
    | .bvar i₁, .bvar i₂ => by
        simp only [deBruijnShift, termCmp]
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · rw [cmpOfLT_eq_lt.mpr hlt, cmpOfLT_eq_lt]
          split_ifs <;> omega
        · rw [cmpOfLT_self, cmpOfLT_self]
        · rw [cmpOfLT_eq_gt.mpr hgt, cmpOfLT_eq_gt]
          split_ifs <;> omega
    | .bvar _, .lam _ => rfl
    | .bvar _, .app _ _ => rfl
    | .lam _, .atom _ => rfl
    | .lam _, .bvar _ => rfl
    | .lam b₁, .lam b₂ => termCmp_deBruijnShift (cutoff + 1) delta b₁ b₂
    | .lam _, .app _ _ => rfl
    | .app _ _, .atom _ => rfl
    | .app _ _, .bvar _ => rfl
    | .app _ _, .lam _ => rfl
    | .app h₁ xs₁, .app h₂ xs₂ => by
        simp only [deBruijnShift, termCmp]
        cases cmpOfLT h₁ h₂
        · rfl
        · exact listTermCmp_deBruijnShift cutoff delta xs₁ xs₂
        · rfl

  theorem listTermCmp_deBruijnShift {H : Type*} [LinearOrder H] (cutoff delta : ℕ) :
      ∀ (xs₁ xs₂ : List (NormTerm H)),
        listTermCmp (deBruijnShiftList cutoff delta xs₁) (deBruijnShiftList cutoff delta xs₂) =
          listTermCmp xs₁ xs₂
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | x :: xs, y :: ys => by
        simp only [deBruijnShiftList, listTermCmp, termCmp_deBruijnShift cutoff delta x y]
        cases termCmp x y
        · rfl
        · exact listTermCmp_deBruijnShift cutoff delta xs ys
        · rfl
end

/-- Uniform de Bruijn shifting preserves the structural term order strictly. -/
theorem deBruijnShift_strictMono {H : Type*} [LinearOrder H] (cutoff delta : ℕ) :
    StrictMono (deBruijnShift (H := H) cutoff delta) := by
  intro t₁ t₂ hlt
  rw [← termCmp_eq_lt, termCmp_deBruijnShift]
  exact termCmp_eq_lt.mpr hlt

end Binders

section ListHelpers

/-- Contiguous slice replacement on a vector. -/
def applyVecSlice {α : Type*} (xs : List α) (i len : ℕ) (repl : List α) : List α :=
  xs.take i ++ repl ++ xs.drop (i + len)

theorem take_append_drop_take {α : Type*} (xs : List α) {a b : ℕ} (hab : a ≤ b) :
    xs.take a ++ (xs.drop a).take (b - a) = xs.take b := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
      cases a with
      | zero => simp
      | succ a =>
          cases b with
          | zero => omega
          | succ b =>
              simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                Nat.succ_sub_succ_eq_sub]
              exact congrArg (x :: ·) (ih (Nat.le_of_succ_le_succ hab))

theorem drop_take_append_drop {α : Type*} (xs : List α) {a b : ℕ} (hab : a ≤ b) :
    (xs.drop a).take (b - a) ++ xs.drop b = xs.drop a := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
      cases a with
      | zero =>
          simp only [List.drop_zero, Nat.sub_zero, List.take_append_drop]
      | succ a =>
          cases b with
          | zero => omega
          | succ b =>
              simp only [List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
              exact ih (Nat.le_of_succ_le_succ hab)

theorem applyVecSlice_decomp {α : Type*} (xs : List α) (i len : ℕ) (repl : List α) {p q : ℕ}
    (hp : p ≤ i) (hq : i + len ≤ q) :
    applyVecSlice xs i len repl =
      xs.take p ++
        ((xs.drop p).take (i - p) ++ repl ++ (xs.drop (i + len)).take (q - (i + len))) ++
        xs.drop q := by
  unfold applyVecSlice
  have h1 := take_append_drop_take xs hp
  have h2 := drop_take_append_drop xs hq
  conv_lhs => rw [← h1, ← h2]
  simp only [List.append_assoc]

theorem applyVecSlice_single_eq_set {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) (a : α) :
    applyVecSlice xs i 1 [a] = xs.set i a := by
  unfold applyVecSlice
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.take_succ_cons, List.cons_append, List.drop_succ_cons,
            List.set_cons_succ, Nat.succ_add]
          exact congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

theorem applyVecSlice_noop {α : Type*} (xs : List α) (i len : ℕ) :
    applyVecSlice xs i len ((xs.drop i).take len) = xs := by
  unfold applyVecSlice
  have h := drop_take_append_drop xs (Nat.le_add_right i len)
  rw [Nat.add_sub_cancel_left] at h
  rw [List.append_assoc, h, List.take_append_drop]

end ListHelpers

section OrderPreservationAndDeltas

variable {α : Type*} [LinearOrder α]

theorem listCmp_append_left (p l₁ l₂ : List α) :
    listCmp (p ++ l₁) (p ++ l₂) = listCmp l₁ l₂ := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      simp only [List.cons_append, listCmp, cmpOfLT_self]
      exact ih

theorem lexLt_append_left {p l₁ l₂ : List α} :
    LexLt (p ++ l₁) (p ++ l₂) ↔ LexLt l₁ l₂ := by
  rw [← listCmp_eq_lt_iff, listCmp_append_left, listCmp_eq_lt_iff]

theorem listCmp_append_right_of_length_eq {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (suf : List α) :
    listCmp (l₁ ++ suf) (l₂ ++ suf) = listCmp l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact listCmp_self suf
      | cons _ _ => simp at hlen
  | cons a l₁ ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons b l₂ =>
          simp only [List.cons_append, listCmp]
          cases cmpOfLT a b
          · rfl
          · exact ih (Nat.succ.inj hlen)
          · rfl

theorem listCmp_set_same (xs : List α) {i : ℕ} (hi : i < xs.length) (a b : α) :
    listCmp (xs.set i a) (xs.set i b) = cmpOfLT a b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, listCmp]
          cases cmpOfLT a b
          · rfl
          · exact listCmp_self xs
          · rfl
      | succ i =>
          simp only [List.set_cons_succ, listCmp, cmpOfLT_self]
          exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listCmp_set_disjoint (xs : List α) {i₁ i₂ : ℕ}
    (h12 : i₁ < i₂) (h2 : i₂ < xs.length) (a b : α) :
    listCmp (xs.set i₁ a) (xs.set i₂ b) =
      match cmpOfLT a xs[i₁] with
      | .eq => (cmpOfLT b xs[i₂]).swap
      | o => o := by
  induction xs generalizing i₁ i₂ with
  | nil => simp at h2
  | cons x xs ih =>
      cases i₁ with
      | zero =>
          cases i₂ with
          | zero => omega
          | succ j =>
              simp only [List.set_cons_zero, List.set_cons_succ, listCmp, List.getElem_cons_zero,
                List.getElem_cons_succ]
              cases ha : cmpOfLT a x
              · rfl
              · have hj : j < xs.length := Nat.lt_of_succ_lt_succ h2
                have h := listCmp_set_same xs hj xs[j] b
                rw [List.set_getElem_self hj] at h
                rw [h, cmpOfLT_swap b xs[j]]
              · rfl
      | succ k₁ =>
          cases i₂ with
          | zero => omega
          | succ k₂ =>
              simp only [List.set_cons_succ, listCmp, cmpOfLT_self, List.getElem_cons_succ]
              exact ih (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h2)

/-- Replacing argument `i` inside `app h args` strictly preserves `<`. -/
theorem app_replace_lt_iff {H : Type*} [LinearOrder H] (h : H) (args : List (NormTerm H))
    {i : ℕ} (hi : i < args.length) (c' : NormTerm H) :
    NormTerm.app h (args.set i c') < NormTerm.app h args ↔ c' < args[i] := by
  rw [app_same_head_lt_iff, ← listCmp_eq_lt_iff]
  have h := listCmp_set_same args hi c' args[i]
  rw [List.set_getElem_self hi] at h
  rw [h, cmpOfLT_eq_lt]

/-- Rigid LCA theorem: for disjoint argument indices `i₁ < i₂ < args.length` with a nontrivial
edit at `i₁` (`c'₁ ≠ args[i₁]`), the comparison depends ONLY on `c'₁ < args[i₁]` and is
completely independent of `c'₂`. -/
theorem app_disjoint_pos_lt_iff {H : Type*} [LinearOrder H] (h : H) (args : List (NormTerm H))
    {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (h2 : i₂ < args.length) (c'₁ c'₂ : NormTerm H)
    (hne : c'₁ ≠ args[i₁]) :
    NormTerm.app h (args.set i₁ c'₁) < NormTerm.app h (args.set i₂ c'₂) ↔ c'₁ < args[i₁] := by
  rw [app_same_head_lt_iff, ← listCmp_eq_lt_iff, listCmp_set_disjoint args h12 h2 c'₁ c'₂]
  cases hc : cmpOfLT c'₁ args[i₁]
  · simp [cmpOfLT_eq_lt.mp hc]
  · exact absurd (cmpOfLT_eq_eq.mp hc) hne
  · have hgt := cmpOfLT_eq_gt.mp hc
    simp [not_lt_of_gt hgt]

/-- Single-element insertion into a sorted multiset is unconditionally strictly monotone. -/
theorem cons_toSortedList_lt_iff (rest : Multiset α) (x₁ x₂ : α) :
    LexLt (toSortedList (x₁ ::ₘ rest)) (toSortedList (x₂ ::ₘ rest)) ↔ x₁ < x₂ := by
  constructor
  · intro hlt
    rcases lt_trichotomy x₁ x₂ with h | rfl | h
    · exact h
    · exact absurd hlt (lexLt_irrefl _)
    · exfalso
      have hgt : LexLt (toSortedList (x₂ ::ₘ rest)) (toSortedList (x₁ ::ₘ rest)) := by
        apply (lexLt_iff_of_min_diff_gt (x := x₂) ?_ ?_).mpr
        · exact ⟨x₁, Multiset.mem_cons_self x₁ rest, h⟩
        · intro z hz
          have hz1 : z ≠ x₁ := ne_of_lt (lt_trans hz h)
          have hz2 : z ≠ x₂ := ne_of_lt hz
          simp [hz1, hz2]
        · have hne : x₂ ≠ x₁ := ne_of_lt h
          simp [hne]
      exact lexLt_asymm hlt hgt
  · intro hlt
    apply (lexLt_iff_of_min_diff_gt (x := x₁) ?_ ?_).mpr
    · exact ⟨x₂, Multiset.mem_cons_self x₂ rest, hlt⟩
    · intro z hz
      have hz1 : z ≠ x₁ := ne_of_lt hz
      have hz2 : z ≠ x₂ := ne_of_lt (lt_trans hz hlt)
      simp [hz1, hz2]
    · have hne : x₁ ≠ x₂ := ne_of_lt hlt
      simp [hne]

theorem listCmp_cons_toSortedList (rest : Multiset α) (x₁ x₂ : α) :
    listCmp (toSortedList (x₁ ::ₘ rest)) (toSortedList (x₂ ::ₘ rest)) = cmpOfLT x₁ x₂ := by
  rcases lt_trichotomy x₁ x₂ with h | rfl | h
  · rw [cmpOfLT_eq_lt.mpr h, listCmp_eq_lt_iff, cons_toSortedList_lt_iff]
    exact h
  · rw [cmpOfLT_self, listCmp_self]
  · rw [cmpOfLT_eq_gt.mpr h, listCmp_eq_gt_iff, cons_toSortedList_lt_iff]
    exact h

/-- Helper: finding the first element of a sorted list satisfying a predicate yields the minimum
element of that list satisfying the predicate. -/
theorem find_toSortedList_min {s : Multiset α} {p : α → Bool} {x : α}
    (hfind : (toSortedList s).find? p = some x) :
    x ∈ s ∧ p x = true ∧ ∀ z ∈ s, z < x → p z = false := by
  rw [List.find?_eq_some_iff_append] at hfind
  rcases hfind with ⟨hpx, before, after, hsplit, hbefore⟩
  have hx_mem : x ∈ s := by
    rw [← mem_toSortedList, hsplit]
    simp
  refine ⟨hx_mem, hpx, ?_⟩
  intro z hz hzx
  have hz_mem : z ∈ before ++ x :: after := by
    rw [← hsplit, mem_toSortedList]
    exact hz
  rcases List.mem_append.mp hz_mem with hz_bef | hz_rest
  · simpa using hbefore z hz_bef
  · exfalso
    have hpw := pairwise_toSortedList s
    rw [hsplit] at hpw
    have hpw_rest := (List.pairwise_append.mp hpw).2.1
    obtain ⟨hx_le, _⟩ := List.pairwise_cons.mp hpw_rest
    rcases List.mem_cons.mp hz_rest with rfl | hz_aft
    · exact lt_irrefl _ hzx
    · exact not_le_of_gt hzx (hx_le z hz_aft)

theorem find_toSortedList_none {s : Multiset α} {p : α → Bool}
    (hfind : (toSortedList s).find? p = none) :
    ∀ z ∈ s, p z = false := by
  intro z hz
  have hmem : z ∈ toSortedList s := mem_toSortedList.mpr hz
  simpa using List.find?_eq_none.mp hfind z hmem

/-- Computable local bag delta comparator: inspects only the delta footprint `T₁ + M₁ + T₂ + M₂`
and the upper-tail predicate on `S` and `Mᵢ`, without materializing or sorting `S - Tᵢ + Mᵢ`. -/
def bagDeltaCmp (S T₁ M₁ T₂ M₂ : Multiset α) : Ordering :=
  match (toSortedList (T₁ + M₁ + T₂ + M₂)).find?
      (fun x => M₁.count x + T₂.count x != M₂.count x + T₁.count x) with
  | none => .eq
  | some x =>
      if M₂.count x + T₁.count x < M₁.count x + T₂.count x then
        if (∃ y ∈ M₂.toFinset, x < y) ∨
            (∃ y ∈ S.toFinset, x < y ∧ T₂.count y < S.count y) then .lt else .gt
      else
        if (∀ y ∈ M₁.toFinset, y ≤ x) ∧
            (∀ y ∈ S.toFinset, x < y → S.count y ≤ T₁.count y) then .lt else .gt

/-- Soundness and completeness of `bagDeltaCmp` directly via `MultisetLexDelta`. -/
theorem bagDeltaCmp_eq_listCmp {S T₁ M₁ T₂ M₂ : Multiset α}
    (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) :
    bagDeltaCmp S T₁ M₁ T₂ M₂ =
      listCmp (toSortedList (S - T₁ + M₁)) (toSortedList (S - T₂ + M₂)) := by
  unfold bagDeltaCmp
  cases hfind : (toSortedList (T₁ + M₁ + T₂ + M₂)).find?
      (fun x => M₁.count x + T₂.count x != M₂.count x + T₁.count x) with
  | none =>
      have hall := find_toSortedList_none hfind
      have heq_step : S - T₁ + M₁ = S - T₂ + M₂ := by
        rw [step_eq_iff hT₁ hT₂, Multiset.ext]
        intro z
        rw [Multiset.count_add, Multiset.count_add]
        by_contra hne
        have hz_mem : z ∈ T₁ + M₁ + T₂ + M₂ := delta_count_ne_mem hne
        have hfalse := hall z hz_mem
        simp at hfalse
        exact hne hfalse
      rw [heq_step, listCmp_self]
  | some x =>
      obtain ⟨_, hpx, hmin_foot⟩ := find_toSortedList_min hfind
      have hne_x : M₁.count x + T₂.count x ≠ M₂.count x + T₁.count x := by
        simpa [bne_iff_ne] using hpx
      have hmin : ∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z := by
        rw [forall_lt_delta_iff]
        intro z hz hzx
        have hfalse := hmin_foot z hz hzx
        simpa [bne_iff_ne] using hfalse
      have hne_list : toSortedList (S - T₁ + M₁) ≠ toSortedList (S - T₂ + M₂) := by
        intro heq
        have hstep := toSortedList_injective heq
        have hcount := congrArg (fun m => Multiset.count x m) hstep
        exact hne_x ((step_count_eq_iff hT₁ hT₂ x).mp hcount)
      dsimp only
      split_ifs with hgt hcond1 hcond2
      · symm
        rw [listCmp_eq_lt_iff, delta_lexLt_iff_of_min_diff_gt hT₁ hT₂ hmin hgt,
          exists_gt_sub_iff]
        simpa only [Multiset.mem_toFinset] using hcond1
      · symm
        rw [listCmp_eq_gt_iff, lexLt_iff_not_lexLt_of_ne hne_list.symm,
          delta_lexLt_iff_of_min_diff_gt hT₁ hT₂ hmin hgt, exists_gt_sub_iff]
        simpa only [Multiset.mem_toFinset] using hcond1
      · have hlt : M₁.count x + T₂.count x < M₂.count x + T₁.count x :=
          (lt_or_gt_of_ne hne_x).resolve_right hgt
        symm
        rw [listCmp_eq_lt_iff, delta_lexLt_iff_of_min_diff_lt hT₁ hT₂ hmin hlt,
          forall_le_sub_iff]
        simpa only [Multiset.mem_toFinset] using hcond2
      · have hlt : M₁.count x + T₂.count x < M₂.count x + T₁.count x :=
          (lt_or_gt_of_ne hne_x).resolve_right hgt
        symm
        rw [listCmp_eq_gt_iff, lexLt_iff_not_lexLt_of_ne hne_list.symm,
          delta_lexLt_iff_of_min_diff_lt hT₁ hT₂ hmin hlt, forall_le_sub_iff]
        simpa only [Multiset.mem_toFinset] using hcond2

/-- Bridge theorem from `NormTerm.app` on canonical bags directly to `MultisetLexDelta.delta_lexLt_iff`. -/
theorem bag_delta_lt_iff {H : Type*} [LinearOrder H] (h : H)
    {S T₁ M₁ T₂ M₂ : Multiset (NormTerm H)} (hT₁ : T₁ ≤ S) (hT₂ : T₂ ≤ S) :
    NormTerm.app h (toSortedList (S - T₁ + M₁)) <
      NormTerm.app h (toSortedList (S - T₂ + M₂)) ↔
      ∃ x ∈ T₁ + M₁ + T₂ + M₂,
        (∀ z < x, M₁.count z + T₂.count z = M₂.count z + T₁.count z) ∧
        ((M₂.count x + T₁.count x < M₁.count x + T₂.count x ∧
            ((∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S - T₂, x < y))) ∨
         (M₁.count x + T₂.count x < M₂.count x + T₁.count x ∧
            (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S - T₁, y ≤ x))) := by
  rw [app_same_head_lt_iff]
  exact delta_lexLt_iff hT₁ hT₂

/-- Membership predicate for a set rewrite step `(S \ T) ∪ M`. -/
def inSetStep (S T M : Finset α) (x : α) : Prop :=
  (x ∈ S ∧ x ∉ T) ∨ x ∈ M

instance instDecidableInSetStep (S T M : Finset α) (x : α) : Decidable (inSetStep S T M x) := by
  unfold inSetStep
  infer_instance

theorem mem_setStep_iff (S T M : Finset α) (x : α) :
    x ∈ (S \ T) ∪ M ↔ inSetStep S T M x := by
  simp [inSetStep, Finset.mem_union, Finset.mem_sdiff]

theorem count_finset_val (s : Finset α) (x : α) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · simp [hx, Multiset.count_eq_one_of_mem s.nodup hx]
  · simp [hx]

/-- Single-element insertion into a canonical set is strictly monotone on elements outside `rest`. -/
theorem insert_toSortedList_lt_iff {rest : Finset α} {x₁ x₂ : α}
    (hx₁ : x₁ ∉ rest) (hx₂ : x₂ ∉ rest) :
    LexLt (toSortedList (insert x₁ rest).val) (toSortedList (insert x₂ rest).val) ↔ x₁ < x₂ := by
  have hval₁ : (insert x₁ rest).val = x₁ ::ₘ rest.val := Multiset.ndinsert_of_notMem hx₁
  have hval₂ : (insert x₂ rest).val = x₂ ::ₘ rest.val := Multiset.ndinsert_of_notMem hx₂
  rw [hval₁, hval₂]
  exact cons_toSortedList_lt_iff rest.val x₁ x₂

theorem listCmp_insert_toSortedList {rest : Finset α} {x₁ x₂ : α}
    (hx₁ : x₁ ∉ rest) (hx₂ : x₂ ∉ rest) :
    listCmp (toSortedList (insert x₁ rest).val) (toSortedList (insert x₂ rest).val) =
      cmpOfLT x₁ x₂ := by
  have hval₁ : (insert x₁ rest).val = x₁ ::ₘ rest.val := Multiset.ndinsert_of_notMem hx₁
  have hval₂ : (insert x₂ rest).val = x₂ ::ₘ rest.val := Multiset.ndinsert_of_notMem hx₂
  rw [hval₁, hval₂]
  exact listCmp_cons_toSortedList rest.val x₁ x₂

/-- Canonical set delta law: comparing `(S \ T₁) ∪ M₁` and `(S \ T₂) ∪ M₂` reduces to the minimum
differing element inside `T₁ ∪ M₁ ∪ T₂ ∪ M₂` and an upper-tail check on `S` and `Mᵢ`. -/
theorem set_delta_lt_iff (S T₁ M₁ T₂ M₂ : Finset α) :
    LexLt (toSortedList ((S \ T₁) ∪ M₁).val) (toSortedList ((S \ T₂) ∪ M₂).val) ↔
      ∃ x ∈ T₁ ∪ M₁ ∪ T₂ ∪ M₂,
        (∀ z < x, inSetStep S T₁ M₁ z ↔ inSetStep S T₂ M₂ z) ∧
        ((inSetStep S T₁ M₁ x ∧ ¬ inSetStep S T₂ M₂ x ∧
            ((∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S, x < y ∧ y ∉ T₂))) ∨
         (¬ inSetStep S T₁ M₁ x ∧ inSetStep S T₂ M₂ x ∧
            (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S, x < y → y ∈ T₁))) := by
  let S₁ := (S \ T₁) ∪ M₁
  let S₂ := (S \ T₂) ∪ M₂
  have hcount_eq : ∀ z, S₁.val.count z = S₂.val.count z ↔
      (inSetStep S T₁ M₁ z ↔ inSetStep S T₂ M₂ z) := by
    intro z
    rw [count_finset_val, count_finset_val, ← mem_setStep_iff S T₁ M₁ z, ← mem_setStep_iff S T₂ M₂ z]
    change (if z ∈ S₁ then 1 else 0) = (if z ∈ S₂ then 1 else 0) ↔ (z ∈ S₁ ↔ z ∈ S₂)
    by_cases hz1 : z ∈ S₁ <;> by_cases hz2 : z ∈ S₂ <;> simp [hz1, hz2]
  have hcount_gt : ∀ x, S₂.val.count x < S₁.val.count x ↔
      inSetStep S T₁ M₁ x ∧ ¬ inSetStep S T₂ M₂ x := by
    intro x
    rw [count_finset_val, count_finset_val, ← mem_setStep_iff S T₁ M₁ x, ← mem_setStep_iff S T₂ M₂ x]
    change (if x ∈ S₂ then 1 else 0) < (if x ∈ S₁ then 1 else 0) ↔ x ∈ S₁ ∧ x ∉ S₂
    by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂ <;> simp [hx1, hx2]
  have hcount_lt : ∀ x, S₁.val.count x < S₂.val.count x ↔
      ¬ inSetStep S T₁ M₁ x ∧ inSetStep S T₂ M₂ x := by
    intro x
    rw [count_finset_val, count_finset_val, ← mem_setStep_iff S T₁ M₁ x, ← mem_setStep_iff S T₂ M₂ x]
    change (if x ∈ S₁ then 1 else 0) < (if x ∈ S₂ then 1 else 0) ↔ x ∉ S₁ ∧ x ∈ S₂
    by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂ <;> simp [hx1, hx2]
  have hex_tail : ∀ x, (∃ y ∈ S₂.val, x < y) ↔ (∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S, x < y ∧ y ∉ T₂) := by
    intro x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hy' : inSetStep S T₂ M₂ y := (mem_setStep_iff S T₂ M₂ y).mp hy
      rcases hy' with ⟨hyS, hyT⟩ | hyM
      · exact Or.inr ⟨y, hyS, hxy, hyT⟩
      · exact Or.inl ⟨y, hyM, hxy⟩
    · rintro (⟨y, hyM, hxy⟩ | ⟨y, hyS, hxy, hyT⟩)
      · exact ⟨y, (mem_setStep_iff S T₂ M₂ y).mpr (Or.inr hyM), hxy⟩
      · exact ⟨y, (mem_setStep_iff S T₂ M₂ y).mpr (Or.inl ⟨hyS, hyT⟩), hxy⟩
  have hall_bound : ∀ x, (∀ y ∈ S₁.val, y ≤ x) ↔ (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S, x < y → y ∈ T₁) := by
    intro x
    constructor
    · intro hall
      refine ⟨fun y hyM => hall y ((mem_setStep_iff S T₁ M₁ y).mpr (Or.inr hyM)), ?_⟩
      intro y hyS hxy
      by_contra hyT
      exact not_le_of_gt hxy (hall y ((mem_setStep_iff S T₁ M₁ y).mpr (Or.inl ⟨hyS, hyT⟩)))
    · rintro ⟨hM, hS⟩ y hy
      rcases (mem_setStep_iff S T₁ M₁ y).mp hy with ⟨hyS, hyT⟩ | hyM
      · exact le_of_not_gt fun hxy => hyT (hS y hyS hxy)
      · exact hM y hyM
  rw [lexLt_iff_exists_min_diff S₁.val S₂.val]
  constructor
  · rintro ⟨x, hmin, hcase⟩
    have hx_diff : ¬ (inSetStep S T₁ M₁ x ↔ inSetStep S T₂ M₂ x) := by
      rcases hcase with ⟨hgt, _⟩ | ⟨hlt, _⟩
      · rcases (hcount_gt x).mp hgt with ⟨h1, h2⟩
        exact fun hiff => h2 (hiff.mp h1)
      · rcases (hcount_lt x).mp hlt with ⟨h1, h2⟩
        exact fun hiff => h1 (hiff.mpr h2)
    have hx_foot : x ∈ T₁ ∪ M₁ ∪ T₂ ∪ M₂ := by
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨⟨hT1, hM1⟩, hT2⟩, hM2⟩
      apply hx_diff
      simp [inSetStep, hT1, hM1, hT2, hM2]
    refine ⟨x, hx_foot, fun z hz => (hcount_eq z).mp (hmin z hz), ?_⟩
    rcases hcase with ⟨hgt, hex⟩ | ⟨hlt, hall⟩
    · rcases (hcount_gt x).mp hgt with ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2, (hex_tail x).mp hex⟩
    · rcases (hcount_lt x).mp hlt with ⟨h1, h2⟩
      exact Or.inr ⟨h1, h2, (hall_bound x).mp hall⟩
  · rintro ⟨x, _, hmin, hcase⟩
    refine ⟨x, fun z hz => (hcount_eq z).mpr (hmin z hz), ?_⟩
    rcases hcase with ⟨h1, h2, hex⟩ | ⟨h1, h2, hall⟩
    · exact Or.inl ⟨(hcount_gt x).mpr ⟨h1, h2⟩, (hex_tail x).mpr hex⟩
    · exact Or.inr ⟨(hcount_lt x).mpr ⟨h1, h2⟩, (hall_bound x).mpr hall⟩

/-- Computable local set delta comparator over `T₁ ∪ M₁ ∪ T₂ ∪ M₂` without building `(S \ Tᵢ) ∪ Mᵢ`. -/
def setDeltaCmp (S T₁ M₁ T₂ M₂ : Finset α) : Ordering :=
  match (toSortedList (T₁ ∪ M₁ ∪ T₂ ∪ M₂).val).find?
      (fun x => decide (inSetStep S T₁ M₁ x) != decide (inSetStep S T₂ M₂ x)) with
  | none => .eq
  | some x =>
      if inSetStep S T₁ M₁ x then
        if (∃ y ∈ M₂, x < y) ∨ (∃ y ∈ S, x < y ∧ y ∉ T₂) then .lt else .gt
      else
        if (∀ y ∈ M₁, y ≤ x) ∧ (∀ y ∈ S, x < y → y ∈ T₁) then .lt else .gt

theorem setDeltaCmp_eq_listCmp (S T₁ M₁ T₂ M₂ : Finset α) :
    setDeltaCmp S T₁ M₁ T₂ M₂ =
      listCmp (toSortedList ((S \ T₁) ∪ M₁).val) (toSortedList ((S \ T₂) ∪ M₂).val) := by
  unfold setDeltaCmp
  cases hfind : (toSortedList (T₁ ∪ M₁ ∪ T₂ ∪ M₂).val).find?
      (fun x => decide (inSetStep S T₁ M₁ x) != decide (inSetStep S T₂ M₂ x)) with
  | none =>
      have hall := find_toSortedList_none hfind
      have heq : (S \ T₁) ∪ M₁ = (S \ T₂) ∪ M₂ := by
        ext z
        rw [mem_setStep_iff, mem_setStep_iff]
        by_cases hz : z ∈ T₁ ∪ M₁ ∪ T₂ ∪ M₂
        · have hfalse := hall z hz
          simpa [bne_iff_ne] using hfalse
        · simp only [Finset.mem_union, not_or] at hz
          rcases hz with ⟨⟨⟨hT1, hM1⟩, hT2⟩, hM2⟩
          simp [inSetStep, hT1, hM1, hT2, hM2]
      rw [heq, listCmp_self]
  | some x =>
      obtain ⟨hx_mem, hpx, hmin_foot⟩ := find_toSortedList_min hfind
      have hx_ne : decide (inSetStep S T₁ M₁ x) ≠ decide (inSetStep S T₂ M₂ x) := by
        simpa [bne_iff_ne] using hpx
      have hmin : ∀ z < x, inSetStep S T₁ M₁ z ↔ inSetStep S T₂ M₂ z := by
        intro z hzx
        by_cases hz : z ∈ T₁ ∪ M₁ ∪ T₂ ∪ M₂
        · have hfalse := hmin_foot z hz hzx
          simpa [bne_iff_ne] using hfalse
        · simp only [Finset.mem_union, not_or] at hz
          rcases hz with ⟨⟨⟨hT1, hM1⟩, hT2⟩, hM2⟩
          simp [inSetStep, hT1, hM1, hT2, hM2]
      have hne_list : toSortedList ((S \ T₁) ∪ M₁).val ≠ toSortedList ((S \ T₂) ∪ M₂).val := by
        intro heq
        have hval := toSortedList_injective heq
        have hfin : (S \ T₁) ∪ M₁ = (S \ T₂) ∪ M₂ := Finset.ext fun z => by
          change z ∈ ((S \ T₁) ∪ M₁).val ↔ z ∈ ((S \ T₂) ∪ M₂).val
          rw [hval]
        have hx_iff : inSetStep S T₁ M₁ x ↔ inSetStep S T₂ M₂ x := by
          rw [← mem_setStep_iff, ← mem_setStep_iff, hfin]
        exact hx_ne (by simp [hx_iff])
      have hmin_count : ∀ z < x, ((S \ T₁) ∪ M₁).val.count z = ((S \ T₂) ∪ M₂).val.count z := by
        intro z hzx
        rw [count_finset_val, count_finset_val]
        have hiff : z ∈ (S \ T₁) ∪ M₁ ↔ z ∈ (S \ T₂) ∪ M₂ := by
          rw [mem_setStep_iff, mem_setStep_iff]; exact hmin z hzx
        by_cases hz : z ∈ (S \ T₁) ∪ M₁
        · have hz2 : z ∈ (S \ T₂) ∪ M₂ := hiff.mp hz
          simp [hz, hz2]
        · have hz2 : z ∉ (S \ T₂) ∪ M₂ := fun h => hz (hiff.mpr h)
          simp [hz, hz2]
      dsimp only
      split_ifs with hx1 hcond1 hcond2
      · have hx2 : ¬ inSetStep S T₂ M₂ x := by
          intro h2
          exact hx_ne (by rw [decide_eq_true hx1, decide_eq_true h2])
        symm
        rw [listCmp_eq_lt_iff, set_delta_lt_iff]
        exact ⟨x, hx_mem, hmin, Or.inl ⟨hx1, hx2, hcond1⟩⟩
      · have hx2 : ¬ inSetStep S T₂ M₂ x := by
          intro h2
          exact hx_ne (by rw [decide_eq_true hx1, decide_eq_true h2])
        have hgt : ((S \ T₂) ∪ M₂).val.count x < ((S \ T₁) ∪ M₁).val.count x := by
          rw [count_finset_val, count_finset_val]
          have hmem1 : x ∈ (S \ T₁) ∪ M₁ := (mem_setStep_iff S T₁ M₁ x).mpr hx1
          have hmem2 : x ∉ (S \ T₂) ∪ M₂ := fun h => hx2 ((mem_setStep_iff S T₂ M₂ x).mp h)
          simp [hmem1, hmem2]
        symm
        rw [listCmp_eq_gt_iff, lexLt_iff_not_lexLt_of_ne hne_list.symm,
          lexLt_iff_of_min_diff_gt hmin_count hgt]
        intro ⟨y, hy, hxy⟩
        have hy' := (mem_setStep_iff S T₂ M₂ y).mp hy
        rcases hy' with ⟨hyS, hyT⟩ | hyM
        · exact hcond1 (Or.inr ⟨y, hyS, hxy, hyT⟩)
        · exact hcond1 (Or.inl ⟨y, hyM, hxy⟩)
      · have hx2 : inSetStep S T₂ M₂ x := by
          by_contra h2
          exact hx_ne (by rw [decide_eq_false hx1, decide_eq_false h2])
        symm
        rw [listCmp_eq_lt_iff, set_delta_lt_iff]
        exact ⟨x, hx_mem, hmin, Or.inr ⟨hx1, hx2, hcond2⟩⟩
      · have hx2 : inSetStep S T₂ M₂ x := by
          by_contra h2
          exact hx_ne (by rw [decide_eq_false hx1, decide_eq_false h2])
        have hlt : ((S \ T₁) ∪ M₁).val.count x < ((S \ T₂) ∪ M₂).val.count x := by
          rw [count_finset_val, count_finset_val]
          have hmem1 : x ∉ (S \ T₁) ∪ M₁ := fun h => hx1 ((mem_setStep_iff S T₁ M₁ x).mp h)
          have hmem2 : x ∈ (S \ T₂) ∪ M₂ := (mem_setStep_iff S T₂ M₂ x).mpr hx2
          simp [hmem1, hmem2]
        symm
        rw [listCmp_eq_gt_iff, lexLt_iff_not_lexLt_of_ne hne_list.symm,
          lexLt_iff_of_min_diff_lt hmin_count hlt]
        intro hall
        apply hcond2
        refine ⟨fun y hyM => hall y ((mem_setStep_iff S T₁ M₁ y).mpr (Or.inr hyM)), ?_⟩
        intro y hyS hxy
        by_contra hyT
        exact not_le_of_gt hxy (hall y ((mem_setStep_iff S T₁ M₁ y).mpr (Or.inl ⟨hyS, hyT⟩)))

/-- Compare `l₁ ++ suf` and `l₂ ++ suf` without inspecting `suf` unless one edited window is a
proper prefix of the other. -/
def listCmpWithCommonSuffix : List α → List α → List α → Ordering
  | [], [], _ => .eq
  | [], b :: bs, suf => listCmp suf (b :: bs ++ suf)
  | a :: as, [], suf => listCmp (a :: as ++ suf) suf
  | a :: as, b :: bs, suf =>
      match cmpOfLT a b with
      | .eq => listCmpWithCommonSuffix as bs suf
      | o => o

theorem listCmpWithCommonSuffix_eq (l₁ l₂ suf : List α) :
    listCmpWithCommonSuffix l₁ l₂ suf = listCmp (l₁ ++ suf) (l₂ ++ suf) := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp [listCmpWithCommonSuffix, listCmp_self]
      | cons b bs => rfl
  | cons a as ih =>
      cases l₂ with
      | nil => rfl
      | cons b bs =>
          simp only [listCmpWithCommonSuffix, List.cons_append, listCmp]
          cases cmpOfLT a b
          · rfl
          · exact ih bs
          · rfl

/-- Local vector slice delta comparator: skips the untouched common prefix `xs.take (min i₁ i₂)`
and avoids inspecting `xs.drop (max (i₁ + len₁) (i₂ + len₂))` whenever the edited windows differ
or have equal content. -/
def vecDeltaCmp (xs : List α) (i₁ len₁ : ℕ) (repl₁ : List α) (i₂ len₂ : ℕ) (repl₂ : List α) :
    Ordering :=
  let p := min i₁ i₂
  let q := max (i₁ + len₁) (i₂ + len₂)
  let mid₁ := (xs.drop p).take (i₁ - p) ++ repl₁ ++ (xs.drop (i₁ + len₁)).take (q - (i₁ + len₁))
  let mid₂ := (xs.drop p).take (i₂ - p) ++ repl₂ ++ (xs.drop (i₂ + len₂)).take (q - (i₂ + len₂))
  listCmpWithCommonSuffix mid₁ mid₂ (xs.drop q)

theorem vecDeltaCmp_eq_listCmp (xs : List α) (i₁ len₁ : ℕ) (repl₁ : List α)
    (i₂ len₂ : ℕ) (repl₂ : List α) :
    vecDeltaCmp xs i₁ len₁ repl₁ i₂ len₂ repl₂ =
      listCmp (applyVecSlice xs i₁ len₁ repl₁) (applyVecSlice xs i₂ len₂ repl₂) := by
  unfold vecDeltaCmp
  dsimp only
  rw [listCmpWithCommonSuffix_eq]
  have h1 := applyVecSlice_decomp xs i₁ len₁ repl₁ (Nat.min_le_left i₁ i₂)
    (Nat.le_max_left (i₁ + len₁) (i₂ + len₂))
  have h2 := applyVecSlice_decomp xs i₂ len₂ repl₂ (Nat.min_le_right i₁ i₂)
    (Nat.le_max_right (i₁ + len₁) (i₂ + len₂))
  rw [h1, h2]
  simp only [List.append_assoc, listCmp_append_left]

/-- Flattening vector slice delta law: `LexLt` between two slice edits skips the untouched common
prefix `xs.take (min i₁ i₂)` and reduces to comparing the edited windows with common suffix
`xs.drop (max (i₁ + len₁) (i₂ + len₂))`. -/
theorem vec_delta_lt_iff (xs : List α) (i₁ len₁ : ℕ) (repl₁ : List α)
    (i₂ len₂ : ℕ) (repl₂ : List α) :
    LexLt (applyVecSlice xs i₁ len₁ repl₁) (applyVecSlice xs i₂ len₂ repl₂) ↔
      vecDeltaCmp xs i₁ len₁ repl₁ i₂ len₂ repl₂ = .lt := by
  rw [vecDeltaCmp_eq_listCmp, listCmp_eq_lt_iff]

end OrderPreservationAndDeltas

/-! ## Section 2: Normalization laws, Huet zippers, and spine-ascent lifting -/

section NormalizationLaws

/-- Structural collection kind for a carrier constructor. -/
inductive CollKind where
  | bag
  | set
  | vec
  deriving DecidableEq, Repr

/-- Specification of a normalized collection carrier (bag, set, or vector). -/
structure CarrierSpec (H : Type*) where
  head : H
  kind : CollKind
  flatten : Bool
  unit : Option (NormTerm H)
  deriving DecidableEq, Repr

/-- Structural normalization laws: a list of collection carriers and unary cancellation pairs
`(outer, inner)`. -/
structure NormLaws (H : Type*) where
  carriers : List (CarrierSpec H)
  cancels : List (H × H)
  deriving DecidableEq, Repr

/-- Lookup the carrier specification for constructor head `h`, if any. -/
def findCarrier {H : Type*} [DecidableEq H] (laws : NormLaws H) (h : H) :
    Option (CarrierSpec H) :=
  laws.carriers.find? (fun c => decide (c.head = h))

/-- Check whether `(outer, inner)` is a registered unary cancellation pair. -/
def isCancel {H : Type*} [DecidableEq H] (laws : NormLaws H) (outer inner : H) : Bool :=
  laws.cancels.any (fun p => decide (p.1 = outer ∧ p.2 = inner))

/-- One-level opening of a member inside carrier `spec`: drops `spec.unit` and splices nested
applications of `spec.head` when `spec.flatten = true`. -/
def openMembers {H : Type*} [DecidableEq H] (spec : CarrierSpec H) (t : NormTerm H) :
    List (NormTerm H) :=
  if spec.unit = some t then
    []
  else if spec.flatten then
    match t with
    | .app h' cs => if h' = spec.head then cs else [t]
    | _ => [t]
  else
    [t]

/-- Canonicalize raw argument list of carrier `spec` by opening, sorting (for bags),
deduplicating+sorting (for sets), or preserving order (for vectors). -/
def canonicalizeMembers {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (raw : List (NormTerm H)) : List (NormTerm H) :=
  let opened := raw.flatMap (openMembers spec)
  match spec.kind with
  | .bag => toSortedList (opened : Multiset (NormTerm H))
  | .set => toSortedList opened.toFinset.val
  | .vec => opened

/-- Whether a canonicalized carrier member list collapses (to `unit` on empty or unwraps on
singleton when `spec.flatten = true`) instead of forming `.app spec.head items`. -/
def collapses {H : Type*} (spec : CarrierSpec H) (items : List (NormTerm H)) : Bool :=
  match items with
  | [] => spec.unit.isSome
  | [_] => spec.flatten
  | _ => false

/-- Assemble a carrier term from its canonicalized member list. -/
def wrapCarrier {H : Type*} (spec : CarrierSpec H) (items : List (NormTerm H)) : NormTerm H :=
  match items with
  | [] =>
      match spec.unit with
      | some u => u
      | none => .app spec.head []
  | [x] => if spec.flatten then x else .app spec.head [x]
  | _ => .app spec.head items

/-- Single-step constructor normalization under `laws`. -/
def normApp {H : Type*} [LinearOrder H] (laws : NormLaws H) (h : H) (args : List (NormTerm H)) :
    NormTerm H :=
  match findCarrier laws h with
  | some spec => wrapCarrier spec (canonicalizeMembers spec args)
  | none =>
      match args with
      | [.app inner [x]] => if isCancel laws h inner then x else .app h args
      | _ => .app h args

/-- Well-formedness and disjointness (`Apart`) conditions on normalization laws:
distinct carrier heads, carrier heads disjoint from cancellation heads, and leaf/nullary units
whose head is not a carrier. -/
structure ValidLaws {H : Type*} [LinearOrder H] (laws : NormLaws H) : Prop where
  carriers_nodup : (laws.carriers.map CarrierSpec.head).Nodup
  cancel_outer_not_carrier : ∀ p ∈ laws.cancels, findCarrier laws p.1 = none
  cancel_inner_not_carrier : ∀ p ∈ laws.cancels, findCarrier laws p.2 = none
  unit_atomic : ∀ spec ∈ laws.carriers, ∀ u, spec.unit = some u →
    (∀ b, u ≠ .lam b) ∧ (∀ h args, u = .app h args → args = [] ∧ findCarrier laws h = none)

mutual
  /-- Structural weight of a canonical term (strictly larger than any proper subterm). -/
  def termWeight {H : Type*} : NormTerm H → ℕ
    | .atom _ => 1
    | .bvar _ => 1
    | .lam b => 1 + termWeight b
    | .app _ args => 1 + listTermWeight args

  /-- Total structural weight of a list of terms. -/
  def listTermWeight {H : Type*} : List (NormTerm H) → ℕ
    | [] => 0
    | t :: ts => termWeight t + listTermWeight ts
end

theorem termWeight_lt_listTermWeight_add {H : Type*} {x : NormTerm H} {xs : List (NormTerm H)}
    (hx : x ∈ xs) : termWeight x ≤ listTermWeight xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      simp only [listTermWeight]
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have := ih hmem; omega

theorem termWeight_lt_app {H : Type*} (h : H) {x : NormTerm H} {xs : List (NormTerm H)}
    (hx : x ∈ xs) : termWeight x < termWeight (.app h xs) := by
  have := termWeight_lt_listTermWeight_add hx
  simp only [termWeight]
  omega

theorem openMembers_weight_le {H : Type*} [DecidableEq H] (spec : CarrierSpec H)
    {t c : NormTerm H} (hc : c ∈ openMembers spec t) : termWeight c ≤ termWeight t := by
  unfold openMembers at hc
  split_ifs at hc with h1 h2
  · cases hc
  · cases t with
    | app h' cs =>
        dsimp only at hc
        split_ifs at hc with h3
        · exact Nat.le_of_lt (termWeight_lt_app h' hc)
        · simp only [List.mem_singleton] at hc; subst hc; exact le_rfl
    | atom _ | bvar _ | lam _ =>
        simp only [List.mem_singleton] at hc; subst hc; exact le_rfl
  · simp only [List.mem_singleton] at hc; subst hc; exact le_rfl

theorem openMembers_app_weight_lt {H : Type*} [DecidableEq H] (spec : CarrierSpec H)
    {cs : List (NormTerm H)} {c : NormTerm H} (hflat : spec.flatten = true)
    (hc : c ∈ openMembers spec (.app spec.head cs)) :
    termWeight c < termWeight (.app spec.head cs) := by
  unfold openMembers at hc
  split_ifs at hc with h1
  · cases hc
  · simp only [↓reduceIte] at hc
    exact termWeight_lt_app spec.head hc

theorem findCarrier_mem_and_head {H : Type*} [DecidableEq H] {laws : NormLaws H} {h : H}
    {spec : CarrierSpec H} (hfind : findCarrier laws h = some spec) :
    spec ∈ laws.carriers ∧ spec.head = h := by
  unfold findCarrier at hfind
  exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩

theorem findCarrier_of_mem {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers) :
    findCarrier laws spec.head = some spec := by
  unfold findCarrier
  cases hf : laws.carriers.find? (fun c => decide (c.head = spec.head)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf spec hmem
      simp at hnone
  | some spec' =>
      have hmem' := List.mem_of_find?_eq_some hf
      have hhead : spec'.head = spec.head := by simpa using List.find?_some hf
      have heq : spec' = spec := by
        have hnodup := hLaws.carriers_nodup
        clear hf
        generalize laws.carriers = cs at hnodup hmem hmem'
        induction cs with
        | nil => cases hmem
        | cons c cs ih =>
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
            rcases List.mem_cons.mp hmem with rfl | hmem_cs <;>
            rcases List.mem_cons.mp hmem' with rfl | hmem'_cs
            · rfl
            · exact absurd ⟨spec', hmem'_cs, hhead⟩ hnodup.1
            · exact absurd ⟨spec, hmem_cs, hhead.symm⟩ hnodup.1
            · exact ih hnodup.2 hmem_cs hmem'_cs
      subst heq
      rfl

theorem mem_canonicalizeMembers_iff {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (raw : List (NormTerm H)) (x : NormTerm H) :
    x ∈ canonicalizeMembers spec raw ↔ x ∈ raw.flatMap (openMembers spec) := by
  unfold canonicalizeMembers
  cases spec.kind <;> simp

theorem isCancel_false_of_carrier_inner {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) (outer : H) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers) :
    isCancel laws outer spec.head = false := by
  unfold isCancel
  rw [List.any_eq_false]
  intro p hp
  simp only [decide_eq_true_eq]
  rintro ⟨_, hinner⟩
  have hnone := hLaws.cancel_inner_not_carrier p hp
  rw [hinner, findCarrier_of_mem hLaws hmem] at hnone
  cases hnone

theorem wrapCarrier_of_not_collapses {H : Type*} {spec : CarrierSpec H} {items : List (NormTerm H)}
    (hnc : collapses spec items = false) :
    wrapCarrier spec items = .app spec.head items := by
  cases items with
  | nil =>
      simp only [collapses, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnc
      simp [wrapCarrier, hnc]
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [collapses] at hnc
          simp [wrapCarrier, hnc]
      | cons y ys =>
          rfl

theorem wrapCarrier_eq_app_head_imp_not_collapses {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers)
    {raw : List (NormTerm H)}
    (heq : wrapCarrier spec (canonicalizeMembers spec raw) = .app spec.head raw) :
    collapses spec (canonicalizeMembers spec raw) = false ∧
      canonicalizeMembers spec raw = raw := by
  have hnc : collapses spec (canonicalizeMembers spec raw) = false := by
    cases hitems : canonicalizeMembers spec raw with
    | nil =>
        rw [hitems] at heq
        simp only [collapses]
        cases hu : spec.unit with
        | none => rfl
        | some u =>
            rw [wrapCarrier, hu] at heq
            have hfc := (hLaws.unit_atomic spec hmem u hu).2 spec.head raw heq
            rw [findCarrier_of_mem hLaws hmem] at hfc
            cases hfc.2
    | cons x xs =>
        cases xs with
        | nil =>
            rw [hitems] at heq
            simp only [collapses]
            cases hfl : spec.flatten with
            | false => rfl
            | true =>
                exfalso
                simp only [wrapCarrier, hfl, ↓reduceIte] at heq
                have hx_mem : x ∈ canonicalizeMembers spec raw := by rw [hitems]; simp
                have hx_open : x ∈ raw.flatMap (openMembers spec) :=
                  (mem_canonicalizeMembers_iff spec raw x).mp hx_mem
                rcases List.mem_flatMap.mp hx_open with ⟨a, ha_raw, hx_a⟩
                have hw1 : termWeight x ≤ termWeight a := openMembers_weight_le spec hx_a
                have hw2 : termWeight a < termWeight (.app spec.head raw) :=
                  termWeight_lt_app spec.head ha_raw
                rw [heq] at hw1
                omega
        | cons _ _ => rfl
  refine ⟨hnc, ?_⟩
  rw [wrapCarrier_of_not_collapses hnc] at heq
  exact (NormTerm.app.inj heq).2

mutual
  /-- A term is canonical under `laws` iff every subterm is canonical and every application is a
  fixed point of `normApp`. -/
  def IsCanonical {H : Type*} [LinearOrder H] (laws : NormLaws H) : NormTerm H → Prop
    | .atom _ => True
    | .bvar _ => True
    | .lam body => IsCanonical laws body
    | .app h args => IsCanonicalList laws args ∧ normApp laws h args = .app h args

  /-- Pointwise canonicality of a list of terms. -/
  def IsCanonicalList {H : Type*} [LinearOrder H] (laws : NormLaws H) : List (NormTerm H) → Prop
    | [] => True
    | t :: ts => IsCanonical laws t ∧ IsCanonicalList laws ts
end

theorem isCanonicalList_iff {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {xs : List (NormTerm H)} :
    IsCanonicalList laws xs ↔ ∀ x ∈ xs, IsCanonical laws x := by
  induction xs with
  | nil => simp [IsCanonicalList]
  | cons a xs ih =>
      simp only [IsCanonicalList, ih, List.mem_cons, forall_eq_or_imp]

theorem isCanonical_unit {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers)
    {u : NormTerm H} (hu : spec.unit = some u) :
    IsCanonical laws u := by
  cases u with
  | atom _ => trivial
  | bvar _ => trivial
  | lam b => exact absurd rfl ((hLaws.unit_atomic spec hmem (.lam b) hu).1 b)
  | app h args =>
      obtain ⟨rfl, hfc⟩ := (hLaws.unit_atomic spec hmem (.app h args) hu).2 h args rfl
      refine ⟨trivial, ?_⟩
      simp [normApp, hfc]

theorem exists_max_weight {H : Type*} {xs : List (NormTerm H)} (hne : xs ≠ []) :
    ∃ m ∈ xs, ∀ b ∈ xs, termWeight b ≤ termWeight m := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self, fun b hb => by simp at hb; subst hb; exact le_rfl⟩
      | cons y ys =>
          obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil y ys)
          by_cases hxm : termWeight x ≤ termWeight m
          · refine ⟨m, List.mem_cons_of_mem x hm, fun b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hxm
            · exact hmax b hb'
          · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact le_rfl
            · have := hmax b hb'; omega

/-- Every member of a canonical carrier application satisfies `openMembers spec a = [a]`. -/
theorem canonical_carrier_openMembers {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers)
    {args : List (NormTerm H)} (hcan : IsCanonical laws (.app spec.head args)) :
    ∀ a ∈ args, openMembers spec a = [a] := by
  have hnorm : normApp laws spec.head args = .app spec.head args := hcan.2
  simp only [normApp, findCarrier_of_mem hLaws hmem] at hnorm
  have hcm : canonicalizeMembers spec args = args :=
    (wrapCarrier_eq_app_head_imp_not_collapses hLaws hmem hnorm).2
  have hno_flat : spec.flatten = true → ∀ a ∈ args, ∀ cs, a ≠ .app spec.head cs := by
    intro hflat
    by_contra hex
    push Not at hex
    rcases hex with ⟨a₀, ha₀_mem, cs₀, rfl⟩
    let bad := args.filter (fun t => match t with | .app h' _ => decide (h' = spec.head) | _ => false)
    have hbad_ne : bad ≠ [] := by
      intro hempty
      have hmem_bad : NormTerm.app spec.head cs₀ ∈ bad :=
        List.mem_filter.mpr ⟨ha₀_mem, by simp⟩
      rw [hempty] at hmem_bad
      cases hmem_bad
    obtain ⟨m, hm_bad, hm_max⟩ := exists_max_weight hbad_ne
    have hm_args : m ∈ args := (List.mem_filter.mp hm_bad).1
    have hm_is : ∃ cs, m = .app spec.head cs := by
      have hp := (List.mem_filter.mp hm_bad).2
      cases m with
      | app h' cs =>
          simp only [decide_eq_true_eq] at hp
          exact ⟨cs, by subst hp; rfl⟩
      | atom _ | bvar _ | lam _ => simp at hp
    rcases hm_is with ⟨cs, rfl⟩
    have hm_in_cm : NormTerm.app spec.head cs ∈ canonicalizeMembers spec args := by
      rw [hcm]; exact hm_args
    have hm_in_open : NormTerm.app spec.head cs ∈ args.flatMap (openMembers spec) :=
      (mem_canonicalizeMembers_iff spec args _).mp hm_in_cm
    rcases List.mem_flatMap.mp hm_in_open with ⟨b, hb_args, hm_b⟩
    unfold openMembers at hm_b
    split_ifs at hm_b with hu
    · cases hm_b
    · cases b with
      | app h' cs' =>
          dsimp only at hm_b
          split_ifs at hm_b with hh'
          · subst hh'
            have hb_bad : NormTerm.app spec.head cs' ∈ bad :=
              List.mem_filter.mpr ⟨hb_args, by simp⟩
            have hle := hm_max _ hb_bad
            have hlt := termWeight_lt_app spec.head hm_b
            omega
          · simp only [List.mem_singleton] at hm_b
            exact hh' (NormTerm.app.inj hm_b).1.symm
      | atom _ | bvar _ | lam _ =>
          simp only [List.mem_singleton] at hm_b
          cases hm_b
  intro a ha
  unfold openMembers
  have hnot_unit : spec.unit ≠ some a := by
    intro hu
    have ha_cm : a ∈ canonicalizeMembers spec args := by rw [hcm]; exact ha
    have ha_open : a ∈ args.flatMap (openMembers spec) :=
      (mem_canonicalizeMembers_iff spec args a).mp ha_cm
    rcases List.mem_flatMap.mp ha_open with ⟨b, hb_args, ha_b⟩
    unfold openMembers at ha_b
    split_ifs at ha_b with hbu hflat
    · cases ha_b
    · cases b with
      | app h' cs =>
          dsimp only at ha_b
          split_ifs at ha_b with hh'
          · subst hh'
            exact hno_flat hflat (.app spec.head cs) hb_args cs rfl
          · simp only [List.mem_singleton] at ha_b
            subst ha_b
            exact hbu hu
      | atom _ | bvar _ | lam _ =>
          simp only [List.mem_singleton] at ha_b
          subst ha_b
          exact hbu hu
    · simp only [List.mem_singleton] at ha_b
      subst ha_b
      exact hbu hu
  simp only [hnot_unit, ↓reduceIte]
  cases hfl : spec.flatten with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      cases a with
      | app h' cs =>
          dsimp only
          have hne : h' ≠ spec.head := by
            intro heq
            subst heq
            exact hno_flat hfl (.app spec.head cs) ha cs rfl
          simp [hne]
      | atom _ | bvar _ | lam _ => rfl

theorem openMembers_idempotent_of_canonical {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec : CarrierSpec H} (hmem : spec ∈ laws.carriers)
    {t c : NormTerm H} (hcan : IsCanonical laws t) (hc : c ∈ openMembers spec t) :
    IsCanonical laws c ∧ openMembers spec c = [c] := by
  unfold openMembers at hc
  split_ifs at hc with hu hfl
  · cases hc
  · cases t with
    | app h' cs =>
        dsimp only at hc
        split_ifs at hc with hh'
        · subst hh'
          exact ⟨isCanonicalList_iff.mp hcan.1 c hc,
            canonical_carrier_openMembers hLaws hmem hcan c hc⟩
        · simp only [List.mem_singleton] at hc
          subst hc
          refine ⟨hcan, ?_⟩
          unfold openMembers
          simp [hu, hfl, hh']
    | atom _ | bvar _ | lam _ =>
        simp only [List.mem_singleton] at hc
        subst hc
        refine ⟨hcan, ?_⟩
        unfold openMembers
        simp [hu, hfl]
  · simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨hcan, ?_⟩
    unfold openMembers
    simp [hu, hfl]

theorem flatMap_openMembers_eq_self {H : Type*} [DecidableEq H] (spec : CarrierSpec H)
    {xs : List (NormTerm H)} (h : ∀ a ∈ xs, openMembers spec a = [a]) :
    xs.flatMap (openMembers spec) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons, h a List.mem_cons_self, List.singleton_append]
      exact congrArg (a :: ·) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Open every term in a multiset under carrier `spec`. -/
def openMultiset {H : Type*} [LinearOrder H] (spec : CarrierSpec H) (M : Multiset (NormTerm H)) :
    Multiset (NormTerm H) :=
  ((toSortedList M).flatMap (openMembers spec) : List (NormTerm H))

/-- Open every term in a finset under carrier `spec`. -/
def openFinset {H : Type*} [LinearOrder H] (spec : CarrierSpec H) (M : Finset (NormTerm H)) :
    Finset (NormTerm H) :=
  ((toSortedList M.val).flatMap (openMembers spec)).toFinset

theorem mem_openMultiset {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (M : Multiset (NormTerm H)) (c : NormTerm H) :
    c ∈ openMultiset spec M ↔ ∃ t ∈ M, c ∈ openMembers spec t := by
  simp [openMultiset]

theorem mem_openFinset {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (M : Finset (NormTerm H)) (c : NormTerm H) :
    c ∈ openFinset spec M ↔ ∃ t ∈ M, c ∈ openMembers spec t := by
  simp [openFinset]

theorem openMultiset_eq_self {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    {M : Multiset (NormTerm H)} (h : ∀ a ∈ M, openMembers spec a = [a]) :
    openMultiset spec M = M := by
  rw [openMultiset, flatMap_openMembers_eq_self spec (fun a ha => h a (mem_toSortedList.mp ha)),
    coe_toSortedList]

theorem flatMap_coe_eq_openMultiset {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (l : List (NormTerm H)) :
    ((l.flatMap (openMembers spec) : List (NormTerm H)) : Multiset (NormTerm H)) =
      openMultiset spec (l : Multiset (NormTerm H)) := by
  have hp : l.Perm (toSortedList (l : Multiset (NormTerm H))) :=
    Multiset.coe_eq_coe.mp (coe_toSortedList (l : Multiset (NormTerm H))).symm
  exact Multiset.coe_eq_coe.mpr (hp.flatMap (fun _ _ => List.Perm.refl _))

theorem openMultiset_add {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (A B : Multiset (NormTerm H)) :
    openMultiset spec (A + B) = openMultiset spec A + openMultiset spec B := by
  have hp : (toSortedList (A + B)).Perm (toSortedList A ++ toSortedList B) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, coe_toSortedList, coe_toSortedList,
      coe_toSortedList]
  have hfm := Multiset.coe_eq_coe.mpr (hp.flatMap (f := openMembers spec) (fun _ _ => List.Perm.refl _))
  simpa [openMultiset, List.flatMap_append] using hfm

theorem openMultiset_cons {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (t : NormTerm H) (rest : Multiset (NormTerm H)) :
    openMultiset spec (t ::ₘ rest) =
      (openMembers spec t : Multiset (NormTerm H)) + openMultiset spec rest := by
  have h : t ::ₘ rest = ({t} : Multiset (NormTerm H)) + rest := rfl
  rw [h, openMultiset_add]
  congr 1
  have h1 : toSortedList ({t} : Multiset (NormTerm H)) = [t] :=
    toSortedList_eq_of_coe rfl (by simp)
  simp [openMultiset, h1]

theorem canonicalizeMembers_bag_step {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .bag) {B T M : Multiset (NormTerm H)}
    (hB : ∀ a ∈ B, openMembers spec a = [a]) :
    canonicalizeMembers spec (toSortedList (B - T + M)) =
      toSortedList (B - T + openMultiset spec M) := by
  unfold canonicalizeMembers
  rw [hkind]
  dsimp only
  congr 1
  rw [flatMap_coe_eq_openMultiset, coe_toSortedList, openMultiset_add]
  have hBT : openMultiset spec (B - T) = B - T :=
    openMultiset_eq_self spec (fun a ha => hB a (Multiset.mem_of_le (Multiset.sub_le_self B T) ha))
  rw [hBT]

theorem canonicalizeMembers_bag_cons {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .bag) {rest : Multiset (NormTerm H)}
    (hrest : ∀ a ∈ rest, openMembers spec a = [a]) (t : NormTerm H) :
    canonicalizeMembers spec (t :: toSortedList rest) =
      toSortedList (rest + (openMembers spec t : Multiset (NormTerm H))) := by
  unfold canonicalizeMembers
  rw [hkind]
  dsimp only
  congr 1
  rw [List.flatMap_cons, flatMap_openMembers_eq_self spec (fun a ha => hrest a (mem_toSortedList.mp ha)),
    ← Multiset.coe_add, coe_toSortedList, add_comm]

theorem canonicalizeMembers_set_step {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .set) {S T M : Finset (NormTerm H)}
    (hS : ∀ a ∈ S, openMembers spec a = [a]) :
    canonicalizeMembers spec (toSortedList ((S \ T) ∪ M).val) =
      toSortedList ((S \ T) ∪ openFinset spec M).val := by
  unfold canonicalizeMembers
  rw [hkind]
  dsimp only
  have hfin : ((toSortedList ((S \ T) ∪ M).val).flatMap (openMembers spec)).toFinset =
      (S \ T) ∪ openFinset spec M := by
    ext y
    simp only [List.mem_toFinset, List.mem_flatMap, mem_toSortedList, Finset.mem_val,
      Finset.mem_union, mem_openFinset]
    constructor
    · rintro ⟨x, hxST | hxM, hy⟩
      · left
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hxST).1
        rw [hS x hxS, List.mem_singleton] at hy
        subst hy
        exact hxST
      · right
        exact ⟨x, hxM, hy⟩
    · rintro (hyST | ⟨x, hxM, hy⟩)
      · refine ⟨y, Or.inl hyST, ?_⟩
        rw [hS y (Finset.mem_sdiff.mp hyST).1]
        exact List.mem_singleton_self y
      · exact ⟨x, Or.inr hxM, hy⟩
  rw [hfin]

theorem canonicalizeMembers_set_cons {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .set) {rest : Finset (NormTerm H)}
    (hrest : ∀ a ∈ rest, openMembers spec a = [a]) (t : NormTerm H) :
    canonicalizeMembers spec (t :: toSortedList rest.val) =
      toSortedList (rest ∪ (openMembers spec t).toFinset).val := by
  unfold canonicalizeMembers
  rw [hkind]
  dsimp only
  have hfin : ((t :: toSortedList rest.val).flatMap (openMembers spec)).toFinset =
      rest ∪ (openMembers spec t).toFinset := by
    ext y
    simp only [List.flatMap_cons, List.mem_toFinset, List.mem_append, List.mem_flatMap,
      mem_toSortedList, Finset.mem_val, Finset.mem_union]
    constructor
    · rintro (hy | ⟨x, hx, hy⟩)
      · exact Or.inr hy
      · left
        rw [hrest x hx, List.mem_singleton] at hy
        subst hy
        exact hx
    · rintro (hy | hy)
      · right
        refine ⟨y, hy, ?_⟩
        rw [hrest y hy]
        exact List.mem_singleton_self y
      · exact Or.inl hy
  rw [hfin]

theorem canonicalizeMembers_vec_step {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .vec) {xs repl : List (NormTerm H)} (i len : ℕ)
    (hxs : ∀ a ∈ xs, openMembers spec a = [a]) :
    canonicalizeMembers spec (applyVecSlice xs i len repl) =
      applyVecSlice xs i len (repl.flatMap (openMembers spec)) := by
  unfold canonicalizeMembers applyVecSlice
  rw [hkind]
  dsimp only
  rw [List.flatMap_append, List.flatMap_append,
    flatMap_openMembers_eq_self spec (fun a ha => hxs a (List.mem_of_mem_take ha)),
    flatMap_openMembers_eq_self spec (fun a ha => hxs a (List.mem_of_mem_drop ha))]

theorem canonicalizeMembers_vec_frame {H : Type*} [LinearOrder H] (spec : CarrierSpec H)
    (hkind : spec.kind = .vec) {l r : List (NormTerm H)}
    (hl : ∀ a ∈ l, openMembers spec a = [a]) (hr : ∀ a ∈ r, openMembers spec a = [a])
    (t : NormTerm H) :
    canonicalizeMembers spec (l ++ [t] ++ r) = l ++ openMembers spec t ++ r := by
  unfold canonicalizeMembers
  rw [hkind]
  dsimp only
  rw [List.flatMap_append, List.flatMap_append,
    flatMap_openMembers_eq_self spec hl,
    flatMap_openMembers_eq_self spec hr,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

end NormalizationLaws

section ZippersAndLifting

/-- One-hole Huet zipper frame for rigid constructors, binders, and collection carriers. -/
inductive Frame (H : Type*) where
  | lamF : Frame H
  | rigidF (head : H) (left right : List (NormTerm H)) : Frame H
  | bagF (spec : CarrierSpec H) (rest : Multiset (NormTerm H)) : Frame H
  | setF (spec : CarrierSpec H) (rest : Finset (NormTerm H)) : Frame H
  | vecF (spec : CarrierSpec H) (left right : List (NormTerm H)) : Frame H
  deriving DecidableEq

/-- Innermost-first Huet zipper (head is the immediate parent frame of the hole). -/
abbrev Zipper (H : Type*) := List (Frame H)

/-- Whether a frame is a canonical set frame (where deep rewrites can trigger duplicate
absorption into `rest`). -/
def Frame.isSetF {H : Type*} : Frame H → Bool
  | .setF _ _ => true
  | _ => false

/-- Syntactic (non-normalizing) single-frame plug. -/
def rawFrame {H : Type*} [LinearOrder H] : Frame H → NormTerm H → NormTerm H
  | .lamF, t => .lam t
  | .rigidF h l r, t => .app h (l ++ [t] ++ r)
  | .bagF spec rest, t => .app spec.head (toSortedList (t ::ₘ rest))
  | .setF spec rest, t => .app spec.head (toSortedList (insert t rest).val)
  | .vecF spec l r, t => .app spec.head (l ++ [t] ++ r)

/-- Normalizing single-frame plug applying `normApp` at the frame constructor. -/
def normFrame {H : Type*} [LinearOrder H] (laws : NormLaws H) : Frame H → NormTerm H → NormTerm H
  | .lamF, t => .lam t
  | .rigidF h l r, t => normApp laws h (l ++ [t] ++ r)
  | .bagF spec rest, t => normApp laws spec.head (t :: toSortedList rest)
  | .setF spec rest, t => normApp laws spec.head (t :: toSortedList rest.val)
  | .vecF spec l r, t => normApp laws spec.head (l ++ [t] ++ r)

/-- Syntactic plugging up an innermost-first zipper. -/
def rawPlug {H : Type*} [LinearOrder H] : Zipper H → NormTerm H → NormTerm H
  | [], t => t
  | f :: z, t => rawPlug z (rawFrame f t)

/-- Normalizing plugging up an innermost-first zipper, normalizing at every ancestor frame. -/
def normPlug {H : Type*} [LinearOrder H] (laws : NormLaws H) : Zipper H → NormTerm H → NormTerm H
  | [], t => t
  | f :: z, t => normPlug laws z (normFrame laws f t)

/-- Outermost-first syntactic plugging along a root-to-hole path `p = z.reverse`. -/
def plugPath {H : Type*} [LinearOrder H] : List (Frame H) → NormTerm H → NormTerm H
  | [], t => t
  | f :: p, t => rawFrame f (plugPath p t)

theorem rawPlug_append {H : Type*} [LinearOrder H] (z₁ z₂ : Zipper H) (t : NormTerm H) :
    rawPlug (z₁ ++ z₂) t = rawPlug z₂ (rawPlug z₁ t) := by
  induction z₁ generalizing t with
  | nil => rfl
  | cons f z₁ ih => exact ih (rawFrame f t)

theorem normPlug_append {H : Type*} [LinearOrder H] (laws : NormLaws H)
    (z₁ z₂ : Zipper H) (t : NormTerm H) :
    normPlug laws (z₁ ++ z₂) t = normPlug laws z₂ (normPlug laws z₁ t) := by
  induction z₁ generalizing t with
  | nil => rfl
  | cons f z₁ ih => exact ih (normFrame laws f t)

theorem plugPath_append {H : Type*} [LinearOrder H] (p₁ p₂ : List (Frame H)) (t : NormTerm H) :
    plugPath (p₁ ++ p₂) t = plugPath p₁ (plugPath p₂ t) := by
  induction p₁ with
  | nil => rfl
  | cons f p₁ ih => exact congrArg (rawFrame f) ih

theorem rawPlug_eq_plugPath_reverse {H : Type*} [LinearOrder H] (z : Zipper H) (t : NormTerm H) :
    rawPlug z t = plugPath z.reverse t := by
  induction z generalizing t with
  | nil => rfl
  | cons f z ih =>
      simp only [rawPlug, List.reverse_cons, plugPath_append, plugPath]
      exact ih (rawFrame f t)

theorem plugPath_eq_rawPlug_reverse {H : Type*} [LinearOrder H] (p : List (Frame H))
    (t : NormTerm H) :
    plugPath p t = rawPlug p.reverse t := by
  rw [rawPlug_eq_plugPath_reverse, List.reverse_reverse]

/-- Structural trigger predicate for a carrier: unit absorption or flattening of same head. -/
def triggersCarrier {H : Type*} [DecidableEq H] (spec : CarrierSpec H) (t : NormTerm H) : Bool :=
  decide (spec.unit = some t) ||
    (spec.flatten && match t with | .app h' _ => decide (h' = spec.head) | _ => false)

theorem openMembers_eq_singleton_iff {H : Type*} [DecidableEq H] (spec : CarrierSpec H)
    (t : NormTerm H) :
    triggersCarrier spec t = false → openMembers spec t = [t] := by
  intro ht
  unfold triggersCarrier at ht
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at ht
  unfold openMembers
  simp only [ht.1, ↓reduceIte]
  cases hfl : spec.flatten with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      rcases ht.2 with hfl' | hm
      · rw [hfl] at hfl'; cases hfl'
      · cases t with
        | app h' cs =>
            simp only [decide_eq_false_iff_not] at hm
            simp [hm]
        | atom _ | bvar _ | lam _ => rfl

/-- Exact boundary trigger predicate for a zipper frame `f` receiving replacement `t`. -/
def triggersFrame {H : Type*} [LinearOrder H] (laws : NormLaws H) (f : Frame H)
    (t : NormTerm H) : Bool :=
  match f with
  | .lamF => false
  | .rigidF h l r =>
      l.isEmpty && r.isEmpty &&
        match t with
        | .app inner [_] => isCancel laws h inner
        | _ => false
  | .bagF spec _ => triggersCarrier spec t
  | .setF spec rest => triggersCarrier spec t || decide (t ∈ rest)
  | .vecF spec _ _ => triggersCarrier spec t

/-- Validity of a single frame with respect to `laws` and the focused old subterm. -/
def FrameValid {H : Type*} [LinearOrder H] (laws : NormLaws H) (f : Frame H)
    (old : NormTerm H) : Prop :=
  match f with
  | .lamF => True
  | .rigidF h _ _ => findCarrier laws h = none
  | .bagF spec _ => spec ∈ laws.carriers ∧ spec.kind = .bag
  | .setF spec rest => spec ∈ laws.carriers ∧ spec.kind = .set ∧ old ∉ rest
  | .vecF spec _ _ => spec ∈ laws.carriers ∧ spec.kind = .vec

/-- Validity of an innermost-first zipper focusing on `old`. -/
def ZipperValid {H : Type*} [LinearOrder H] (laws : NormLaws H) :
    Zipper H → NormTerm H → Prop
  | [], _ => True
  | f :: z, old => FrameValid laws f old ∧ ZipperValid laws z (rawFrame f old)

theorem zipperValid_append {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {z₁ z₂ : Zipper H} {old : NormTerm H} :
    ZipperValid laws (z₁ ++ z₂) old ↔
      ZipperValid laws z₁ old ∧ ZipperValid laws z₂ (rawPlug z₁ old) := by
  induction z₁ generalizing old with
  | nil => simp [ZipperValid, rawPlug]
  | cons f z₁ ih =>
      simp only [List.cons_append, ZipperValid, rawPlug, ih, and_assoc]

theorem isCanonical_of_rawFrame {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {f : Frame H} {old : NormTerm H} (hcan : IsCanonical laws (rawFrame f old)) :
    IsCanonical laws old := by
  cases f with
  | lamF => exact hcan
  | rigidF h l r =>
      exact isCanonicalList_iff.mp hcan.1 old (by simp)
  | bagF spec rest =>
      exact isCanonicalList_iff.mp hcan.1 old (mem_toSortedList.mpr (Multiset.mem_cons_self old rest))
  | setF spec rest =>
      exact isCanonicalList_iff.mp hcan.1 old (mem_toSortedList.mpr (Finset.mem_insert_self old rest))
  | vecF spec l r =>
      exact isCanonicalList_iff.mp hcan.1 old (by simp)

theorem isCanonical_of_rawPlug {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {z : Zipper H} {old : NormTerm H} (hcan : IsCanonical laws (rawPlug z old)) :
    IsCanonical laws old := by
  induction z generalizing old with
  | nil => exact hcan
  | cons f z ih => exact isCanonical_of_rawFrame (ih hcan)

theorem isCanonical_step_of_rawPlug {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {f : Frame H} {z : Zipper H} {old : NormTerm H}
    (hcan : IsCanonical laws (rawPlug (f :: z) old)) :
    IsCanonical laws (rawFrame f old) :=
  isCanonical_of_rawPlug hcan

/-- Fundamental one-frame soundness: when `t` does not trigger frame `f`, normalizing at `f`
coincides with syntactic `rawFrame f t` and preserves canonicality. -/
theorem normFrame_eq_rawFrame_of_not_triggers {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {f : Frame H} {old t : NormTerm H}
    (hf : FrameValid laws f old) (hcan : IsCanonical laws (rawFrame f old))
    (hnt : triggersFrame laws f t = false) :
    normFrame laws f t = rawFrame f t := by
  cases f with
  | lamF => rfl
  | rigidF h l r =>
      change findCarrier laws h = none at hf
      simp only [normFrame, rawFrame, normApp, hf]
      cases hargs : l ++ [t] ++ r with
      | nil => simp at hargs
      | cons a rest =>
          cases rest with
          | nil =>
              have hlen : (l ++ [t] ++ r).length = 1 := by rw [hargs]; rfl
              simp only [List.length_append, List.length_singleton] at hlen
              have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hl; subst hr
              simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hargs
              subst hargs
              cases t with
              | app inner xs =>
                  cases xs with
                  | nil => rfl
                  | cons x xs' =>
                      cases xs' with
                      | nil =>
                          simp only [triggersFrame, List.isEmpty_nil, Bool.true_and] at hnt
                          simp [hnt]
                      | cons _ _ => rfl
              | atom _ | bvar _ | lam _ => rfl
          | cons _ _ => simp
  | bagF spec rest =>
      rcases hf with ⟨hmem, hkind⟩
      have hopen_old := canonical_carrier_openMembers hLaws hmem hcan
      have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
        hopen_old a (mem_toSortedList.mpr (Multiset.mem_cons_of_mem ha))
      have hopen_t : openMembers spec t = [t] := openMembers_eq_singleton_iff spec t hnt
      have hnc_old : collapses spec (toSortedList (old ::ₘ rest)) = false := by
        have hnorm := hcan.2
        simp only [normApp, findCarrier_of_mem hLaws hmem] at hnorm
        have h := wrapCarrier_eq_app_head_imp_not_collapses hLaws hmem hnorm
        rw [h.2] at h
        exact h.1
      have hnc_t : collapses spec (toSortedList (t ::ₘ rest)) = false := by
        have hlen : (toSortedList (t ::ₘ rest)).length = (toSortedList (old ::ₘ rest)).length := by
          simp [toSortedList, Multiset.length_sort]
        cases h1 : toSortedList (t ::ₘ rest) with
        | nil =>
            rw [h1] at hlen
            cases h2 : toSortedList (old ::ₘ rest) with
            | nil => rw [h2] at hnc_old; exact hnc_old
            | cons _ _ => rw [h2] at hlen; simp at hlen
        | cons x xs =>
            cases xs with
            | nil =>
                rw [h1] at hlen
                cases h2 : toSortedList (old ::ₘ rest) with
                | nil => rw [h2] at hlen; simp at hlen
                | cons y ys =>
                    cases ys with
                    | nil => rw [h2] at hnc_old; exact hnc_old
                    | cons _ _ => rw [h2] at hlen; simp at hlen
            | cons _ _ => rfl
      simp only [normFrame, rawFrame, normApp, findCarrier_of_mem hLaws hmem]
      rw [canonicalizeMembers_bag_cons spec hkind hopen_rest t, hopen_t]
      have hcomm : rest + ([t] : Multiset (NormTerm H)) = t ::ₘ rest := by
        rw [add_comm]; rfl
      rw [hcomm, wrapCarrier_of_not_collapses hnc_t]
  | setF spec rest =>
      rcases hf with ⟨hmem, hkind, hold_not⟩
      simp only [triggersFrame, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnt
      rcases hnt with ⟨hnt_c, ht_not⟩
      have hopen_old := canonical_carrier_openMembers hLaws hmem hcan
      have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
        hopen_old a (mem_toSortedList.mpr (Finset.mem_insert_of_mem ha))
      have hopen_t : openMembers spec t = [t] := openMembers_eq_singleton_iff spec t hnt_c
      have hnc_old : collapses spec (toSortedList (insert old rest).val) = false := by
        have hnorm := hcan.2
        simp only [normApp, findCarrier_of_mem hLaws hmem] at hnorm
        have h := wrapCarrier_eq_app_head_imp_not_collapses hLaws hmem hnorm
        rw [h.2] at h
        exact h.1
      have hnc_t : collapses spec (toSortedList (insert t rest).val) = false := by
        have hlen : (toSortedList (insert t rest).val).length =
            (toSortedList (insert old rest).val).length := by
          simp only [toSortedList, Multiset.length_sort]
          change (insert t rest).card = (insert old rest).card
          rw [Finset.card_insert_of_notMem ht_not, Finset.card_insert_of_notMem hold_not]
        cases h1 : toSortedList (insert t rest).val with
        | nil =>
            rw [h1] at hlen
            cases h2 : toSortedList (insert old rest).val with
            | nil => rw [h2] at hnc_old; exact hnc_old
            | cons _ _ => rw [h2] at hlen; simp at hlen
        | cons x xs =>
            cases xs with
            | nil =>
                rw [h1] at hlen
                cases h2 : toSortedList (insert old rest).val with
                | nil => rw [h2] at hlen; simp at hlen
                | cons y ys =>
                    cases ys with
                    | nil => rw [h2] at hnc_old; exact hnc_old
                    | cons _ _ => rw [h2] at hlen; simp at hlen
            | cons _ _ => rfl
      simp only [normFrame, rawFrame, normApp, findCarrier_of_mem hLaws hmem]
      rw [canonicalizeMembers_set_cons spec hkind hopen_rest t, hopen_t]
      have hunion : rest ∪ ([t].toFinset) = insert t rest := by
        ext x; simp
      rw [hunion, wrapCarrier_of_not_collapses hnc_t]
  | vecF spec l r =>
      rcases hf with ⟨hmem, hkind⟩
      have hopen_old := canonical_carrier_openMembers hLaws hmem hcan
      have hopen_l : ∀ a ∈ l, openMembers spec a = [a] := fun a ha =>
        hopen_old a (by simp [ha])
      have hopen_r : ∀ a ∈ r, openMembers spec a = [a] := fun a ha =>
        hopen_old a (by simp [ha])
      have hopen_t : openMembers spec t = [t] := openMembers_eq_singleton_iff spec t hnt
      have hnc_old : collapses spec (l ++ [old] ++ r) = false := by
        have hnorm := hcan.2
        simp only [normApp, findCarrier_of_mem hLaws hmem] at hnorm
        have h := wrapCarrier_eq_app_head_imp_not_collapses hLaws hmem hnorm
        rw [h.2] at h
        exact h.1
      have hnc_t : collapses spec (l ++ [t] ++ r) = false := by
        have hlen : (l ++ [t] ++ r).length = (l ++ [old] ++ r).length := by simp
        cases h1 : l ++ [t] ++ r with
        | nil =>
            rw [h1] at hlen
            cases h2 : l ++ [old] ++ r with
            | nil => rw [h2] at hnc_old; exact hnc_old
            | cons _ _ => rw [h2] at hlen; simp at hlen
        | cons x xs =>
            cases xs with
            | nil =>
                rw [h1] at hlen
                cases h2 : l ++ [old] ++ r with
                | nil => rw [h2] at hlen; simp at hlen
                | cons y ys =>
                    cases ys with
                    | nil => rw [h2] at hnc_old; exact hnc_old
                    | cons _ _ => rw [h2] at hlen; simp at hlen
            | cons _ _ => rfl
      simp only [normFrame, rawFrame, normApp, findCarrier_of_mem hLaws hmem]
      rw [canonicalizeMembers_vec_frame spec hkind hopen_l hopen_r t, hopen_t,
        wrapCarrier_of_not_collapses hnc_t]

/-- Fundamental one-frame order preservation: whenever neither `t₁` nor `t₂` triggers frame `f`,
`rawFrame f` preserves `termCmp` identically. -/
theorem termCmp_rawFrame_eq {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {f : Frame H} {t₁ t₂ : NormTerm H}
    (hnt₁ : triggersFrame laws f t₁ = false) (hnt₂ : triggersFrame laws f t₂ = false) :
    termCmp (rawFrame f t₁) (rawFrame f t₂) = termCmp t₁ t₂ := by
  cases f with
  | lamF => rfl
  | rigidF h l r =>
      simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp, List.append_assoc,
        listCmp_append_left, List.singleton_append, listCmp, cmpOfLT_normTerm]
      cases termCmp t₁ t₂ <;> simp [listCmp_self]
  | bagF spec rest =>
      simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp,
        listCmp_cons_toSortedList, cmpOfLT_normTerm]
  | setF spec rest =>
      simp only [triggersFrame, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnt₁ hnt₂
      simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp,
        listCmp_insert_toSortedList hnt₁.2 hnt₂.2, cmpOfLT_normTerm]
  | vecF spec l r =>
      simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp, List.append_assoc,
        listCmp_append_left, List.singleton_append, listCmp, cmpOfLT_normTerm]
      cases termCmp t₁ t₂ <;> simp [listCmp_self]

theorem app_not_eq_singleton_self {H : Type*} (h : H) (cs : List (NormTerm H)) :
    cs ≠ [.app h cs] := by
  intro heq
  have hmem : ∀ (a : NormTerm H) (l : List (NormTerm H)), l = [a] → a ∈ l := fun a _ h =>
    h ▸ List.mem_singleton_self a
  exact lt_irrefl _ (termWeight_lt_app h (hmem (.app h cs) cs heq))

/-- Non-set-duplicate structural trigger cleanliness at a single frame. -/
def nonSetFrameClean {H : Type*} [LinearOrder H] (laws : NormLaws H) (f : Frame H)
    (t : NormTerm H) : Prop :=
  match f with
  | .setF spec _ => triggersCarrier spec t = false
  | _ => triggersFrame laws f t = false

/-- Non-set structural trigger propagation: whenever `u` has the same top-level shape as
`old_parent` (either both `lam`, both `app h` with carrier head `h`, or both `app h` with same
arity), `u` cannot trigger any structural law (cancellation, flattening, or unit absorption)
at a valid canonical parent frame `f_parent`. -/
theorem triggersFrame_parent_of_same_shape {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {f_parent : Frame H} {old_p u : NormTerm H}
    (hf : FrameValid laws f_parent old_p) (hcan : IsCanonical laws (rawFrame f_parent old_p))
    (hshape :
      (∃ b₁ b₂, old_p = .lam b₁ ∧ u = .lam b₂) ∨
      (∃ spec ∈ laws.carriers, ∃ xs₁ xs₂, old_p = .app spec.head xs₁ ∧ u = .app spec.head xs₂) ∨
      (∃ h xs₁ xs₂, old_p = .app h xs₁ ∧ u = .app h xs₂ ∧ xs₁.length = xs₂.length ∧ 0 < xs₂.length)) :
    nonSetFrameClean laws f_parent u := by
  have htriggersCarrier : ∀ (spec_p : CarrierSpec H), spec_p ∈ laws.carriers →
      openMembers spec_p old_p = [old_p] → triggersCarrier spec_p u = false := by
    intro spec_p hmem_p hopen_p
    have hnot_unit_u : spec_p.unit ≠ some u := by
      intro hu
      have hspec := hLaws.unit_atomic spec_p hmem_p u hu
      rcases hshape with ⟨_, b₂, _, rfl⟩ | ⟨spec, hmem_s, _, xs₂, _, rfl⟩ | ⟨h, _, xs₂, _, rfl, _, hpos⟩
      · exact hspec.1 b₂ rfl
      · have hfc := (hspec.2 spec.head xs₂ rfl).2
        rw [findCarrier_of_mem hLaws hmem_s] at hfc
        cases hfc
      · have hnil := (hspec.2 h xs₂ rfl).1
        simp [hnil] at hpos
    unfold triggersCarrier
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
    refine ⟨hnot_unit_u, ?_⟩
    cases hfl : spec_p.flatten with
    | false => exact Or.inl rfl
    | true =>
        right
        have hnot_head : ∀ cs, old_p ≠ .app spec_p.head cs := by
          intro cs heq
          subst heq
          unfold openMembers at hopen_p
          by_cases h1 : spec_p.unit = some (.app spec_p.head cs)
          · simp [h1] at hopen_p
          · simp only [h1, ↓reduceIte, hfl] at hopen_p
            exact app_not_eq_singleton_self spec_p.head cs hopen_p
        rcases hshape with ⟨_, _, _, rfl⟩ | ⟨spec, _, xs₁, _, rfl, rfl⟩ | ⟨h, xs₁, _, rfl, rfl, _, _⟩
        · rfl
        · simp only [decide_eq_false_iff_not]
          intro heq
          exact hnot_head xs₁ (heq ▸ rfl)
        · simp only [decide_eq_false_iff_not]
          intro heq
          exact hnot_head xs₁ (heq ▸ rfl)
  cases f_parent with
  | lamF => rfl
  | rigidF h_p l_p r_p =>
      change findCarrier laws h_p = none at hf
      simp only [nonSetFrameClean, triggersFrame]
      cases hl : l_p.isEmpty with
      | false => rfl
      | true =>
          cases hr : r_p.isEmpty with
          | false => rfl
          | true =>
              simp only [Bool.true_and]
              have hl_nil : l_p = [] := List.isEmpty_iff.mp hl
              have hr_nil : r_p = [] := List.isEmpty_iff.mp hr
              subst hl_nil; subst hr_nil
              rcases hshape with ⟨_, _, _, rfl⟩ | ⟨spec, hmem_s, _, xs₂, _, rfl⟩ |
                  ⟨h, xs₁, xs₂, rfl, rfl, hlen, _⟩
              · rfl
              · cases xs₂ with
                | nil => rfl
                | cons x xs' =>
                    cases xs' with
                    | nil => exact isCancel_false_of_carrier_inner hLaws h_p hmem_s
                    | cons _ _ => rfl
              · cases xs₂ with
                | nil => rfl
                | cons x xs' =>
                    cases xs' with
                    | nil =>
                        cases xs₁ with
                        | nil => simp at hlen
                        | cons y ys =>
                            cases ys with
                            | nil =>
                                have hnorm := hcan.2
                                simp only [List.nil_append, List.append_nil, normApp, hf] at hnorm
                                cases hc : isCancel laws h_p h with
                                | false => exact hc
                                | true =>
                                    simp only [hc, ↓reduceIte] at hnorm
                                    have hweq : termWeight y = termWeight (.app h_p [.app h [y]]) :=
                                      congrArg termWeight hnorm
                                    have hw1 := termWeight_lt_app h (x := y) (xs := [y]) List.mem_cons_self
                                    have hw2 := termWeight_lt_app h_p (x := .app h [y]) (xs := [.app h [y]])
                                      List.mem_cons_self
                                    omega
                            | cons _ _ => simp at hlen
                    | cons _ _ => rfl
  | bagF spec_p rest_p =>
      exact htriggersCarrier spec_p hf.1
        (canonical_carrier_openMembers hLaws hf.1 hcan old_p
          (mem_toSortedList.mpr (Multiset.mem_cons_self old_p rest_p)))
  | setF spec_p rest_p =>
      exact htriggersCarrier spec_p hf.1
        (canonical_carrier_openMembers hLaws hf.1 hcan old_p
          (mem_toSortedList.mpr (Finset.mem_insert_self old_p rest_p)))
  | vecF spec_p l_p r_p =>
      exact htriggersCarrier spec_p hf.1
        (canonical_carrier_openMembers hLaws hf.1 hcan old_p (by simp))

/-- Every `rawFrame f` produces an output of the same top-level shape as `rawFrame f old`. -/
theorem rawFrame_same_shape {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {f : Frame H} {old t : NormTerm H} (hf : FrameValid laws f old) :
    (∃ b₁ b₂, rawFrame f old = .lam b₁ ∧ rawFrame f t = .lam b₂) ∨
    (∃ spec ∈ laws.carriers, ∃ xs₁ xs₂,
      rawFrame f old = .app spec.head xs₁ ∧ rawFrame f t = .app spec.head xs₂) ∨
    (∃ h xs₁ xs₂,
      rawFrame f old = .app h xs₁ ∧ rawFrame f t = .app h xs₂ ∧
        xs₁.length = xs₂.length ∧ 0 < xs₂.length) := by
  cases f with
  | lamF => exact Or.inl ⟨old, t, rfl, rfl⟩
  | rigidF h l r =>
      exact Or.inr (Or.inr ⟨h, l ++ [old] ++ r, l ++ [t] ++ r, rfl, rfl, by simp, by simp; omega⟩)
  | bagF spec rest =>
      exact Or.inr (Or.inl ⟨spec, hf.1, toSortedList (old ::ₘ rest), toSortedList (t ::ₘ rest),
        rfl, rfl⟩)
  | setF spec rest =>
      exact Or.inr (Or.inl ⟨spec, hf.1, toSortedList (insert old rest).val,
        toSortedList (insert t rest).val, rfl, rfl⟩)
  | vecF spec l r =>
      exact Or.inr (Or.inl ⟨spec, hf.1, l ++ [old] ++ r, l ++ [t] ++ r, rfl, rfl⟩)

/-- No structural trigger fires at ANY frame along spine `z` (including set-duplicate collision). -/
def NoTriggerSpine {H : Type*} [LinearOrder H] (laws : NormLaws H) :
    Zipper H → NormTerm H → Prop
  | [], _ => True
  | f :: z, t => triggersFrame laws f t = false ∧ NoTriggerSpine laws z (rawFrame f t)

/-- No non-set-duplicate structural trigger fires along spine `z`. -/
def NoNonSetTrigger {H : Type*} [LinearOrder H] (laws : NormLaws H) :
    Zipper H → NormTerm H → Prop
  | [], _ => True
  | f :: z, t => nonSetFrameClean laws f t ∧ NoNonSetTrigger laws z (rawFrame f t)

theorem noTriggerSpine_append {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {z₁ z₂ : Zipper H} {t : NormTerm H} :
    NoTriggerSpine laws (z₁ ++ z₂) t ↔
      NoTriggerSpine laws z₁ t ∧ NoTriggerSpine laws z₂ (rawPlug z₁ t) := by
  induction z₁ generalizing t with
  | nil => simp [NoTriggerSpine, rawPlug]
  | cons f z₁ ih =>
      simp only [List.cons_append, NoTriggerSpine, rawPlug, ih, and_assoc]

theorem noNonSetTrigger_of_same_shape {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {z : Zipper H} {old u : NormTerm H}
    (hz : ZipperValid laws z old) (hcan : IsCanonical laws (rawPlug z old))
    (hshape :
      (∃ b₁ b₂, old = .lam b₁ ∧ u = .lam b₂) ∨
      (∃ spec ∈ laws.carriers, ∃ xs₁ xs₂, old = .app spec.head xs₁ ∧ u = .app spec.head xs₂) ∨
      (∃ h xs₁ xs₂, old = .app h xs₁ ∧ u = .app h xs₂ ∧ xs₁.length = xs₂.length ∧ 0 < xs₂.length)) :
    NoNonSetTrigger laws z u := by
  induction z generalizing old u with
  | nil => trivial
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      have hcan_f : IsCanonical laws (rawFrame f old) := isCanonical_step_of_rawPlug hcan
      refine ⟨triggersFrame_parent_of_same_shape hLaws hf hcan_f hshape, ?_⟩
      exact ih hz' hcan (rawFrame_same_shape hf)

theorem normPlug_eq_rawPlug_of_noTrigger {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {z : Zipper H} {old t : NormTerm H}
    (hz : ZipperValid laws z old) (hcan : IsCanonical laws (rawPlug z old))
    (hnt : NoTriggerSpine laws z t) :
    normPlug laws z t = rawPlug z t := by
  induction z generalizing old t with
  | nil => rfl
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      rcases hnt with ⟨hnt_f, hnt_z⟩
      have hcan_f := isCanonical_step_of_rawPlug hcan
      simp only [normPlug, rawPlug]
      rw [normFrame_eq_rawFrame_of_not_triggers hLaws hf hcan_f hnt_f]
      exact ih hz' hcan hnt_z

theorem termCmp_plugPath_eq_of_noTrigger {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {p : List (Frame H)} {t₁ t₂ : NormTerm H}
    (hnt₁ : NoTriggerSpine laws p.reverse t₁) (hnt₂ : NoTriggerSpine laws p.reverse t₂) :
    termCmp (plugPath p t₁) (plugPath p t₂) = termCmp t₁ t₂ := by
  induction p with
  | nil => rfl
  | cons f p ih =>
      simp only [List.reverse_cons, noTriggerSpine_append, NoTriggerSpine,
        rawPlug_eq_plugPath_reverse, List.reverse_reverse] at hnt₁ hnt₂
      simp only [plugPath]
      rw [termCmp_rawFrame_eq hnt₁.2.1 hnt₂.2.1]
      exact ih hnt₁.1 hnt₂.1

/-- Local edit at a zipper hole: rigid term replacement or collection delta. -/
inductive LocalEdit (H : Type*) where
  | term (oldTerm newTerm : NormTerm H)
  | bag (spec : CarrierSpec H) (base take make : Multiset (NormTerm H))
  | set (spec : CarrierSpec H) (base take make : Finset (NormTerm H))
  | vec (spec : CarrierSpec H) (base : List (NormTerm H)) (idx len : ℕ) (repl : List (NormTerm H))

/-- A candidate rewrite move located at an innermost-first Huet zipper. -/
structure Move (H : Type*) where
  zipper : Zipper H
  edit : LocalEdit H

/-- The focused original subterm replaced by a `LocalEdit`. -/
def oldTermOf {H : Type*} [LinearOrder H] : LocalEdit H → NormTerm H
  | .term oldTerm _ => oldTerm
  | .bag spec B _ _ => .app spec.head (toSortedList B)
  | .set spec S _ _ => .app spec.head (toSortedList S.val)
  | .vec spec xs _ _ _ => .app spec.head xs

/-- Raw (non-collapsing, non-normalizing) local result term of a `LocalEdit`. -/
def rawEditTerm {H : Type*} [LinearOrder H] : LocalEdit H → NormTerm H
  | .term _ newTerm => newTerm
  | .bag spec B T M => .app spec.head (toSortedList (B - T + M))
  | .set spec S T M => .app spec.head (toSortedList ((S \ T) ∪ M).val)
  | .vec spec xs i len repl => .app spec.head (applyVecSlice xs i len repl)

/-- Locally normalized result term of a `LocalEdit`. -/
def normEditTerm {H : Type*} [LinearOrder H] (laws : NormLaws H) : LocalEdit H → NormTerm H
  | .term _ newTerm => newTerm
  | .bag spec B T M => normApp laws spec.head (toSortedList (B - T + M))
  | .set spec S T M => normApp laws spec.head (toSortedList ((S \ T) ∪ M).val)
  | .vec spec xs i len repl => normApp laws spec.head (applyVecSlice xs i len repl)

/-- Apply a move with full structural normalization up the zipper spine to the root. -/
def applyNormMove {H : Type*} [LinearOrder H] (laws : NormLaws H) (m : Move H) : NormTerm H :=
  normPlug laws m.zipper (normEditTerm laws m.edit)

/-- Apply a move syntactically (without any normalization) up the zipper spine. -/
def applyRawMove {H : Type*} [LinearOrder H] (m : Move H) : NormTerm H :=
  rawPlug m.zipper (rawEditTerm m.edit)

/-- Validity of a local edit with respect to `laws`. -/
def EditValid {H : Type*} [LinearOrder H] (laws : NormLaws H) : LocalEdit H → Prop
  | .term _ newTerm => IsCanonical laws newTerm
  | .bag spec B T M =>
      spec ∈ laws.carriers ∧ spec.kind = .bag ∧ T ≤ B ∧ ∀ x ∈ M, IsCanonical laws x
  | .set spec S T M =>
      spec ∈ laws.carriers ∧ spec.kind = .set ∧ T ⊆ S ∧ ∀ x ∈ M, IsCanonical laws x
  | .vec spec xs i len repl =>
      spec ∈ laws.carriers ∧ spec.kind = .vec ∧ i + len ≤ xs.length ∧ ∀ x ∈ repl, IsCanonical laws x

/-- Validity of a candidate move on a canonical `root`. -/
structure ValidMove {H : Type*} [LinearOrder H] (laws : NormLaws H) (root : NormTerm H)
    (m : Move H) : Prop where
  root_eq : rawPlug m.zipper (oldTermOf m.edit) = root
  zipper_valid : ZipperValid laws m.zipper (oldTermOf m.edit)
  edit_valid : EditValid laws m.edit

/-- Necessary cardinality condition for a carrier list of length at least `n` to collapse
(empty collapse or flattening singleton unwrap). Evaluated in `O(1)` before materializing or
sorting collections. -/
def mayCollapseLen {H : Type*} (spec : CarrierSpec H) (n : ℕ) : Bool :=
  (spec.flatten && decide (n ≤ 1)) || (!spec.flatten && decide (n = 0))

theorem collapses_false_of_not_mayCollapseLen {H : Type*} (spec : CarrierSpec H)
    {items : List (NormTerm H)} {n : ℕ} (hle : n ≤ items.length)
    (hno : mayCollapseLen spec n = false) :
    collapses spec items = false := by
  unfold mayCollapseLen at hno
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not] at hno
  cases items with
  | nil =>
      simp only [List.length_nil] at hle
      have hn0 : n = 0 := by omega
      subst hn0
      cases hfl : spec.flatten with
      | true =>
          rcases hno.1 with h | h
          · rw [hfl] at h; cases h
          · omega
      | false =>
          rcases hno.2 with h | h
          · rw [hfl] at h; cases h
          · omega
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hle
          cases hfl : spec.flatten with
          | true =>
              rcases hno.1 with h | h
              · rw [hfl] at h; cases h
              · omega
          | false =>
              simp [collapses, hfl]
      | cons y ys =>
          rfl

theorem guarded_if_collapses {H : Type*} {α : Type*} (spec : CarrierSpec H)
    (items : List (NormTerm H)) (n : ℕ) (hle : n ≤ items.length)
    (onCollapse onKeep : α) :
    (if mayCollapseLen spec n then
       if collapses spec items then onCollapse else onKeep
     else onKeep) =
    (if collapses spec items then onCollapse else onKeep) := by
  cases hm : mayCollapseLen spec n with
  | true => rfl
  | false =>
      rw [collapses_false_of_not_mayCollapseLen spec hle hm]
      rfl

theorem length_toSortedList {α : Type*} [LinearOrder α] (s : Multiset α) :
    (toSortedList s).length = s.card := by
  have h := congrArg Multiset.card (coe_toSortedList s)
  simpa only [Multiset.coe_card] using h

theorem bag_card_sub_add_le {α : Type*} [DecidableEq α] (B T M : Multiset α) :
    B.card - T.card + M.card ≤ (B - T + M).card := by
  have hle : B ≤ (B - T) + T := Multiset.le_iff_count.mpr fun a => by
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have hcard : B.card ≤ (B - T).card + T.card := by
    simpa only [Multiset.card_add] using Multiset.card_le_card hle
  simp only [Multiset.card_add]
  omega

theorem set_card_union_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    max A.card B.card ≤ (A ∪ B).card :=
  max_le (Finset.card_le_card Finset.subset_union_left)
    (Finset.card_le_card Finset.subset_union_right)

theorem set_card_sdiff_union_le {α : Type*} [DecidableEq α] (S T M : Finset α) :
    max (S.card - T.card) M.card ≤ ((S \ T) ∪ M).card := by
  have hsub : S ⊆ (S \ T) ∪ T := fun x hx => by
    by_cases hxT : x ∈ T <;> simp [hx, hxT]
  have hcard : S.card ≤ (S \ T).card + T.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le (S \ T) T)
  have h1 : S.card - T.card ≤ (S \ T).card := by omega
  exact max_le (le_trans h1 (Finset.card_le_card Finset.subset_union_left))
    (Finset.card_le_card Finset.subset_union_right)

theorem length_applyVecSlice {α : Type*} (xs : List α) (i len : ℕ) (repl : List α) :
    (applyVecSlice xs i len repl).length =
      min i xs.length + repl.length + (xs.length - (i + len)) := by
  simp only [applyVecSlice, List.length_append, List.length_take, List.length_drop]

/-- Spine ascent for a term replacement `oldTerm ↦ newTerm` at zipper `z`: walks up `z` only
while flattening, unit absorption, singleton/empty collapse, immediate set collision, or unary
cancellation fires. Always terminates in `≤ z.length` steps, guarding collection materialization
with `mayCollapseLen` so non-collapsing lifts never sort or rebuild the parent collection. -/
def liftTerm {H : Type*} [LinearOrder H] (laws : NormLaws H) :
    Zipper H → NormTerm H → NormTerm H → Move H
  | [], oldTerm, newTerm => ⟨[], .term oldTerm newTerm⟩
  | f :: z, oldTerm, newTerm =>
      match f with
      | .lamF => ⟨.lamF :: z, .term oldTerm newTerm⟩
      | .rigidF h l r =>
          if l.isEmpty && r.isEmpty then
            match newTerm with
            | .app inner [x] =>
                if isCancel laws h inner then
                  liftTerm laws z (rawFrame (.rigidF h l r) oldTerm) x
                else
                  ⟨.rigidF h l r :: z, .term oldTerm newTerm⟩
            | _ => ⟨.rigidF h l r :: z, .term oldTerm newTerm⟩
          else
            ⟨.rigidF h l r :: z, .term oldTerm newTerm⟩
      | .bagF spec rest =>
          if triggersCarrier spec newTerm then
            let M : Multiset (NormTerm H) := (openMembers spec newTerm : Multiset (NormTerm H))
            if mayCollapseLen spec (rest.card + M.card) then
              let items := toSortedList (rest + M)
              if collapses spec items then
                liftTerm laws z (rawFrame (.bagF spec rest) oldTerm) (wrapCarrier spec items)
              else
                ⟨z, .bag spec (oldTerm ::ₘ rest) {oldTerm} M⟩
            else
              ⟨z, .bag spec (oldTerm ::ₘ rest) {oldTerm} M⟩
          else
            ⟨.bagF spec rest :: z, .term oldTerm newTerm⟩
      | .setF spec rest =>
          if triggersCarrier spec newTerm || decide (newTerm ∈ rest) then
            let M : Finset (NormTerm H) := (openMembers spec newTerm).toFinset
            if mayCollapseLen spec (max rest.card M.card) then
              let items := toSortedList (rest ∪ M).val
              if collapses spec items then
                liftTerm laws z (rawFrame (.setF spec rest) oldTerm) (wrapCarrier spec items)
              else
                ⟨z, .set spec (insert oldTerm rest) {oldTerm} M⟩
            else
              ⟨z, .set spec (insert oldTerm rest) {oldTerm} M⟩
          else
            ⟨.setF spec rest :: z, .term oldTerm newTerm⟩
      | .vecF spec l r =>
          if triggersCarrier spec newTerm then
            let repl := openMembers spec newTerm
            if mayCollapseLen spec (l.length + repl.length + r.length) then
              let items := l ++ repl ++ r
              if collapses spec items then
                liftTerm laws z (rawFrame (.vecF spec l r) oldTerm) (wrapCarrier spec items)
              else
                ⟨z, .vec spec (l ++ [oldTerm] ++ r) l.length 1 repl⟩
            else
              ⟨z, .vec spec (l ++ [oldTerm] ++ r) l.length 1 repl⟩
          else
            ⟨.vecF spec l r :: z, .term oldTerm newTerm⟩

/-- Initial lifting of any local edit (handling opening and possible collapse of a collection
edit, or spine ascent of a term edit), guarded by `mayCollapseLen` so non-collapsing carrier
deltas return immediately without subtracting, sorting, or slicing the carrier. -/
def liftLocalEdit {H : Type*} [LinearOrder H] (laws : NormLaws H) (m : Move H) : Move H :=
  match m.edit with
  | .term oldTerm newTerm => liftTerm laws m.zipper oldTerm newTerm
  | .bag spec B T M =>
      let M' := openMultiset spec M
      if mayCollapseLen spec (B.card - T.card + M'.card) then
        let items := toSortedList (B - T + M')
        if collapses spec items then
          liftTerm laws m.zipper (.app spec.head (toSortedList B)) (wrapCarrier spec items)
        else
          ⟨m.zipper, .bag spec B T M'⟩
      else
        ⟨m.zipper, .bag spec B T M'⟩
  | .set spec S T M =>
      let M' := openFinset spec M
      if mayCollapseLen spec (max (S.card - T.card) M'.card) then
        let items := toSortedList ((S \ T) ∪ M').val
        if collapses spec items then
          liftTerm laws m.zipper (.app spec.head (toSortedList S.val)) (wrapCarrier spec items)
        else
          ⟨m.zipper, .set spec S T M'⟩
      else
        ⟨m.zipper, .set spec S T M'⟩
  | .vec spec xs i len repl =>
      let repl' := repl.flatMap (openMembers spec)
      let newLen := min i xs.length + repl'.length + (xs.length - (i + len))
      if mayCollapseLen spec newLen then
        let items := applyVecSlice xs i len repl'
        if collapses spec items then
          liftTerm laws m.zipper (.app spec.head xs) (wrapCarrier spec items)
        else
          ⟨m.zipper, .vec spec xs i len repl'⟩
      else
        ⟨m.zipper, .vec spec xs i len repl'⟩

/-- Scan a spine `z` for the innermost ancestor `setF` frame where the updated subterm collides
with an existing sibling in `rest`. Returns `none` immediately in 0 plugs if `z` contains no
`setF` frame. -/
def findSetCollision {H : Type*} [LinearOrder H] :
    Zipper H → NormTerm H → NormTerm H →
    Option (CarrierSpec H × Finset (NormTerm H) × Zipper H × NormTerm H × NormTerm H)
  | [], _, _ => none
  | f :: z, curOld, curNew =>
      if !(f.isSetF || z.any Frame.isSetF) then
        none
      else
        match f with
        | .setF spec rest =>
            if curNew ∈ rest then
              some (spec, rest, z, curOld, curNew)
            else
              findSetCollision z (rawFrame f curOld) (rawFrame f curNew)
        | _ =>
            findSetCollision z (rawFrame f curOld) (rawFrame f curNew)

theorem liftTerm_length_le {H : Type*} [LinearOrder H] (laws : NormLaws H)
    (z : Zipper H) (oldTerm newTerm : NormTerm H) :
    (liftTerm laws z oldTerm newTerm).zipper.length ≤ z.length := by
  induction z generalizing oldTerm newTerm with
  | nil => simp [liftTerm]
  | cons f z ih =>
      cases f with
      | lamF => simp [liftTerm]
      | rigidF h l r =>
          unfold liftTerm
          dsimp only
          split_ifs
          · cases newTerm with
            | app inner xs =>
                cases xs with
                | nil => simp
                | cons x xs' =>
                    cases xs' with
                    | nil =>
                        dsimp only
                        split_ifs
                        · exact Nat.le_succ_of_le (ih _ _)
                        · simp
                    | cons _ _ => simp
            | atom _ | bvar _ | lam _ => simp
          · simp
      | bagF spec rest =>
          unfold liftTerm
          dsimp only
          split_ifs
          · exact Nat.le_succ_of_le (ih _ _)
          · exact Nat.le_succ _
          · exact Nat.le_succ _
          · simp
      | setF spec rest =>
          unfold liftTerm
          dsimp only
          split_ifs
          · exact Nat.le_succ_of_le (ih _ _)
          · exact Nat.le_succ _
          · exact Nat.le_succ _
          · simp
      | vecF spec l r =>
          unfold liftTerm
          dsimp only
          split_ifs
          · exact Nat.le_succ_of_le (ih _ _)
          · exact Nat.le_succ _
          · exact Nat.le_succ _
          · simp

theorem liftTerm_setF_mem_length_le {H : Type*} [LinearOrder H] (laws : NormLaws H)
    (spec : CarrierSpec H) (rest : Finset (NormTerm H)) (z : Zipper H)
    (oldTerm newTerm : NormTerm H) (hmem : newTerm ∈ rest) :
    (liftTerm laws (.setF spec rest :: z) oldTerm newTerm).zipper.length ≤ z.length := by
  unfold liftTerm
  dsimp only
  have hcond : (triggersCarrier spec newTerm || decide (newTerm ∈ rest)) = true := by
    simp [hmem]
  simp only [hcond, ↓reduceIte]
  split_ifs
  · exact liftTerm_length_le laws z _ _
  · exact le_rfl
  · exact le_rfl

theorem findSetCollision_props {H : Type*} [LinearOrder H]
    {z : Zipper H} {curOld curNew : NormTerm H}
    {spec : CarrierSpec H} {rest : Finset (NormTerm H)} {zAbove : Zipper H}
    {memberOld memberNew : NormTerm H}
    (hfind : findSetCollision z curOld curNew = some (spec, rest, zAbove, memberOld, memberNew)) :
    memberNew ∈ rest ∧ zAbove.length < z.length ∧
      ∃ pref : Zipper H,
        z = pref ++ (.setF spec rest :: zAbove) ∧
        memberOld = rawPlug pref curOld ∧
        memberNew = rawPlug pref curNew ∧
        (∀ z₁ f z₂, pref = z₁ ++ f :: z₂ →
          match f with
          | .setF _ rest' => rawPlug z₁ curNew ∉ rest'
          | _ => True) := by
  induction z generalizing curOld curNew with
  | nil => cases hfind
  | cons f z ih =>
      unfold findSetCollision at hfind
      by_cases hskip : (!(f.isSetF || z.any Frame.isSetF)) = true
      · simp [hskip] at hfind
      · simp only [hskip] at hfind
        cases f with
        | setF spec' rest' =>
            dsimp only at hfind
            by_cases hmem : curNew ∈ rest'
            · simp only [hmem, ↓reduceIte] at hfind
              cases hfind
              refine ⟨hmem, Nat.lt_succ_self _, [], rfl, rfl, rfl, ?_⟩
              intro z₁ f' z₂ hnil
              cases z₁ <;> cases hnil
            · simp only [hmem, ↓reduceIte] at hfind
              obtain ⟨hm, hlt, pref, hsplit, hmo, hmn, hpref⟩ := ih hfind
              refine ⟨hm, Nat.lt_succ_of_lt hlt, .setF spec' rest' :: pref,
                by simp [hsplit], hmo, hmn, ?_⟩
              intro z₁ f' z₂ heq
              cases z₁ with
              | nil =>
                  cases heq
                  exact hmem
              | cons g z₁' =>
                  cases heq
                  exact hpref z₁' f' z₂ rfl
        | lamF =>
            obtain ⟨hm, hlt, pref, hsplit, hmo, hmn, hpref⟩ := ih hfind
            refine ⟨hm, Nat.lt_succ_of_lt hlt, .lamF :: pref,
              by simp [hsplit], hmo, hmn, ?_⟩
            intro z₁ f' z₂ heq
            cases z₁ with
            | nil => cases heq; trivial
            | cons g z₁' => cases heq; exact hpref z₁' f' z₂ rfl
        | rigidF h l r =>
            obtain ⟨hm, hlt, pref, hsplit, hmo, hmn, hpref⟩ := ih hfind
            refine ⟨hm, Nat.lt_succ_of_lt hlt, .rigidF h l r :: pref,
              by simp [hsplit], hmo, hmn, ?_⟩
            intro z₁ f' z₂ heq
            cases z₁ with
            | nil => cases heq; trivial
            | cons g z₁' => cases heq; exact hpref z₁' f' z₂ rfl
        | bagF spec' rest' =>
            obtain ⟨hm, hlt, pref, hsplit, hmo, hmn, hpref⟩ := ih hfind
            refine ⟨hm, Nat.lt_succ_of_lt hlt, .bagF spec' rest' :: pref,
              by simp [hsplit], hmo, hmn, ?_⟩
            intro z₁ f' z₂ heq
            cases z₁ with
            | nil => cases heq; trivial
            | cons g z₁' => cases heq; exact hpref z₁' f' z₂ rfl
        | vecF spec' l r =>
            obtain ⟨hm, hlt, pref, hsplit, hmo, hmn, hpref⟩ := ih hfind
            refine ⟨hm, Nat.lt_succ_of_lt hlt, .vecF spec' l r :: pref,
              by simp [hsplit], hmo, hmn, ?_⟩
            intro z₁ f' z₂ heq
            cases z₁ with
            | nil => cases heq; trivial
            | cons g z₁' => cases heq; exact hpref z₁' f' z₂ rfl

/-- Structural check whether a zipper contains any `setF` frame (avoids higher-order `List.any`
so well-founded induction reduces cleanly). -/
def zipperHasSetF {H : Type*} : Zipper H → Bool
  | [] => false
  | f :: z => f.isSetF || zipperHasSetF z

theorem zipperHasSetF_eq_any {H : Type*} (z : Zipper H) :
    zipperHasSetF z = z.any Frame.isSetF := by
  induction z with
  | nil => rfl
  | cons f z ih => simp [zipperHasSetF, ih]

/-- Resolve any ancestor set-duplicate collisions, returning immediately without evaluating
`oldTermOf` or `rawEditTerm` when no `setF` occurs in `m.zipper`. -/
def liftSetCollisions {H : Type*} [LinearOrder H] (laws : NormLaws H) (m : Move H) : Move H :=
  if !zipperHasSetF m.zipper then
    m
  else
    match h : findSetCollision m.zipper (oldTermOf m.edit) (rawEditTerm m.edit) with
    | none => m
    | some (spec, rest, zAbove, memberOld, memberNew) =>
        let m' := liftTerm laws (.setF spec rest :: zAbove) memberOld memberNew
        have hdec : m'.zipper.length < m.zipper.length := by
          obtain ⟨hmem, hlt, _⟩ := findSetCollision_props h
          exact Nat.lt_of_le_of_lt
            (liftTerm_setF_mem_length_le laws spec rest zAbove memberOld memberNew hmem) hlt
        liftSetCollisions laws m'
termination_by m.zipper.length

/-- Full spine-ascent lifting of a local move to its effective site. -/
def liftMove {H : Type*} [LinearOrder H] (laws : NormLaws H) (m : Move H) : Move H :=
  liftSetCollisions laws (liftLocalEdit laws m)

/-- Structural length bound: `liftMove` never increases zipper depth. -/
theorem liftMove_terminates {H : Type*} [LinearOrder H] (laws : NormLaws H) (m : Move H) :
    (liftMove laws m).zipper.length ≤ m.zipper.length := by
  have hcoll : ∀ m₀ : Move H, (liftSetCollisions laws m₀).zipper.length ≤ m₀.zipper.length := by
    intro m₀
    fun_induction liftSetCollisions laws m₀ with
    | case1 m₀ _ => exact le_rfl
    | case2 m₀ _ _ => exact le_rfl
    | case3 m₀ _ spec rest zAbove memberOld memberNew hfind m' hdec ih =>
        exact Nat.le_trans ih (Nat.le_of_lt hdec)
  have hloc : (liftLocalEdit laws m).zipper.length ≤ m.zipper.length := by
    unfold liftLocalEdit
    cases m.edit with
    | term oldTerm newTerm => exact liftTerm_length_le laws m.zipper oldTerm newTerm
    | bag spec B T M =>
        dsimp only
        split_ifs
        · exact liftTerm_length_le laws m.zipper _ _
        · exact le_rfl
        · exact le_rfl
    | set spec S T M =>
        dsimp only
        split_ifs
        · exact liftTerm_length_le laws m.zipper _ _
        · exact le_rfl
        · exact le_rfl
    | vec spec xs i len repl =>
        dsimp only
        split_ifs
        · exact liftTerm_length_le laws m.zipper _ _
        · exact le_rfl
        · exact le_rfl
  exact Nat.le_trans (hcoll _) hloc

/-- When a zipper has no `setF` frames, `findSetCollision` immediately returns `none`. -/
theorem findSetCollision_of_no_setF {H : Type*} [LinearOrder H] {z : Zipper H}
    (hno : z.any Frame.isSetF = false) (curOld curNew : NormTerm H) :
    findSetCollision z curOld curNew = none := by
  cases z with
  | nil => rfl
  | cons f z =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hno
      unfold findSetCollision
      simp [hno.1, hno.2]

/-- Soundness invariant intermediate between `liftLocalEdit` and `liftSetCollisions`. -/
structure PreLifted {H : Type*} [LinearOrder H] (laws : NormLaws H) (root : NormTerm H)
    (m : Move H) : Prop where
  valid : ValidMove laws root m
  norm_edit_eq_raw : normEditTerm laws m.edit = rawEditTerm m.edit
  no_nonset : NoNonSetTrigger laws m.zipper (rawEditTerm m.edit)

/-- Complete soundness invariant after `liftMove`. -/
structure LiftedClean {H : Type*} [LinearOrder H] (laws : NormLaws H) (root : NormTerm H)
    (m : Move H) : Prop where
  valid : ValidMove laws root m
  norm_edit_eq_raw : normEditTerm laws m.edit = rawEditTerm m.edit
  no_trigger : NoTriggerSpine laws m.zipper (rawEditTerm m.edit)

theorem liftTerm_sound {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {root : NormTerm H} (hRoot : IsCanonical laws root)
    {z : Zipper H} {oldTerm newTerm : NormTerm H}
    (hroot : rawPlug z oldTerm = root)
    (hz : ZipperValid laws z oldTerm)
    (hnew : IsCanonical laws newTerm) :
    PreLifted laws root (liftTerm laws z oldTerm newTerm) ∧
      normPlug laws (liftTerm laws z oldTerm newTerm).zipper
        (rawEditTerm (liftTerm laws z oldTerm newTerm).edit) = normPlug laws z newTerm := by
  induction z generalizing oldTerm newTerm with
  | nil =>
      refine ⟨⟨⟨hroot, trivial, hnew⟩, rfl, trivial⟩, rfl⟩
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      have hcan_f : IsCanonical laws (rawFrame f oldTerm) := by
        rw [← hroot] at hRoot
        exact isCanonical_step_of_rawPlug hRoot
      have hcan_z : IsCanonical laws (rawPlug z (rawFrame f oldTerm)) := by
        rw [← hroot] at hRoot; exact hRoot
      cases f with
      | lamF =>
          refine ⟨⟨⟨hroot, ⟨trivial, hz'⟩, hnew⟩, rfl, ?_⟩, rfl⟩
          exact ⟨rfl, noNonSetTrigger_of_same_shape hLaws hz' hcan_z (rawFrame_same_shape trivial)⟩
      | rigidF h l r =>
          change findCarrier laws h = none at hf
          unfold liftTerm
          dsimp only
          by_cases hemp : (l.isEmpty && r.isEmpty) = true
          · simp only [hemp, ↓reduceIte]
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
            rcases hemp with ⟨rfl, rfl⟩
            cases newTerm with
            | app inner xs =>
                cases xs with
                | cons x xs' =>
                    cases xs' with
                    | nil =>
                        dsimp only
                        by_cases hcancel : isCancel laws h inner = true
                        · simp only [hcancel, ↓reduceIte]
                          have hx_can : IsCanonical laws x :=
                            isCanonicalList_iff.mp hnew.1 x List.mem_cons_self
                          obtain ⟨hpre, heq⟩ := ih hroot hz' hx_can
                          refine ⟨hpre, ?_⟩
                          rw [heq]
                          simp only [normPlug, normFrame, List.nil_append, List.append_nil, normApp,
                            hf, hcancel, ↓reduceIte]
                        · simp only [hcancel]
                          have hcf : isCancel laws h inner = false := Bool.eq_false_iff.mpr hcancel
                          have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.app inner [x]) := by
                            simp [nonSetFrameClean, triggersFrame, hcf]
                          refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                            noNonSetTrigger_of_same_shape hLaws hz' hcan_z (rawFrame_same_shape hf)⟩⟩, rfl⟩
                    | cons y ys =>
                        have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.app inner (x :: y :: ys)) := by
                          simp [nonSetFrameClean, triggersFrame]
                        refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                          noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                            (rawFrame_same_shape (t := .app inner (x :: y :: ys)) hf)⟩⟩, rfl⟩
                | nil =>
                    have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.app inner []) := by
                      simp [nonSetFrameClean, triggersFrame]
                    refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                      noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                        (rawFrame_same_shape (t := .app inner []) hf)⟩⟩, rfl⟩
            | atom a =>
                have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.atom a) := by
                  simp [nonSetFrameClean, triggersFrame]
                refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                  noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                    (rawFrame_same_shape (t := .atom a) hf)⟩⟩, rfl⟩
            | bvar i =>
                have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.bvar i) := by
                  simp [nonSetFrameClean, triggersFrame]
                refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                  noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                    (rawFrame_same_shape (t := .bvar i) hf)⟩⟩, rfl⟩
            | lam b =>
                have hnt_f : nonSetFrameClean laws (.rigidF h [] []) (.lam b) := by
                  simp [nonSetFrameClean, triggersFrame]
                refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
                  noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                    (rawFrame_same_shape (t := .lam b) hf)⟩⟩, rfl⟩
          · simp only [hemp]
            have hnt_f : nonSetFrameClean laws (.rigidF h l r) newTerm := by
              have hemp' : (l.isEmpty && r.isEmpty) = false := Bool.eq_false_iff.mpr hemp
              simp [nonSetFrameClean, triggersFrame, hemp']
            refine ⟨⟨⟨hroot, ⟨hf, hz'⟩, hnew⟩, rfl, ⟨hnt_f,
              noNonSetTrigger_of_same_shape hLaws hz' hcan_z (rawFrame_same_shape hf)⟩⟩, rfl⟩
      | bagF spec rest =>
          rcases hf with ⟨hmem, hkind⟩
          have hopen_old := canonical_carrier_openMembers hLaws hmem hcan_f
          have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
            hopen_old a (mem_toSortedList.mpr (Multiset.mem_cons_of_mem ha))
          unfold liftTerm
          dsimp only
          by_cases htrig : triggersCarrier spec newTerm = true
          · simp only [htrig, ↓reduceIte]
            let M : Multiset (NormTerm H) := (openMembers spec newTerm : Multiset (NormTerm H))
            let items := toSortedList (rest + M)
            have hM_can : ∀ x ∈ M, IsCanonical laws x := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew (Multiset.mem_coe.mp hx)).1
            have hM_open : ∀ x ∈ M, openMembers spec x = [x] := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew (Multiset.mem_coe.mp hx)).2
            have hrest_can : ∀ x ∈ rest, IsCanonical laws x := fun x hx =>
              isCanonicalList_iff.mp hcan_f.1 x (mem_toSortedList.mpr (Multiset.mem_cons_of_mem hx))
            have hnorm_bag : normFrame laws (.bagF spec rest) newTerm = wrapCarrier spec items := by
              simp only [normFrame, normApp, findCarrier_of_mem hLaws hmem,
                canonicalizeMembers_bag_cons spec hkind hopen_rest newTerm, items, M]
            have hcard_bag : rest.card + M.card ≤ items.length := by
              simp only [items, length_toSortedList, Multiset.card_add, le_rfl]
            rw [guarded_if_collapses spec items (rest.card + M.card) hcard_bag]
            cases hcol : collapses spec (toSortedList (rest + (openMembers spec newTerm : Multiset (NormTerm H)))) with
            | true =>
              simp only [↓reduceIte]
              have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
                cases hi : items with
                | nil =>
                    change collapses spec items = true at hcol
                    rw [hi] at hcol
                    simp only [collapses, Option.isSome_iff_exists] at hcol
                    rcases hcol with ⟨u, hu⟩
                    simp only [wrapCarrier, hu]
                    exact isCanonical_unit hLaws hmem hu
                | cons x xs =>
                    cases xs with
                    | nil =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol
                        simp only [collapses] at hcol
                        simp only [wrapCarrier, hcol, ↓reduceIte]
                        have hx_mem : x ∈ rest + M := by
                          rw [← mem_toSortedList]; change x ∈ items; rw [hi]; simp
                        rcases Multiset.mem_add.mp hx_mem with hx | hx
                        · exact hrest_can x hx
                        · exact hM_can x hx
                    | cons _ _ =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol; cases hcol
              obtain ⟨hpre, heq⟩ := ih hroot hz' hwrap_can
              refine ⟨hpre, ?_⟩
              rw [heq]
              simp only [normPlug, hnorm_bag]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcol_f : collapses spec items = false := hcol
              have hsub : (oldTerm ::ₘ rest) - {oldTerm} + M = rest + M := by
                have h1 : (oldTerm ::ₘ rest) - {oldTerm} = rest := by
                  refine Multiset.ext.mpr fun a => ?_
                  simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
                  split_ifs <;> omega
                rw [h1]
              have hnorm_edit :
                  normEditTerm laws (.bag spec (oldTerm ::ₘ rest) {oldTerm} M) =
                    rawEditTerm (.bag spec (oldTerm ::ₘ rest) {oldTerm} M) := by
                simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
                rw [canonicalizeMembers_bag_step spec hkind (fun a ha => hopen_old a (mem_toSortedList.mpr ha)),
                  openMultiset_eq_self spec hM_open, hsub, wrapCarrier_of_not_collapses hcol_f]
              have hshape :
                  ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
                    rawFrame (.bagF spec rest) oldTerm = .app spec'.head xs₁ ∧
                    rawEditTerm (.bag spec (oldTerm ::ₘ rest) {oldTerm} M) = .app spec'.head xs₂ :=
                ⟨spec, hmem, _, _, rfl, rfl⟩
              refine ⟨⟨⟨hroot, hz', ⟨hmem, hkind, Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _),
                hM_can⟩⟩, hnorm_edit,
                noNonSetTrigger_of_same_shape hLaws hz' hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
              simp only [normPlug, hnorm_bag, rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
              exact congrArg (fun m => normPlug laws z (.app spec.head (toSortedList m))) hsub
          · simp only [htrig]
            have htrig_f : nonSetFrameClean laws (.bagF spec rest) newTerm :=
              Bool.eq_false_iff.mpr htrig
            refine ⟨⟨⟨hroot, ⟨⟨hmem, hkind⟩, hz'⟩, hnew⟩, rfl, ⟨htrig_f,
              noNonSetTrigger_of_same_shape hLaws hz' hcan_z (rawFrame_same_shape ⟨hmem, hkind⟩)⟩⟩, rfl⟩
      | setF spec rest =>
          rcases hf with ⟨hmem, hkind, hold_not⟩
          have hopen_old := canonical_carrier_openMembers hLaws hmem hcan_f
          have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
            hopen_old a (mem_toSortedList.mpr (Finset.mem_insert_of_mem ha))
          unfold liftTerm
          dsimp only
          by_cases htrig : (triggersCarrier spec newTerm || decide (newTerm ∈ rest)) = true
          · simp only [htrig, ↓reduceIte]
            let M : Finset (NormTerm H) := (openMembers spec newTerm).toFinset
            let items := toSortedList (rest ∪ M).val
            have hM_can : ∀ x ∈ M, IsCanonical laws x := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew (List.mem_toFinset.mp hx)).1
            have hM_open : ∀ x ∈ M, openMembers spec x = [x] := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew (List.mem_toFinset.mp hx)).2
            have hrest_can : ∀ x ∈ rest, IsCanonical laws x := fun x hx =>
              isCanonicalList_iff.mp hcan_f.1 x (mem_toSortedList.mpr (Finset.mem_insert_of_mem hx))
            have hnorm_set : normFrame laws (.setF spec rest) newTerm = wrapCarrier spec items := by
              simp only [normFrame, normApp, findCarrier_of_mem hLaws hmem,
                canonicalizeMembers_set_cons spec hkind hopen_rest newTerm, items, M]
            have hcard_set : max rest.card M.card ≤ items.length := by
              rw [length_toSortedList]
              exact set_card_union_le rest M
            rw [guarded_if_collapses spec items (max rest.card M.card) hcard_set]
            cases hcol : collapses spec (toSortedList (rest ∪ (openMembers spec newTerm).toFinset).val) with
            | true =>
              simp only [↓reduceIte]
              have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
                cases hi : items with
                | nil =>
                    change collapses spec items = true at hcol
                    rw [hi] at hcol
                    simp only [collapses, Option.isSome_iff_exists] at hcol
                    rcases hcol with ⟨u, hu⟩
                    simp only [wrapCarrier, hu]
                    exact isCanonical_unit hLaws hmem hu
                | cons x xs =>
                    cases xs with
                    | nil =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol
                        simp only [collapses] at hcol
                        simp only [wrapCarrier, hcol, ↓reduceIte]
                        have hx_mem : x ∈ rest ∪ M := by
                          have : x ∈ (rest ∪ M).val := by
                            rw [← mem_toSortedList]; change x ∈ items; rw [hi]; simp
                          exact this
                        rcases Finset.mem_union.mp hx_mem with hx | hx
                        · exact hrest_can x hx
                        · exact hM_can x hx
                    | cons _ _ =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol; cases hcol
              obtain ⟨hpre, heq⟩ := ih hroot hz' hwrap_can
              refine ⟨hpre, ?_⟩
              rw [heq]
              simp only [normPlug, hnorm_set]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcol_f : collapses spec items = false := hcol
              have hsub : (insert oldTerm rest \ {oldTerm}) ∪ M = rest ∪ M := by
                ext x
                simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
                  Finset.mem_singleton]
                constructor
                · rintro (⟨rfl | hx, hne⟩ | hx)
                  · exact absurd rfl hne
                  · exact Or.inl hx
                  · exact Or.inr hx
                · rintro (hx | hx)
                  · exact Or.inl ⟨Or.inr hx, fun heq => hold_not (heq ▸ hx)⟩
                  · exact Or.inr hx
              have hopenFin : openFinset spec M = M := by
                ext y
                simp only [mem_openFinset]
                constructor
                · rintro ⟨x, hx, hy⟩
                  rw [hM_open x hx, List.mem_singleton] at hy
                  subst hy; exact hx
                · intro hy
                  exact ⟨y, hy, by rw [hM_open y hy]; exact List.mem_singleton_self y⟩
              have hnorm_edit :
                  normEditTerm laws (.set spec (insert oldTerm rest) {oldTerm} M) =
                    rawEditTerm (.set spec (insert oldTerm rest) {oldTerm} M) := by
                simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
                rw [canonicalizeMembers_set_step spec hkind (fun a ha => hopen_old a (mem_toSortedList.mpr ha)),
                  hopenFin, hsub, wrapCarrier_of_not_collapses hcol_f]
              have hshape :
                  ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
                    rawFrame (.setF spec rest) oldTerm = .app spec'.head xs₁ ∧
                    rawEditTerm (.set spec (insert oldTerm rest) {oldTerm} M) = .app spec'.head xs₂ :=
                ⟨spec, hmem, _, _, rfl, rfl⟩
              refine ⟨⟨⟨hroot, hz', ⟨hmem, hkind, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                hM_can⟩⟩, hnorm_edit,
                noNonSetTrigger_of_same_shape hLaws hz' hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
              simp only [normPlug, hnorm_set, rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
              exact congrArg (fun s => normPlug laws z (.app spec.head (toSortedList s.val))) hsub
          · simp only [htrig]
            have htrig_f : nonSetFrameClean laws (.setF spec rest) newTerm := by
              have h0 := Bool.eq_false_iff.mpr htrig
              simp only [Bool.or_eq_false_iff] at h0
              exact h0.1
            refine ⟨⟨⟨hroot, ⟨⟨hmem, hkind, hold_not⟩, hz'⟩, hnew⟩, rfl, ⟨htrig_f,
              noNonSetTrigger_of_same_shape hLaws hz' hcan_z
                (rawFrame_same_shape ⟨hmem, hkind, hold_not⟩)⟩⟩, rfl⟩
      | vecF spec l r =>
          rcases hf with ⟨hmem, hkind⟩
          have hopen_old := canonical_carrier_openMembers hLaws hmem hcan_f
          have hopen_l : ∀ a ∈ l, openMembers spec a = [a] := fun a ha => hopen_old a (by simp [ha])
          have hopen_r : ∀ a ∈ r, openMembers spec a = [a] := fun a ha => hopen_old a (by simp [ha])
          unfold liftTerm
          dsimp only
          by_cases htrig : triggersCarrier spec newTerm = true
          · simp only [htrig, ↓reduceIte]
            let repl := openMembers spec newTerm
            let items := l ++ repl ++ r
            have hrepl_can : ∀ x ∈ repl, IsCanonical laws x := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew hx).1
            have hrepl_open : ∀ x ∈ repl, openMembers spec x = [x] := fun x hx =>
              (openMembers_idempotent_of_canonical hLaws hmem hnew hx).2
            have hl_can : ∀ x ∈ l, IsCanonical laws x := fun x hx =>
              isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
            have hr_can : ∀ x ∈ r, IsCanonical laws x := fun x hx =>
              isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
            have hnorm_vec : normFrame laws (.vecF spec l r) newTerm = wrapCarrier spec items := by
              simp only [normFrame, normApp, findCarrier_of_mem hLaws hmem,
                canonicalizeMembers_vec_frame spec hkind hopen_l hopen_r newTerm, items, repl]
            have hlen_vec : l.length + repl.length + r.length ≤ items.length := by
              simp only [items, List.length_append]
              omega
            rw [guarded_if_collapses spec items (l.length + repl.length + r.length) hlen_vec]
            cases hcol : collapses spec (l ++ openMembers spec newTerm ++ r) with
            | true =>
              simp only [↓reduceIte]
              have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
                cases hi : items with
                | nil =>
                    change collapses spec items = true at hcol
                    rw [hi] at hcol
                    simp only [collapses, Option.isSome_iff_exists] at hcol
                    rcases hcol with ⟨u, hu⟩
                    simp only [wrapCarrier, hu]
                    exact isCanonical_unit hLaws hmem hu
                | cons x xs =>
                    cases xs with
                    | nil =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol
                        simp only [collapses] at hcol
                        simp only [wrapCarrier, hcol, ↓reduceIte]
                        have hx_mem : x ∈ l ++ repl ++ r := by change x ∈ items; rw [hi]; simp
                        simp only [List.mem_append] at hx_mem
                        rcases hx_mem with (hx | hx) | hx
                        · exact hl_can x hx
                        · exact hrepl_can x hx
                        · exact hr_can x hx
                    | cons _ _ =>
                        change collapses spec items = true at hcol
                        rw [hi] at hcol; cases hcol
              obtain ⟨hpre, heq⟩ := ih hroot hz' hwrap_can
              refine ⟨hpre, ?_⟩
              rw [heq]
              simp only [normPlug, hnorm_vec]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcol_f : collapses spec items = false := hcol
              have hslice : applyVecSlice (l ++ [oldTerm] ++ r) l.length 1 repl = items := by
                unfold applyVecSlice
                have htake : (l ++ [oldTerm] ++ r).take l.length = l := by
                  rw [List.append_assoc, List.take_left]
                have hdrop : (l ++ [oldTerm] ++ r).drop (l.length + 1) = r := by
                  have hlen : (l ++ [oldTerm]).length = l.length + 1 := by simp
                  rw [← hlen, List.drop_left]
                rw [htake, hdrop]
              have hnorm_edit :
                  normEditTerm laws (.vec spec (l ++ [oldTerm] ++ r) l.length 1 repl) =
                    rawEditTerm (.vec spec (l ++ [oldTerm] ++ r) l.length 1 repl) := by
                simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
                rw [canonicalizeMembers_vec_step spec hkind _ _ hopen_old,
                  flatMap_openMembers_eq_self spec hrepl_open, hslice,
                  wrapCarrier_of_not_collapses hcol_f]
              have hshape :
                  ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
                    rawFrame (.vecF spec l r) oldTerm = .app spec'.head xs₁ ∧
                    rawEditTerm (.vec spec (l ++ [oldTerm] ++ r) l.length 1 repl) = .app spec'.head xs₂ :=
                ⟨spec, hmem, _, _, rfl, rfl⟩
              refine ⟨⟨⟨hroot, hz', ⟨hmem, hkind, by simp, hrepl_can⟩⟩, hnorm_edit,
                noNonSetTrigger_of_same_shape hLaws hz' hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
              simp only [normPlug, hnorm_vec, rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
              exact congrArg (fun l' => normPlug laws z (.app spec.head l')) hslice
          · simp only [htrig]
            have htrig_f : nonSetFrameClean laws (.vecF spec l r) newTerm :=
              Bool.eq_false_iff.mpr htrig
            refine ⟨⟨⟨hroot, ⟨⟨hmem, hkind⟩, hz'⟩, hnew⟩, rfl, ⟨htrig_f,
              noNonSetTrigger_of_same_shape hLaws hz' hcan_z (rawFrame_same_shape ⟨hmem, hkind⟩)⟩⟩, rfl⟩

theorem liftLocalEdit_sound {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {root : NormTerm H} (hRoot : IsCanonical laws root)
    {m : Move H} (hm : ValidMove laws root m) :
    PreLifted laws root (liftLocalEdit laws m) ∧
      normPlug laws (liftLocalEdit laws m).zipper
        (rawEditTerm (liftLocalEdit laws m).edit) = applyNormMove laws m := by
  rcases hm with ⟨hroot, hz, hedit⟩
  have hcan_old : IsCanonical laws (oldTermOf m.edit) := by
    rw [← hroot] at hRoot
    exact isCanonical_of_rawPlug hRoot
  have hcan_z : IsCanonical laws (rawPlug m.zipper (oldTermOf m.edit)) := by
    rw [hroot]; exact hRoot
  cases he : m.edit with
  | term oldTerm newTerm =>
      rw [he] at hroot hz hedit
      simp only [oldTermOf] at hroot hz
      simpa only [liftLocalEdit, he, applyNormMove, normEditTerm] using
        liftTerm_sound hLaws hRoot hroot hz hedit
  | bag spec B T M =>
      rw [he] at hroot hz hedit hcan_old hcan_z
      rcases hedit with ⟨hmem, hkind, hTB, hM_can⟩
      have hopen_B : ∀ a ∈ B, openMembers spec a = [a] := fun a ha =>
        canonical_carrier_openMembers hLaws hmem hcan_old a (mem_toSortedList.mpr ha)
      have hB_can : ∀ a ∈ B, IsCanonical laws a := fun a ha =>
        isCanonicalList_iff.mp hcan_old.1 a (mem_toSortedList.mpr ha)
      let M' := openMultiset spec M
      let items := toSortedList (B - T + M')
      have hM'_can : ∀ x ∈ M', IsCanonical laws x := by
        intro x hx
        rcases (mem_openMultiset spec M x).mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hM_can t ht) hxt).1
      have hM'_open : ∀ x ∈ M', openMembers spec x = [x] := by
        intro x hx
        rcases (mem_openMultiset spec M x).mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hM_can t ht) hxt).2
      have hnorm_edit : normEditTerm laws (.bag spec B T M) = wrapCarrier spec items := by
        simp only [normEditTerm, normApp, findCarrier_of_mem hLaws hmem,
          canonicalizeMembers_bag_step spec hkind hopen_B, items, M']
      simp only [liftLocalEdit, he, applyNormMove, hnorm_edit]
      have hcard_bag : B.card - T.card + M'.card ≤ items.length := by
        simpa only [items, length_toSortedList] using bag_card_sub_add_le B T M'
      rw [guarded_if_collapses spec items (B.card - T.card + M'.card) hcard_bag]
      cases hcol : collapses spec (toSortedList (B - T + openMultiset spec M)) with
      | true =>
        simp only [↓reduceIte]
        have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
          cases hi : items with
          | nil =>
              change collapses spec items = true at hcol
              rw [hi] at hcol
              simp only [collapses, Option.isSome_iff_exists] at hcol
              rcases hcol with ⟨u, hu⟩
              simp only [wrapCarrier, hu]
              exact isCanonical_unit hLaws hmem hu
          | cons x xs =>
              cases xs with
              | nil =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol
                  simp only [collapses] at hcol
                  simp only [wrapCarrier, hcol, ↓reduceIte]
                  have hx_mem : x ∈ B - T + M' := by
                    rw [← mem_toSortedList]; change x ∈ items; rw [hi]; simp
                  rcases Multiset.mem_add.mp hx_mem with hx | hx
                  · exact hB_can x (Multiset.mem_of_le (Multiset.sub_le_self B T) hx)
                  · exact hM'_can x hx
              | cons _ _ =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol; cases hcol
        exact liftTerm_sound hLaws hRoot hroot hz hwrap_can
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcol_f : collapses spec items = false := hcol
        have hne : normEditTerm laws (.bag spec B T M') = rawEditTerm (.bag spec B T M') := by
          simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
          rw [canonicalizeMembers_bag_step spec hkind hopen_B,
            openMultiset_eq_self spec hM'_open, wrapCarrier_of_not_collapses hcol_f]
        have hshape :
            ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
              oldTermOf (.bag spec B T M) = .app spec'.head xs₁ ∧
              rawEditTerm (.bag spec B T M') = .app spec'.head xs₂ :=
          ⟨spec, hmem, _, _, rfl, rfl⟩
        refine ⟨⟨⟨hroot, hz, ⟨hmem, hkind, hTB, hM'_can⟩⟩, hne,
          noNonSetTrigger_of_same_shape hLaws hz hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
        simp only [rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
        rfl
  | set spec S T M =>
      rw [he] at hroot hz hedit hcan_old hcan_z
      rcases hedit with ⟨hmem, hkind, hTS, hM_can⟩
      have hopen_S : ∀ a ∈ S, openMembers spec a = [a] := fun a ha =>
        canonical_carrier_openMembers hLaws hmem hcan_old a (mem_toSortedList.mpr ha)
      have hS_can : ∀ a ∈ S, IsCanonical laws a := fun a ha =>
        isCanonicalList_iff.mp hcan_old.1 a (mem_toSortedList.mpr ha)
      let M' := openFinset spec M
      let items := toSortedList ((S \ T) ∪ M').val
      have hM'_can : ∀ x ∈ M', IsCanonical laws x := by
        intro x hx
        rcases (mem_openFinset spec M x).mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hM_can t ht) hxt).1
      have hM'_open : ∀ x ∈ M', openMembers spec x = [x] := by
        intro x hx
        rcases (mem_openFinset spec M x).mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hM_can t ht) hxt).2
      have hopenFin : openFinset spec M' = M' := by
        ext y
        simp only [mem_openFinset]
        constructor
        · rintro ⟨x, hx, hy⟩
          rw [hM'_open x hx, List.mem_singleton] at hy
          subst hy; exact hx
        · intro hy
          exact ⟨y, hy, by rw [hM'_open y hy]; exact List.mem_singleton_self y⟩
      have hnorm_edit : normEditTerm laws (.set spec S T M) = wrapCarrier spec items := by
        simp only [normEditTerm, normApp, findCarrier_of_mem hLaws hmem,
          canonicalizeMembers_set_step spec hkind hopen_S, items, M']
      simp only [liftLocalEdit, he, applyNormMove, hnorm_edit]
      have hcard_set : max (S.card - T.card) M'.card ≤ items.length := by
        rw [length_toSortedList]
        exact set_card_sdiff_union_le S T M'
      rw [guarded_if_collapses spec items (max (S.card - T.card) M'.card) hcard_set]
      cases hcol : collapses spec (toSortedList ((S \ T) ∪ openFinset spec M).val) with
      | true =>
        simp only [↓reduceIte]
        have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
          cases hi : items with
          | nil =>
              change collapses spec items = true at hcol
              rw [hi] at hcol
              simp only [collapses, Option.isSome_iff_exists] at hcol
              rcases hcol with ⟨u, hu⟩
              simp only [wrapCarrier, hu]
              exact isCanonical_unit hLaws hmem hu
          | cons x xs =>
              cases xs with
              | nil =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol
                  simp only [collapses] at hcol
                  simp only [wrapCarrier, hcol, ↓reduceIte]
                  have hx_mem : x ∈ (S \ T) ∪ M' := by
                    have : x ∈ ((S \ T) ∪ M').val := by
                      rw [← mem_toSortedList]; change x ∈ items; rw [hi]; simp
                    exact this
                  rcases Finset.mem_union.mp hx_mem with hx | hx
                  · exact hS_can x (Finset.mem_sdiff.mp hx).1
                  · exact hM'_can x hx
              | cons _ _ =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol; cases hcol
        exact liftTerm_sound hLaws hRoot hroot hz hwrap_can
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcol_f : collapses spec items = false := hcol
        have hne : normEditTerm laws (.set spec S T M') = rawEditTerm (.set spec S T M') := by
          simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
          rw [canonicalizeMembers_set_step spec hkind hopen_S, hopenFin,
            wrapCarrier_of_not_collapses hcol_f]
        have hshape :
            ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
              oldTermOf (.set spec S T M) = .app spec'.head xs₁ ∧
              rawEditTerm (.set spec S T M') = .app spec'.head xs₂ :=
          ⟨spec, hmem, _, _, rfl, rfl⟩
        refine ⟨⟨⟨hroot, hz, ⟨hmem, hkind, hTS, hM'_can⟩⟩, hne,
          noNonSetTrigger_of_same_shape hLaws hz hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
        simp only [rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
        rfl
  | vec spec xs i len repl =>
      rw [he] at hroot hz hedit hcan_old hcan_z
      rcases hedit with ⟨hmem, hkind, hlen, hrepl_can⟩
      have hopen_xs : ∀ a ∈ xs, openMembers spec a = [a] :=
        canonical_carrier_openMembers hLaws hmem hcan_old
      have hxs_can : ∀ a ∈ xs, IsCanonical laws a := isCanonicalList_iff.mp hcan_old.1
      let repl' := repl.flatMap (openMembers spec)
      let items := applyVecSlice xs i len repl'
      have hrepl'_can : ∀ x ∈ repl', IsCanonical laws x := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hrepl_can t ht) hxt).1
      have hrepl'_open : ∀ x ∈ repl', openMembers spec x = [x] := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
        exact (openMembers_idempotent_of_canonical hLaws hmem (hrepl_can t ht) hxt).2
      have hnorm_edit : normEditTerm laws (.vec spec xs i len repl) = wrapCarrier spec items := by
        simp only [normEditTerm, normApp, findCarrier_of_mem hLaws hmem,
          canonicalizeMembers_vec_step spec hkind i len hopen_xs, items, repl']
      simp only [liftLocalEdit, he, applyNormMove, hnorm_edit]
      have hlen_vec :
          min i xs.length + repl'.length + (xs.length - (i + len)) ≤ items.length := by
        rw [length_applyVecSlice]
      rw [guarded_if_collapses spec items
        (min i xs.length + repl'.length + (xs.length - (i + len))) hlen_vec]
      cases hcol : collapses spec (applyVecSlice xs i len (repl.flatMap (openMembers spec))) with
      | true =>
        simp only [↓reduceIte]
        have hwrap_can : IsCanonical laws (wrapCarrier spec items) := by
          cases hi : items with
          | nil =>
              change collapses spec items = true at hcol
              rw [hi] at hcol
              simp only [collapses, Option.isSome_iff_exists] at hcol
              rcases hcol with ⟨u, hu⟩
              simp only [wrapCarrier, hu]
              exact isCanonical_unit hLaws hmem hu
          | cons x xs' =>
              cases xs' with
              | nil =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol
                  simp only [collapses] at hcol
                  simp only [wrapCarrier, hcol, ↓reduceIte]
                  have hx_mem : x ∈ applyVecSlice xs i len repl' := by
                    change x ∈ items; rw [hi]; simp
                  simp only [applyVecSlice, List.mem_append] at hx_mem
                  rcases hx_mem with (hx | hx) | hx
                  · exact hxs_can x (List.mem_of_mem_take hx)
                  · exact hrepl'_can x hx
                  · exact hxs_can x (List.mem_of_mem_drop hx)
              | cons _ _ =>
                  change collapses spec items = true at hcol
                  rw [hi] at hcol; cases hcol
        exact liftTerm_sound hLaws hRoot hroot hz hwrap_can
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcol_f : collapses spec items = false := hcol
        have hne : normEditTerm laws (.vec spec xs i len repl') = rawEditTerm (.vec spec xs i len repl') := by
          simp only [normEditTerm, rawEditTerm, normApp, findCarrier_of_mem hLaws hmem]
          rw [canonicalizeMembers_vec_step spec hkind i len hopen_xs,
            flatMap_openMembers_eq_self spec hrepl'_open, wrapCarrier_of_not_collapses hcol_f]
        have hshape :
            ∃ spec' ∈ laws.carriers, ∃ xs₁ xs₂,
              oldTermOf (.vec spec xs i len repl) = .app spec'.head xs₁ ∧
              rawEditTerm (.vec spec xs i len repl') = .app spec'.head xs₂ :=
          ⟨spec, hmem, _, _, rfl, rfl⟩
        refine ⟨⟨⟨hroot, hz, ⟨hmem, hkind, hlen, hrepl'_can⟩⟩, hne,
          noNonSetTrigger_of_same_shape hLaws hz hcan_z (Or.inr (Or.inl hshape))⟩, ?_⟩
        simp only [rawEditTerm, wrapCarrier_of_not_collapses hcol_f]
        rfl

theorem noTriggerSpine_of_findSetCollision_none {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {z : Zipper H} {curOld curNew : NormTerm H}
    (hnonset : NoNonSetTrigger laws z curNew)
    (hfind : findSetCollision z curOld curNew = none) :
    NoTriggerSpine laws z curNew := by
  induction z generalizing curOld curNew with
  | nil => trivial
  | cons f z ih =>
      rcases hnonset with ⟨hf_ns, hz_ns⟩
      unfold findSetCollision at hfind
      by_cases hskip : (!(f.isSetF || z.any Frame.isSetF)) = true
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hskip
        rcases hskip with ⟨hf_notset, hz_noset⟩
        have hf_nt : triggersFrame laws f curNew = false := by
          cases f <;> first | exact hf_ns | (simp [Frame.isSetF] at hf_notset)
        exact ⟨hf_nt, ih hz_ns (findSetCollision_of_no_setF hz_noset (rawFrame f curOld) (rawFrame f curNew))⟩
      · simp only [hskip] at hfind
        cases f with
        | setF spec rest =>
            dsimp only at hfind
            by_cases hmem : curNew ∈ rest
            · simp [hmem] at hfind
            · simp only [hmem, ↓reduceIte] at hfind
              have hf_nt : triggersFrame laws (.setF spec rest) curNew = false := by
                change triggersCarrier spec curNew = false at hf_ns
                simp [triggersFrame, hf_ns, hmem]
              exact ⟨hf_nt, ih hz_ns hfind⟩
        | lamF | rigidF _ _ _ | bagF _ _ | vecF _ _ _ =>
            exact ⟨hf_ns, ih hz_ns hfind⟩

theorem noTriggerSpine_prefix_of_findSetCollision {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {pref zRest : Zipper H} {curNew : NormTerm H}
    (hnonset : NoNonSetTrigger laws (pref ++ zRest) curNew)
    (hpref : ∀ z₁ f z₂, pref = z₁ ++ f :: z₂ →
      match f with
      | .setF _ rest' => rawPlug z₁ curNew ∉ rest'
      | _ => True) :
    NoTriggerSpine laws pref curNew := by
  induction pref generalizing curNew with
  | nil => trivial
  | cons f pref ih =>
      rcases hnonset with ⟨hf_ns, hz_ns⟩
      have hf_nt : triggersFrame laws f curNew = false := by
        cases f with
        | setF spec rest =>
            have hnot : curNew ∉ rest := hpref [] (.setF spec rest) pref rfl
            change triggersCarrier spec curNew = false at hf_ns
            simp [triggersFrame, hf_ns, hnot]
        | lamF | rigidF _ _ _ | bagF _ _ | vecF _ _ _ => exact hf_ns
      refine ⟨hf_nt, ih hz_ns ?_⟩
      intro z₁ f' z₂ heq
      exact hpref (f :: z₁) f' z₂ (by simp [heq])

theorem isCanonical_rawEditTerm_of_preLifted {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {root : NormTerm H} (hRoot : IsCanonical laws root) {m : Move H}
    (hpre : PreLifted laws root m) :
    IsCanonical laws (rawEditTerm m.edit) := by
  have hcan_old : IsCanonical laws (oldTermOf m.edit) := by
    rw [← hpre.valid.root_eq] at hRoot
    exact isCanonical_of_rawPlug hRoot
  have hnorm_eq := hpre.norm_edit_eq_raw
  have hedit := hpre.valid.edit_valid
  cases he : m.edit with
  | term _ newTerm =>
      rw [he] at hedit
      exact hedit
  | bag spec B T M =>
      rw [he] at hedit hcan_old hnorm_eq
      rcases hedit with ⟨_, _, _, hM_can⟩
      have hB_can : ∀ a ∈ B, IsCanonical laws a := fun a ha =>
        isCanonicalList_iff.mp hcan_old.1 a (mem_toSortedList.mpr ha)
      refine ⟨isCanonicalList_iff.mpr ?_, hnorm_eq⟩
      intro x hx
      rcases Multiset.mem_add.mp (mem_toSortedList.mp hx) with hxBT | hxM
      · exact hB_can x (Multiset.mem_of_le (Multiset.sub_le_self B T) hxBT)
      · exact hM_can x hxM
  | set spec S T M =>
      rw [he] at hedit hcan_old hnorm_eq
      rcases hedit with ⟨_, _, _, hM_can⟩
      have hS_can : ∀ a ∈ S, IsCanonical laws a := fun a ha =>
        isCanonicalList_iff.mp hcan_old.1 a (mem_toSortedList.mpr ha)
      refine ⟨isCanonicalList_iff.mpr ?_, hnorm_eq⟩
      intro x hx
      have hx' : x ∈ (S \ T) ∪ M := mem_toSortedList.mp hx
      rcases Finset.mem_union.mp hx' with hxST | hxM
      · exact hS_can x (Finset.mem_sdiff.mp hxST).1
      · exact hM_can x hxM
  | vec spec xs i len repl =>
      rw [he] at hedit hcan_old hnorm_eq
      rcases hedit with ⟨_, _, _, hrepl_can⟩
      have hxs_can : ∀ a ∈ xs, IsCanonical laws a := isCanonicalList_iff.mp hcan_old.1
      refine ⟨isCanonicalList_iff.mpr ?_, hnorm_eq⟩
      intro x hx
      simp only [applyVecSlice, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hxs_can x (List.mem_of_mem_take hx)
      · exact hrepl_can x hx
      · exact hxs_can x (List.mem_of_mem_drop hx)

theorem isCanonical_rawPlug_of_noTrigger {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {z : Zipper H} {old t : NormTerm H}
    (hz : ZipperValid laws z old) (hcan_root : IsCanonical laws (rawPlug z old))
    (hcan_t : IsCanonical laws t) (hnt : NoTriggerSpine laws z t) :
    IsCanonical laws (rawPlug z t) := by
  induction z generalizing old t with
  | nil => exact hcan_t
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      rcases hnt with ⟨hnt_f, hnt_z⟩
      have hcan_f := isCanonical_step_of_rawPlug hcan_root
      have hcan_ft : IsCanonical laws (rawFrame f t) := by
        have hnorm := normFrame_eq_rawFrame_of_not_triggers hLaws hf hcan_f hnt_f
        cases f with
        | lamF => exact hcan_t
        | rigidF h l r =>
            refine ⟨isCanonicalList_iff.mpr ?_, hnorm⟩
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | hx
            · exact isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
            · exact hcan_t
            · exact isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
        | bagF spec rest =>
            refine ⟨isCanonicalList_iff.mpr ?_, ?_⟩
            · intro x hx
              rcases Multiset.mem_cons.mp (mem_toSortedList.mp hx) with rfl | hx'
              · exact hcan_t
              · exact isCanonicalList_iff.mp hcan_f.1 x
                  (mem_toSortedList.mpr (Multiset.mem_cons_of_mem hx'))
            · have hopen_old := canonical_carrier_openMembers hLaws hf.1 hcan_f
              have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
                hopen_old a (mem_toSortedList.mpr (Multiset.mem_cons_of_mem ha))
              have hopen_t := openMembers_eq_singleton_iff spec t hnt_f
              simp only [normFrame, rawFrame, normApp, findCarrier_of_mem hLaws hf.1] at hnorm ⊢
              rw [canonicalizeMembers_bag_cons spec hf.2 hopen_rest t] at hnorm
              have hcm : canonicalizeMembers spec (toSortedList (t ::ₘ rest)) =
                  toSortedList (rest + (openMembers spec t : Multiset (NormTerm H))) := by
                unfold canonicalizeMembers
                rw [hf.2]
                dsimp only
                congr 1
                rw [flatMap_coe_eq_openMultiset, coe_toSortedList, openMultiset_cons,
                  openMultiset_eq_self spec hopen_rest, add_comm]
              rw [hcm]
              exact hnorm
        | setF spec rest =>
            simp only [triggersFrame, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnt_f
            refine ⟨isCanonicalList_iff.mpr ?_, ?_⟩
            · intro x hx
              have hx' : x ∈ insert t rest := mem_toSortedList.mp hx
              rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact hcan_t
              · exact isCanonicalList_iff.mp hcan_f.1 x
                  (mem_toSortedList.mpr (Finset.mem_insert_of_mem hx''))
            · have hopen_old := canonical_carrier_openMembers hLaws hf.1 hcan_f
              have hopen_rest : ∀ a ∈ rest, openMembers spec a = [a] := fun a ha =>
                hopen_old a (mem_toSortedList.mpr (Finset.mem_insert_of_mem ha))
              have hopen_t := openMembers_eq_singleton_iff spec t hnt_f.1
              simp only [normFrame, rawFrame, normApp, findCarrier_of_mem hLaws hf.1] at hnorm ⊢
              rw [canonicalizeMembers_set_cons spec hf.2.1 hopen_rest t] at hnorm
              have hcm : canonicalizeMembers spec (toSortedList (insert t rest).val) =
                  toSortedList (rest ∪ (openMembers spec t).toFinset).val := by
                unfold canonicalizeMembers
                rw [hf.2.1]
                dsimp only
                have hfin : ((toSortedList (insert t rest).val).flatMap (openMembers spec)).toFinset =
                    rest ∪ (openMembers spec t).toFinset := by
                  ext y
                  simp only [List.mem_toFinset, List.mem_flatMap, mem_toSortedList, Finset.mem_val,
                    Finset.mem_insert, Finset.mem_union]
                  constructor
                  · rintro ⟨x, rfl | hx, hy⟩
                    · exact Or.inr hy
                    · rw [hopen_rest x hx, List.mem_singleton] at hy
                      subst hy; exact Or.inl hx
                  · rintro (hy | hy)
                    · exact ⟨y, Or.inr hy, by rw [hopen_rest y hy]; exact List.mem_singleton_self y⟩
                    · exact ⟨t, Or.inl rfl, hy⟩
                rw [hfin]
              rw [hcm]
              exact hnorm
        | vecF spec l r =>
            refine ⟨isCanonicalList_iff.mpr ?_, hnorm⟩
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hx | rfl) | hx
            · exact isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
            · exact hcan_t
            · exact isCanonicalList_iff.mp hcan_f.1 x (by simp [hx])
      exact ih hz' hcan_root hcan_ft hnt_z

theorem liftSetCollisions_sound {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {root : NormTerm H} (hRoot : IsCanonical laws root)
    (m : Move H) (hpre : PreLifted laws root m) :
    LiftedClean laws root (liftSetCollisions laws m) ∧
      applyRawMove (liftSetCollisions laws m) = normPlug laws m.zipper (rawEditTerm m.edit) := by
  fun_induction liftSetCollisions laws m with
  | case1 m hno =>
      have hnoset : m.zipper.any Frame.isSetF = false := by
        rw [← zipperHasSetF_eq_any]
        simpa only [Bool.not_eq_true'] using hno
      have hfind : findSetCollision m.zipper (oldTermOf m.edit) (rawEditTerm m.edit) = none :=
        findSetCollision_of_no_setF hnoset _ _
      have hnt : NoTriggerSpine laws m.zipper (rawEditTerm m.edit) :=
        noTriggerSpine_of_findSetCollision_none hpre.no_nonset hfind
      have hcan_z : IsCanonical laws (rawPlug m.zipper (oldTermOf m.edit)) := by
        rw [hpre.valid.root_eq]; exact hRoot
      refine ⟨⟨hpre.valid, hpre.norm_edit_eq_raw, hnt⟩, ?_⟩
      exact (normPlug_eq_rawPlug_of_noTrigger hLaws hpre.valid.zipper_valid hcan_z hnt).symm
  | case2 m _ hfind =>
      have hnt : NoTriggerSpine laws m.zipper (rawEditTerm m.edit) :=
        noTriggerSpine_of_findSetCollision_none hpre.no_nonset hfind
      have hcan_z : IsCanonical laws (rawPlug m.zipper (oldTermOf m.edit)) := by
        rw [hpre.valid.root_eq]; exact hRoot
      refine ⟨⟨hpre.valid, hpre.norm_edit_eq_raw, hnt⟩, ?_⟩
      exact (normPlug_eq_rawPlug_of_noTrigger hLaws hpre.valid.zipper_valid hcan_z hnt).symm
  | case3 m _ spec rest zAbove memberOld memberNew hfind m' hdec ih =>
      obtain ⟨_, _, pref, hsplit, hmo, hmn, hpref_no⟩ := findSetCollision_props hfind
      have hnonset_split : NoNonSetTrigger laws (pref ++ (.setF spec rest :: zAbove)) (rawEditTerm m.edit) :=
        hsplit ▸ hpre.no_nonset
      have hnt_pref : NoTriggerSpine laws pref (rawEditTerm m.edit) :=
        noTriggerSpine_prefix_of_findSetCollision hnonset_split hpref_no
      have hz_split : ZipperValid laws (pref ++ (.setF spec rest :: zAbove)) (oldTermOf m.edit) :=
        hsplit ▸ hpre.valid.zipper_valid
      obtain ⟨hz_pref, hz_rest⟩ := zipperValid_append.mp hz_split
      have hroot_split : rawPlug (.setF spec rest :: zAbove) memberOld = root := by
        rw [hmo, ← rawPlug_append, ← hsplit]
        exact hpre.valid.root_eq
      have hcan_pref_root : IsCanonical laws (rawPlug pref (oldTermOf m.edit)) := by
        rw [← hroot_split, hmo] at hRoot
        exact isCanonical_of_rawPlug hRoot
      have hcan_rawEdit : IsCanonical laws (rawEditTerm m.edit) :=
        isCanonical_rawEditTerm_of_preLifted hRoot hpre
      have hcan_mN : IsCanonical laws memberNew := by
        rw [hmn]
        exact isCanonical_rawPlug_of_noTrigger hLaws hz_pref hcan_pref_root hcan_rawEdit hnt_pref
      have hz_above : ZipperValid laws (.setF spec rest :: zAbove) memberOld := by
        rw [hmo]; exact hz_rest
      obtain ⟨hpre', hnorm'⟩ := liftTerm_sound hLaws hRoot hroot_split hz_above hcan_mN
      obtain ⟨hclean, hraw_eq⟩ := ih hpre'
      refine ⟨hclean, ?_⟩
      rw [hraw_eq, hnorm', hsplit, normPlug_append, hmn,
        normPlug_eq_rawPlug_of_noTrigger hLaws hz_pref hcan_pref_root hnt_pref]

/-- Exact spine-ascent lifting soundness: for any valid move `m` on a canonical `root`, lifting
`m` to `m' = liftMove laws m` preserves the focused root, eliminates all triggers above `m'`,
and satisfies `applyNormMove laws m = applyRawMove (liftMove laws m)` with zero further
normalization above `m'.zipper`. -/
theorem normPlug_eq_plug_lifted {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {root : NormTerm H} (hRoot : IsCanonical laws root)
    {m : Move H} (hm : ValidMove laws root m) :
    LiftedClean laws root (liftMove laws m) ∧
      applyNormMove laws m = applyRawMove (liftMove laws m) := by
  obtain ⟨hpre, hnorm⟩ := liftLocalEdit_sound hLaws hRoot hm
  obtain ⟨hclean, hraw⟩ := liftSetCollisions_sound hLaws hRoot (liftLocalEdit laws m) hpre
  exact ⟨hclean, by unfold liftMove; rw [← hnorm, hraw]⟩

end ZippersAndLifting

/-! ## Section 3: ZipperLexDelta comparison theorem and streaming minimum successor -/

section ZipperDeltaComparison

/-- Local direction of a lifted edit `e` relative to its own original subterm `oldTermOf e`,
computed without materializing any collection or plugging up any zipper. -/
def editDirection {H : Type*} [LinearOrder H] : LocalEdit H → Ordering
  | .term oldTerm newTerm => termCmp newTerm oldTerm
  | .bag _ B T M => bagDeltaCmp B T M 0 0
  | .set _ S T M => setDeltaCmp S T M ∅ ∅
  | .vec _ xs i len repl => listCmpWithCommonSuffix repl ((xs.drop i).take len) (xs.drop (i + len))

theorem editDirection_eq_termCmp {H : Type*} [LinearOrder H] {laws : NormLaws H}
    {e : LocalEdit H} (he : EditValid laws e) :
    editDirection e = termCmp (rawEditTerm e) (oldTermOf e) := by
  cases e with
  | term oldTerm newTerm => rfl
  | bag spec B T M =>
      rcases he with ⟨_, _, hTB, _⟩
      simp only [editDirection, rawEditTerm, oldTermOf, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
      rw [bagDeltaCmp_eq_listCmp hTB (Multiset.zero_le B)]
      simp
  | set spec S T M =>
      simp only [editDirection, rawEditTerm, oldTermOf, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
      rw [setDeltaCmp_eq_listCmp]
      simp
  | vec spec xs i len repl =>
      simp only [editDirection, rawEditTerm, oldTermOf, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
      rw [listCmpWithCommonSuffix_eq]
      have hnoop := applyVecSlice_noop xs i len
      conv_rhs => arg 2; rw [← hnoop]
      unfold applyVecSlice
      rw [List.append_assoc, List.append_assoc, listCmp_append_left]

/-- Every frame along a valid zipper focusing on the original subterm of a canonical root
satisfies `triggersFrame = false`. -/
theorem noTriggerSpine_of_validZipper {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {z : Zipper H} {old : NormTerm H}
    (hz : ZipperValid laws z old) (hcan : IsCanonical laws (rawPlug z old)) :
    NoTriggerSpine laws z old := by
  induction z generalizing old with
  | nil => trivial
  | cons f z ih =>
      rcases hz with ⟨hf, hz'⟩
      have hcan_f := isCanonical_step_of_rawPlug hcan
      have hf_nt : triggersFrame laws f old = false := by
        cases f with
        | lamF => rfl
        | rigidF h l r =>
            change findCarrier laws h = none at hf
            simp only [triggersFrame]
            cases hl : l.isEmpty with
            | false => rfl
            | true =>
                cases hr : r.isEmpty with
                | false => rfl
                | true =>
                    simp only [Bool.true_and]
                    have hl_nil : l = [] := List.isEmpty_iff.mp hl
                    have hr_nil : r = [] := List.isEmpty_iff.mp hr
                    subst hl_nil; subst hr_nil
                    cases old with
                    | app inner xs =>
                        cases xs with
                        | cons x xs' =>
                            cases xs' with
                            | nil =>
                                have hnorm := hcan_f.2
                                simp only [List.nil_append, List.append_nil, normApp, hf] at hnorm
                                cases hc : isCancel laws h inner with
                                | false => exact hc
                                | true =>
                                    simp only [hc, ↓reduceIte] at hnorm
                                    have hweq : termWeight x = termWeight (.app h [.app inner [x]]) :=
                                      congrArg termWeight hnorm
                                    have hw1 := termWeight_lt_app inner (x := x) (xs := [x]) List.mem_cons_self
                                    have hw2 := termWeight_lt_app h (x := .app inner [x]) (xs := [.app inner [x]])
                                      List.mem_cons_self
                                    omega
                            | cons _ _ => rfl
                        | nil => rfl
                    | atom _ | bvar _ | lam _ => rfl
        | bagF spec rest =>
            have hopen := canonical_carrier_openMembers hLaws hf.1 hcan_f old
              (mem_toSortedList.mpr (Multiset.mem_cons_self old rest))
            unfold triggersFrame triggersCarrier
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
            have hnu : spec.unit ≠ some old := by
              intro hu; unfold openMembers at hopen; simp [hu] at hopen
            refine ⟨hnu, ?_⟩
            cases hfl : spec.flatten with
            | false => exact Or.inl rfl
            | true =>
                right
                cases old with
                | app h' cs =>
                    simp only [decide_eq_false_iff_not]
                    intro hh'
                    subst hh'
                    unfold openMembers at hopen
                    simp only [hnu, ↓reduceIte, hfl] at hopen
                    exact app_not_eq_singleton_self spec.head cs hopen
                | atom _ | bvar _ | lam _ => rfl
        | setF spec rest =>
            rcases hf with ⟨hmem, _, hold_not⟩
            have hopen := canonical_carrier_openMembers hLaws hmem hcan_f old
              (mem_toSortedList.mpr (Finset.mem_insert_self old rest))
            unfold triggersFrame triggersCarrier
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
            have hnu : spec.unit ≠ some old := by
              intro hu; unfold openMembers at hopen; simp [hu] at hopen
            refine ⟨⟨hnu, ?_⟩, hold_not⟩
            cases hfl : spec.flatten with
            | false => exact Or.inl rfl
            | true =>
                right
                cases old with
                | app h' cs =>
                    simp only [decide_eq_false_iff_not]
                    intro hh'
                    subst hh'
                    unfold openMembers at hopen
                    simp only [hnu, ↓reduceIte, hfl] at hopen
                    exact app_not_eq_singleton_self spec.head cs hopen
                | atom _ | bvar _ | lam _ => rfl
        | vecF spec l r =>
            have hopen := canonical_carrier_openMembers hLaws hf.1 hcan_f old (by simp)
            unfold triggersFrame triggersCarrier
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
            have hnu : spec.unit ≠ some old := by
              intro hu; unfold openMembers at hopen; simp [hu] at hopen
            refine ⟨hnu, ?_⟩
            cases hfl : spec.flatten with
            | false => exact Or.inl rfl
            | true =>
                right
                cases old with
                | app h' cs =>
                    simp only [decide_eq_false_iff_not]
                    intro hh'
                    subst hh'
                    unfold openMembers at hopen
                    simp only [hnu, ↓reduceIte, hfl] at hopen
                    exact app_not_eq_singleton_self spec.head cs hopen
                | atom _ | bvar _ | lam _ => rfl
      exact ⟨hf_nt, ih hz' hcan⟩

/-- Local edit direction matches the plugged comparison against the untouched original subtree
along any clean non-triggering path `p` — without building the subtree! -/
theorem editDirection_eq_plugPath_cmp {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {p : List (Frame H)} {e : LocalEdit H}
    (hz : ZipperValid laws p.reverse (oldTermOf e))
    (hcan : IsCanonical laws (plugPath p (oldTermOf e)))
    (he : EditValid laws e)
    (hnt : NoTriggerSpine laws p.reverse (rawEditTerm e)) :
    editDirection e = termCmp (plugPath p (rawEditTerm e)) (plugPath p (oldTermOf e)) := by
  have hcan' : IsCanonical laws (rawPlug p.reverse (oldTermOf e)) := by
    rw [rawPlug_eq_plugPath_reverse, List.reverse_reverse]; exact hcan
  have hnt_old : NoTriggerSpine laws p.reverse (oldTermOf e) :=
    noTriggerSpine_of_validZipper hLaws hz hcan'
  rw [termCmp_plugPath_eq_of_noTrigger hnt hnt_old]
  exact editDirection_eq_termCmp he

theorem carrier_eq_of_head_eq {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {spec₁ spec₂ : CarrierSpec H}
    (h₁ : spec₁ ∈ laws.carriers) (h₂ : spec₂ ∈ laws.carriers)
    (hhead : spec₁.head = spec₂.head) : spec₁ = spec₂ := by
  have hf₁ := findCarrier_of_mem hLaws h₁
  have hf₂ := findCarrier_of_mem hLaws h₂
  rw [hhead] at hf₁
  rw [hf₁] at hf₂
  exact Option.some.inj hf₂

/-- Compare a canonical term `t` against a local edit `e` with `O(1)` constructor-tag and head
fast-path dispatch before ever touching any carrier collection. -/
def cmpTermVsEdit {H : Type*} [LinearOrder H] (t : NormTerm H) (e : LocalEdit H) : Ordering :=
  match e with
  | .term _ t₂ => termCmp t t₂
  | .bag spec B T M =>
      match t with
      | .atom _ | .bvar _ | .lam _ => .lt
      | .app h' xs' =>
          match cmpOfLT h' spec.head with
          | .eq => listTermCmp xs' (toSortedList (B - T + M))
          | o => o
  | .set spec S T M =>
      match t with
      | .atom _ | .bvar _ | .lam _ => .lt
      | .app h' xs' =>
          match cmpOfLT h' spec.head with
          | .eq => listTermCmp xs' (toSortedList ((S \ T) ∪ M).val)
          | o => o
  | .vec spec xs i len r =>
      match t with
      | .atom _ | .bvar _ | .lam _ => .lt
      | .app h' xs' =>
          match cmpOfLT h' spec.head with
          | .eq => listTermCmp xs' (applyVecSlice xs i len r)
          | o => o

theorem cmpTermVsEdit_eq_termCmp {H : Type*} [LinearOrder H] (t : NormTerm H) (e : LocalEdit H) :
    cmpTermVsEdit t e = termCmp t (rawEditTerm e) := by
  cases e with
  | term _ _ => rfl
  | bag spec B T M =>
      cases t with
      | atom _ | bvar _ | lam _ => rfl
      | app h' xs' => rfl
  | set spec S T M =>
      cases t with
      | atom _ | bvar _ | lam _ => rfl
      | app h' xs' => rfl
  | vec spec xs i len r =>
      cases t with
      | atom _ | bvar _ | lam _ => rfl
      | app h' xs' => rfl

/-- Compare a list `xs` against `l ++ [hole] ++ r` left-to-right, invoking `cmpHole` only if
`xs` matches all of `l` and reaches the hole position. -/
def cmpListVsHole {H : Type*} [LinearOrder H] (cmpHole : NormTerm H → Ordering) :
    List (NormTerm H) → List (NormTerm H) → List (NormTerm H) → Ordering
  | [], _ :: _, _ => .lt
  | x :: xs, a :: l, r =>
      match termCmp x a with
      | .eq => cmpListVsHole cmpHole xs l r
      | o => o
  | [], [], _ => .lt
  | x :: xs, [], r =>
      match cmpHole x with
      | .eq => listTermCmp xs r
      | o => o

theorem cmpListVsHole_eq_listTermCmp {H : Type*} [LinearOrder H]
    {cmpHole : NormTerm H → Ordering} {hole : NormTerm H}
    (hcmp : ∀ x, cmpHole x = termCmp x hole)
    (xs l r : List (NormTerm H)) :
    cmpListVsHole cmpHole xs l r = listTermCmp xs (l ++ [hole] ++ r) := by
  induction l generalizing xs with
  | nil =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          simp only [cmpListVsHole, List.nil_append, List.singleton_append, listTermCmp, hcmp x]
  | cons a l ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          simp only [cmpListVsHole, List.cons_append, listTermCmp]
          cases termCmp x a <;> simp [ih]

/-- Compare a canonical term `t` against a descendant edit `(p, e)` lazily from the outside in:
checks constructor tag and head in `O(1)` before ever touching `(p', e)`, descends directly
through `lamF`, and compares prefix `l` left-to-right for `rigidF`/`vecF` before evaluating the
hole. -/
def cmpTermVsPath {H : Type*} [LinearOrder H] (t : NormTerm H) :
    List (Frame H) → LocalEdit H → Ordering
  | [], e => cmpTermVsEdit t e
  | f :: p', e =>
      match f with
      | .lamF =>
          match t with
          | .atom _ | .bvar _ => .lt
          | .lam b => cmpTermVsPath b p' e
          | .app _ _ => .gt
      | .rigidF h l r =>
          match t with
          | .atom _ | .bvar _ | .lam _ => .lt
          | .app h' xs =>
              match cmpOfLT h' h with
              | .eq => cmpListVsHole (fun x => cmpTermVsPath x p' e) xs l r
              | o => o
      | .vecF spec l r =>
          match t with
          | .atom _ | .bvar _ | .lam _ => .lt
          | .app h' xs =>
              match cmpOfLT h' spec.head with
              | .eq => cmpListVsHole (fun x => cmpTermVsPath x p' e) xs l r
              | o => o
      | .bagF spec rest =>
          match t with
          | .atom _ | .bvar _ | .lam _ => .lt
          | .app h' xs =>
              match cmpOfLT h' spec.head with
              | .eq => listTermCmp xs (toSortedList (plugPath p' (rawEditTerm e) ::ₘ rest))
              | o => o
      | .setF spec rest =>
          match t with
          | .atom _ | .bvar _ | .lam _ => .lt
          | .app h' xs =>
              match cmpOfLT h' spec.head with
              | .eq => listTermCmp xs (toSortedList (insert (plugPath p' (rawEditTerm e)) rest).val)
              | o => o

theorem cmpTermVsPath_eq_termCmp {H : Type*} [LinearOrder H]
    (p : List (Frame H)) (e : LocalEdit H) (t : NormTerm H) :
    cmpTermVsPath t p e = termCmp t (plugPath p (rawEditTerm e)) := by
  induction p generalizing t with
  | nil => exact cmpTermVsEdit_eq_termCmp t e
  | cons f p' ih =>
      unfold cmpTermVsPath
      cases f with
      | lamF =>
          cases t <;> simp [plugPath, rawFrame, termCmp, ih]
      | rigidF h l r =>
          cases t with
          | atom _ | bvar _ | lam _ => rfl
          | app h' xs =>
              simp only [plugPath, rawFrame, termCmp]
              cases cmpOfLT h' h
              · rfl
              · exact cmpListVsHole_eq_listTermCmp ih xs l r
              · rfl
      | vecF spec l r =>
          cases t with
          | atom _ | bvar _ | lam _ => rfl
          | app h' xs =>
              simp only [plugPath, rawFrame, termCmp]
              cases cmpOfLT h' spec.head
              · rfl
              · exact cmpListVsHole_eq_listTermCmp ih xs l r
              · rfl
      | bagF spec rest =>
          cases t with
          | atom _ | bvar _ | lam _ => rfl
          | app h' xs => rfl
      | setF spec rest =>
          cases t with
          | atom _ | bvar _ | lam _ => rfl
          | app h' xs => rfl

/-- Compare two effective edits located at the exact same effective site: dispatches directly to
local collection delta comparators without full-collection equality scans, and uses `O(1)`
constructor-tag/head dispatch when one side is a term edit. -/
def compareSameSite {H : Type*} [LinearOrder H] (e₁ e₂ : LocalEdit H) : Ordering :=
  match e₁, e₂ with
  | .term _ t₁, e₂ => cmpTermVsEdit t₁ e₂
  | e₁, .term _ t₂ => (cmpTermVsEdit t₂ e₁).swap
  | .bag _ B₁ T₁ M₁, .bag _ _ T₂ M₂ => bagDeltaCmp B₁ T₁ M₁ T₂ M₂
  | .set _ S₁ T₁ M₁, .set _ _ T₂ M₂ => setDeltaCmp S₁ T₁ M₁ T₂ M₂
  | .vec _ xs₁ i₁ len₁ r₁, .vec _ _ i₂ len₂ r₂ => vecDeltaCmp xs₁ i₁ len₁ r₁ i₂ len₂ r₂
  | _, _ => .eq

theorem compareSameSite_eq_termCmp {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) {e₁ e₂ : LocalEdit H}
    (hold : oldTermOf e₁ = oldTermOf e₂)
    (he₁ : EditValid laws e₁) (he₂ : EditValid laws e₂) :
    compareSameSite e₁ e₂ = termCmp (rawEditTerm e₁) (rawEditTerm e₂) := by
  cases e₁ with
  | term _ t₁ =>
      exact cmpTermVsEdit_eq_termCmp t₁ e₂
  | bag spec₁ B₁ T₁ M₁ =>
      cases e₂ with
      | term _ t₂ =>
          change (cmpTermVsEdit t₂ (.bag spec₁ B₁ T₁ M₁)).swap = _
          rw [cmpTermVsEdit_eq_termCmp, termCmp_swap]
          exact Ordering.swap_swap
      | bag spec₂ B₂ T₂ M₂ =>
          obtain ⟨hh, hlist⟩ := NormTerm.app.inj hold
          have hB : B₁ = B₂ := toSortedList_injective hlist
          subst hB
          rcases he₁ with ⟨_, _, hT₁, _⟩
          rcases he₂ with ⟨_, _, hT₂, _⟩
          simp only [compareSameSite, rawEditTerm, termCmp, hh, cmpOfLT_self,
            listTermCmp_eq_listCmp]
          exact bagDeltaCmp_eq_listCmp hT₁ hT₂
      | set spec₂ S₂ T₂ M₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
      | vec spec₂ xs₂ i₂ len₂ r₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
  | set spec₁ S₁ T₁ M₁ =>
      cases e₂ with
      | term _ t₂ =>
          change (cmpTermVsEdit t₂ (.set spec₁ S₁ T₁ M₁)).swap = _
          rw [cmpTermVsEdit_eq_termCmp, termCmp_swap]
          exact Ordering.swap_swap
      | bag spec₂ B₂ T₂ M₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
      | set spec₂ S₂ T₂ M₂ =>
          obtain ⟨hh, hlist⟩ := NormTerm.app.inj hold
          have hS : S₁ = S₂ := Finset.val_injective (toSortedList_injective hlist)
          subst hS
          simp only [compareSameSite, rawEditTerm, termCmp, hh, cmpOfLT_self,
            listTermCmp_eq_listCmp]
          exact setDeltaCmp_eq_listCmp _ _ _ _ _
      | vec spec₂ xs₂ i₂ len₂ r₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
  | vec spec₁ xs₁ i₁ len₁ r₁ =>
      cases e₂ with
      | term _ t₂ =>
          change (cmpTermVsEdit t₂ (.vec spec₁ xs₁ i₁ len₁ r₁)).swap = _
          rw [cmpTermVsEdit_eq_termCmp, termCmp_swap]
          exact Ordering.swap_swap
      | bag spec₂ B₂ T₂ M₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
      | set spec₂ S₂ T₂ M₂ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 he₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans he₂.2.1
          cases hkind
      | vec spec₂ xs₂ i₂ len₂ r₂ =>
          obtain ⟨hh, rfl⟩ := NormTerm.app.inj hold
          simp only [compareSameSite, rawEditTerm, termCmp, hh, cmpOfLT_self,
            listTermCmp_eq_listCmp]
          exact vecDeltaCmp_eq_listCmp _ _ _ _ _ _ _

/-- Compare an ancestor edit `e₁` against a descendant edit `(f₂ :: p₂', e₂)` below it:
reduces carrier ancestors directly to local bag/set/vec delta comparisons without full-collection
equality scans, and dispatches term ancestors via `cmpTermVsPath` with `O(1)` tag/head checks
and lazy left-to-right spine descent. -/
def compareAncestorDescendant {H : Type*} [LinearOrder H]
    (e₁ : LocalEdit H) (f₂ : Frame H) (p₂' : List (Frame H)) (e₂ : LocalEdit H) : Ordering :=
  match e₁, f₂ with
  | .term _ t, f₂ => cmpTermVsPath t (f₂ :: p₂') e₂
  | .bag _ B T₁ M₁, .bagF _ _ =>
      bagDeltaCmp B T₁ M₁ {plugPath p₂' (oldTermOf e₂)} {plugPath p₂' (rawEditTerm e₂)}
  | .set _ S T₁ M₁, .setF _ _ =>
      setDeltaCmp S T₁ M₁ {plugPath p₂' (oldTermOf e₂)} {plugPath p₂' (rawEditTerm e₂)}
  | .vec _ xs i₁ len₁ r₁, .vecF _ l₂ _ =>
      vecDeltaCmp xs i₁ len₁ r₁ l₂.length 1 [plugPath p₂' (rawEditTerm e₂)]
  | _, _ => .eq

theorem multiset_cons_sub_singleton_add {α : Type*} [DecidableEq α]
    (x y : α) (rest : Multiset α) :
    (x ::ₘ rest) - {x} + {y} = y ::ₘ rest := by
  refine Multiset.ext.mpr fun a => ?_
  simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

theorem finset_insert_sdiff_singleton_union {α : Type*} [DecidableEq α]
    {x : α} {rest : Finset α} (hx : x ∉ rest) (y : α) :
    ((insert x rest) \ {x}) ∪ {y} = insert y rest := by
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl | ha, hne⟩ | rfl)
    · exact absurd rfl hne
    · exact Or.inr ha
    · exact Or.inl rfl
  · rintro (rfl | ha)
    · exact Or.inr rfl
    · exact Or.inl ⟨Or.inr ha, fun heq => hx (heq ▸ ha)⟩

theorem list_append_set_mid {α : Type*} (l r : List α) (x y : α) :
    (l ++ [x] ++ r).set l.length y = l ++ [y] ++ r := by
  have hi : l.length < (l ++ [x] ++ r).length := by simp
  rw [← applyVecSlice_single_eq_set (l ++ [x] ++ r) hi y]
  unfold applyVecSlice
  have htake : (l ++ [x] ++ r).take l.length = l := by
    rw [List.append_assoc, List.take_left]
  have hdrop : (l ++ [x] ++ r).drop (l.length + 1) = r := by
    have hlen : (l ++ [x]).length = l.length + 1 := by simp
    rw [← hlen, List.drop_left]
  rw [htake, hdrop]

theorem list_append_getElem_mid {α : Type*} (l r : List α) (x : α)
    (hi : l.length < (l ++ [x] ++ r).length) :
    (l ++ [x] ++ r)[l.length]'hi = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.cons_append, List.length_cons, List.getElem_cons_succ]
      exact ih (by simp)

theorem compareAncestorDescendant_eq_termCmp {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws)
    {e₁ : LocalEdit H} {f₂ : Frame H} {p₂' : List (Frame H)} {e₂ : LocalEdit H}
    (hold : oldTermOf e₁ = rawFrame f₂ (plugPath p₂' (oldTermOf e₂)))
    (he₁ : EditValid laws e₁)
    (hf₂ : FrameValid laws f₂ (plugPath p₂' (oldTermOf e₂))) :
    compareAncestorDescendant e₁ f₂ p₂' e₂ =
      termCmp (rawEditTerm e₁) (rawFrame f₂ (plugPath p₂' (rawEditTerm e₂))) := by
  cases e₁ with
  | term _ t =>
      exact cmpTermVsPath_eq_termCmp (f₂ :: p₂') e₂ t
  | bag spec₁ B T₁ M₁ =>
      cases f₂ with
      | lamF => cases hold
      | rigidF h _ _ =>
          have hhead := (NormTerm.app.inj hold).1
          have hfc := findCarrier_of_mem hLaws he₁.1
          rw [hhead, hf₂] at hfc
          cases hfc
      | bagF spec₂ rest₂ =>
          obtain ⟨hh, hlist⟩ := NormTerm.app.inj hold
          have hB : B = plugPath p₂' (oldTermOf e₂) ::ₘ rest₂ := toSortedList_injective hlist
          subst hB
          rcases he₁ with ⟨_, _, hT₁, _⟩
          have hT₂ : ({plugPath p₂' (oldTermOf e₂)} : Multiset (NormTerm H)) ≤
              plugPath p₂' (oldTermOf e₂) ::ₘ rest₂ :=
            Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _)
          simp only [compareAncestorDescendant]
          rw [bagDeltaCmp_eq_listCmp hT₁ hT₂, multiset_cons_sub_singleton_add]
          simp only [rawEditTerm, rawFrame, termCmp, hh, cmpOfLT_self, listTermCmp_eq_listCmp]
      | setF spec₂ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2.1
          cases hkind
      | vecF spec₂ _ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2
          cases hkind
  | set spec₁ S T₁ M₁ =>
      cases f₂ with
      | lamF => cases hold
      | rigidF h _ _ =>
          have hhead := (NormTerm.app.inj hold).1
          have hfc := findCarrier_of_mem hLaws he₁.1
          rw [hhead, hf₂] at hfc
          cases hfc
      | bagF spec₂ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2
          cases hkind
      | setF spec₂ rest₂ =>
          obtain ⟨hh, hlist⟩ := NormTerm.app.inj hold
          have hS : S = insert (plugPath p₂' (oldTermOf e₂)) rest₂ :=
            Finset.val_injective (toSortedList_injective hlist)
          subst hS
          simp only [compareAncestorDescendant]
          rw [setDeltaCmp_eq_listCmp, finset_insert_sdiff_singleton_union hf₂.2.2]
          simp only [rawEditTerm, rawFrame, termCmp, hh, cmpOfLT_self, listTermCmp_eq_listCmp]
      | vecF spec₂ _ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2
          cases hkind
  | vec spec₁ xs i₁ len₁ r₁ =>
      cases f₂ with
      | lamF => cases hold
      | rigidF h _ _ =>
          have hhead := (NormTerm.app.inj hold).1
          have hfc := findCarrier_of_mem hLaws he₁.1
          rw [hhead, hf₂] at hfc
          cases hfc
      | bagF spec₂ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2
          cases hkind
      | setF spec₂ _ =>
          have hspec := carrier_eq_of_head_eq hLaws he₁.1 hf₂.1 (NormTerm.app.inj hold).1
          rw [hspec] at he₁
          have hkind := he₁.2.1.symm.trans hf₂.2.1
          cases hkind
      | vecF spec₂ l₂ r₂ =>
          obtain ⟨hh, rfl⟩ := NormTerm.app.inj hold
          have hi : l₂.length < (l₂ ++ [plugPath p₂' (oldTermOf e₂)] ++ r₂).length := by simp
          simp only [compareAncestorDescendant]
          rw [vecDeltaCmp_eq_listCmp, applyVecSlice_single_eq_set _ hi, list_append_set_mid]
          simp only [rawEditTerm, rawFrame, termCmp, hh, cmpOfLT_self, listTermCmp_eq_listCmp]

/-- Compare two lifted moves `(p₁, e₁)` and `(p₂, e₂)` (given by outermost-first paths) purely
from their LCA frame and local deltas, without building the two full successor terms and without
full-collection equality scans:
- descends shared `lamF`, `rigidF`/`vecF` (by index equality `l₁.length = l₂.length`), and
  `bagF`/`setF` (by focused-member equality `old₁ = old₂`) uniformly,
- at a `rigidF` or `vecF` LCA (`l₁.length ≠ l₂.length`), decides purely via `editDirection` in
  `O(1)` without building either child subtree,
- at a `bagF` or `setF` LCA (`old₁ ≠ old₂`), decides via `bagDeltaCmp` / `setDeltaCmp` without
  building or sorting the parent collection,
- at the same effective site or ancestor/descendant, reduces to local collection delta comparison
  or lazy tag/head-dispatched comparison. -/
def liftedDeltaCmp {H : Type*} [LinearOrder H] :
    List (Frame H) → LocalEdit H → List (Frame H) → LocalEdit H → Ordering
  | [], e₁, [], e₂ => compareSameSite e₁ e₂
  | [], e₁, f₂ :: p₂', e₂ => compareAncestorDescendant e₁ f₂ p₂' e₂
  | f₁ :: p₁', e₁, [], e₂ => (compareAncestorDescendant e₂ f₁ p₁' e₁).swap
  | f₁ :: p₁', e₁, f₂ :: p₂', e₂ =>
      match f₁, f₂ with
      | .lamF, .lamF => liftedDeltaCmp p₁' e₁ p₂' e₂
      | .rigidF _ l₁ _, .rigidF _ l₂ _ =>
          if l₁.length = l₂.length then
            liftedDeltaCmp p₁' e₁ p₂' e₂
          else if l₁.length < l₂.length then
            match editDirection e₁ with
            | .eq => (editDirection e₂).swap
            | o => o
          else
            match editDirection e₂ with
            | .eq => editDirection e₁
            | o => o.swap
      | .vecF _ l₁ _, .vecF _ l₂ _ =>
          if l₁.length = l₂.length then
            liftedDeltaCmp p₁' e₁ p₂' e₂
          else if l₁.length < l₂.length then
            match editDirection e₁ with
            | .eq => (editDirection e₂).swap
            | o => o
          else
            match editDirection e₂ with
            | .eq => editDirection e₁
            | o => o.swap
      | .bagF _ rest₁, .bagF _ _ =>
          let old₁ := plugPath p₁' (oldTermOf e₁)
          let old₂ := plugPath p₂' (oldTermOf e₂)
          if old₁ = old₂ then
            liftedDeltaCmp p₁' e₁ p₂' e₂
          else
            bagDeltaCmp (old₁ ::ₘ rest₁) {old₁} {plugPath p₁' (rawEditTerm e₁)}
              {old₂} {plugPath p₂' (rawEditTerm e₂)}
      | .setF _ rest₁, .setF _ _ =>
          let old₁ := plugPath p₁' (oldTermOf e₁)
          let old₂ := plugPath p₂' (oldTermOf e₂)
          if old₁ = old₂ then
            liftedDeltaCmp p₁' e₁ p₂' e₂
          else
            setDeltaCmp (insert old₁ rest₁) {old₁} {plugPath p₁' (rawEditTerm e₁)}
              {old₂} {plugPath p₂' (rawEditTerm e₂)}
      | _, _ => .eq

theorem list_append_mid_eq_imp_ne_len {α : Type*} {l₁ r₁ l₂ r₂ : List α} {x₁ x₂ : α}
    (heq : l₁ ++ [x₁] ++ r₁ = l₂ ++ [x₂] ++ r₂) (hlen : l₁.length = l₂.length) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have h1 : l₁ ++ (x₁ :: r₁) = l₂ ++ (x₂ :: r₂) := by simpa [List.append_assoc] using heq
  obtain ⟨hl, htail⟩ := List.append_inj h1 hlen
  exact ⟨hl, (List.cons.inj htail).2⟩

theorem liftedDeltaCmp_eq_termCmp {H : Type*} [LinearOrder H] {laws : NormLaws H}
    (hLaws : ValidLaws laws) :
    ∀ (p₁ : List (Frame H)) (e₁ : LocalEdit H) (p₂ : List (Frame H)) (e₂ : LocalEdit H)
      (node : NormTerm H),
      IsCanonical laws node →
      plugPath p₁ (oldTermOf e₁) = node →
      plugPath p₂ (oldTermOf e₂) = node →
      ZipperValid laws p₁.reverse (oldTermOf e₁) →
      ZipperValid laws p₂.reverse (oldTermOf e₂) →
      EditValid laws e₁ →
      EditValid laws e₂ →
      NoTriggerSpine laws p₁.reverse (rawEditTerm e₁) →
      NoTriggerSpine laws p₂.reverse (rawEditTerm e₂) →
      liftedDeltaCmp p₁ e₁ p₂ e₂ =
        termCmp (plugPath p₁ (rawEditTerm e₁)) (plugPath p₂ (rawEditTerm e₂))
  | [], e₁, [], e₂, _, _, hroot₁, hroot₂, _, _, he₁, he₂, _, _ =>
      compareSameSite_eq_termCmp hLaws (hroot₁.trans hroot₂.symm) he₁ he₂
  | [], e₁, f₂ :: p₂', e₂, _, _, hroot₁, hroot₂, _, hz₂, he₁, _, _, _ => by
      simp only [List.reverse_cons, zipperValid_append, ZipperValid,
        rawPlug_eq_plugPath_reverse, List.reverse_reverse, and_true] at hz₂
      exact compareAncestorDescendant_eq_termCmp hLaws (hroot₁.trans hroot₂.symm) he₁ hz₂.2
  | f₁ :: p₁', e₁, [], e₂, _, _, hroot₁, hroot₂, hz₁, _, _, he₂, _, _ => by
      simp only [List.reverse_cons, zipperValid_append, ZipperValid,
        rawPlug_eq_plugPath_reverse, List.reverse_reverse, and_true] at hz₁
      simp only [liftedDeltaCmp, plugPath]
      rw [compareAncestorDescendant_eq_termCmp hLaws (hroot₂.trans hroot₁.symm) he₂ hz₁.2,
        termCmp_swap]
      exact Ordering.swap_swap
  | f₁ :: p₁', e₁, f₂ :: p₂', e₂, node, hcan, hroot₁, hroot₂, hz₁, hz₂, he₁, he₂, hnt₁, hnt₂ => by
      simp only [List.reverse_cons, zipperValid_append, ZipperValid,
        rawPlug_eq_plugPath_reverse, List.reverse_reverse, and_true] at hz₁ hz₂
      simp only [List.reverse_cons, noTriggerSpine_append, NoTriggerSpine,
        rawPlug_eq_plugPath_reverse, List.reverse_reverse, and_true] at hnt₁ hnt₂
      have hroot_eq : rawFrame f₁ (plugPath p₁' (oldTermOf e₁)) =
          rawFrame f₂ (plugPath p₂' (oldTermOf e₂)) := hroot₁.trans hroot₂.symm
      have hcan₁ : IsCanonical laws (plugPath p₁' (oldTermOf e₁)) := by
        rw [← hroot₁] at hcan; exact isCanonical_of_rawFrame hcan
      have hcan₂ : IsCanonical laws (plugPath p₂' (oldTermOf e₂)) := by
        rw [← hroot₂] at hcan; exact isCanonical_of_rawFrame hcan
      unfold liftedDeltaCmp
      simp only [plugPath]
      cases f₁ with
      | lamF =>
          cases f₂ with
          | lamF =>
              have hsub_eq : plugPath p₁' (oldTermOf e₁) = plugPath p₂' (oldTermOf e₂) :=
                NormTerm.lam.inj hroot_eq
              rw [termCmp_rawFrame_eq hnt₁.2 hnt₂.2]
              exact liftedDeltaCmp_eq_termCmp hLaws p₁' e₁ p₂' e₂ (plugPath p₁' (oldTermOf e₁))
                hcan₁ rfl hsub_eq.symm hz₁.1 hz₂.1 he₁ he₂ hnt₁.1 hnt₂.1
          | rigidF _ _ _ | bagF _ _ | setF _ _ | vecF _ _ _ => cases hroot_eq
      | rigidF h₁ l₁ r₁ =>
          cases f₂ with
          | lamF => cases hroot_eq
          | rigidF h₂ l₂ r₂ =>
              obtain ⟨rfl, hargs_eq⟩ := NormTerm.app.inj hroot_eq
              by_cases hlen : l₁.length = l₂.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨rfl, rfl⟩ := list_append_mid_eq_imp_ne_len hargs_eq hlen
                have hsub_eq : plugPath p₁' (oldTermOf e₁) = plugPath p₂' (oldTermOf e₂) := by
                  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                    List.cons.injEq] at hargs_eq
                  exact hargs_eq.1
                rw [termCmp_rawFrame_eq hnt₁.2 hnt₂.2]
                exact liftedDeltaCmp_eq_termCmp hLaws p₁' e₁ p₂' e₂ (plugPath p₁' (oldTermOf e₁))
                  hcan₁ rfl hsub_eq.symm hz₁.1 hz₂.1 he₁ he₂ hnt₁.1 hnt₂.1
              · simp only [hlen, ↓reduceIte]
                let old₁ := plugPath p₁' (oldTermOf e₁)
                let old₂ := plugPath p₂' (oldTermOf e₂)
                let new₁ := plugPath p₁' (rawEditTerm e₁)
                let new₂ := plugPath p₂' (rawEditTerm e₂)
                let args := l₁ ++ [old₁] ++ r₁
                have hargs₂ : args = l₂ ++ [old₂] ++ r₂ := hargs_eq
                have hi₁ : l₁.length < args.length := by simp [args]
                have hi₂ : l₂.length < args.length := by rw [hargs₂]; simp
                have hget₁ : args[l₁.length]'hi₁ = old₁ := list_append_getElem_mid l₁ r₁ old₁ hi₁
                have hget₂ : args[l₂.length]'hi₂ = old₂ := by
                  have hi₂' : l₂.length < (l₂ ++ [old₂] ++ r₂).length := by simp
                  have h := list_append_getElem_mid l₂ r₂ old₂ hi₂'
                  simpa only [hargs₂] using h
                have hset₁ : args.set l₁.length new₁ = l₁ ++ [new₁] ++ r₁ :=
                  list_append_set_mid l₁ r₁ old₁ new₁
                have hset₂ : args.set l₂.length new₂ = l₂ ++ [new₂] ++ r₂ := by
                  rw [hargs₂]; exact list_append_set_mid l₂ r₂ old₂ new₂
                have hdir₁ : editDirection e₁ = cmpOfLT new₁ old₁ := by
                  rw [cmpOfLT_normTerm]
                  exact editDirection_eq_plugPath_cmp hLaws hz₁.1 hcan₁ he₁ hnt₁.1
                have hdir₂ : editDirection e₂ = cmpOfLT new₂ old₂ := by
                  rw [cmpOfLT_normTerm]
                  exact editDirection_eq_plugPath_cmp hLaws hz₂.1 hcan₂ he₂ hnt₂.1
                simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
                change _ = listCmp (l₁ ++ [new₁] ++ r₁) (l₂ ++ [new₂] ++ r₂)
                rw [← hset₁, ← hset₂]
                by_cases hlt : l₁.length < l₂.length
                · simp only [hlt, ↓reduceIte]
                  rw [listCmp_set_disjoint args hlt hi₂ new₁ new₂, hget₁, hget₂, hdir₁, hdir₂]
                · simp only [hlt, ↓reduceIte]
                  have hgt : l₂.length < l₁.length := (lt_or_gt_of_ne hlen).resolve_left hlt
                  rw [listCmp_swap (args.set l₂.length new₂) (args.set l₁.length new₁),
                    listCmp_set_disjoint args hgt hi₁ new₂ new₁, hget₁, hget₂, hdir₁, hdir₂]
                  cases cmpOfLT new₂ old₂ <;> cases cmpOfLT new₁ old₁ <;> rfl
          | bagF spec₂ _ =>
              have hfc := findCarrier_of_mem hLaws hz₂.2.1
              rw [← (NormTerm.app.inj hroot_eq).1, hz₁.2] at hfc; cases hfc
          | setF spec₂ _ =>
              have hfc := findCarrier_of_mem hLaws hz₂.2.1
              rw [← (NormTerm.app.inj hroot_eq).1, hz₁.2] at hfc; cases hfc
          | vecF spec₂ _ _ =>
              have hfc := findCarrier_of_mem hLaws hz₂.2.1
              rw [← (NormTerm.app.inj hroot_eq).1, hz₁.2] at hfc; cases hfc
      | bagF spec₁ rest₁ =>
          cases f₂ with
          | lamF => cases hroot_eq
          | rigidF h₂ _ _ =>
              have hfc := findCarrier_of_mem hLaws hz₁.2.1
              rw [(NormTerm.app.inj hroot_eq).1, hz₂.2] at hfc; cases hfc
          | bagF spec₂ rest₂ =>
              obtain ⟨hh, hlist⟩ := NormTerm.app.inj hroot_eq
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 hh
              subst hspec
              have heqB : plugPath p₁' (oldTermOf e₁) ::ₘ rest₁ =
                  plugPath p₂' (oldTermOf e₂) ::ₘ rest₂ := toSortedList_injective hlist
              dsimp only
              by_cases hold_eq : plugPath p₁' (oldTermOf e₁) = plugPath p₂' (oldTermOf e₂)
              · simp only [hold_eq, ↓reduceIte]
                have hrest : rest₁ = rest₂ := by
                  rw [hold_eq] at heqB
                  refine Multiset.ext.mpr fun a => ?_
                  have h := congrArg (Multiset.count a) heqB
                  simp only [Multiset.count_cons] at h
                  omega
                subst hrest
                rw [termCmp_rawFrame_eq hnt₁.2 hnt₂.2]
                exact liftedDeltaCmp_eq_termCmp hLaws p₁' e₁ p₂' e₂ (plugPath p₁' (oldTermOf e₁))
                  hcan₁ rfl hold_eq.symm hz₁.1 hz₂.1 he₁ he₂ hnt₁.1 hnt₂.1
              · simp only [hold_eq, ↓reduceIte]
                let old₁ := plugPath p₁' (oldTermOf e₁)
                let old₂ := plugPath p₂' (oldTermOf e₂)
                let new₁ := plugPath p₁' (rawEditTerm e₁)
                let new₂ := plugPath p₂' (rawEditTerm e₂)
                have hT₁ : ({old₁} : Multiset (NormTerm H)) ≤ old₁ ::ₘ rest₁ :=
                  Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _)
                have hT₂ : ({old₂} : Multiset (NormTerm H)) ≤ old₁ ::ₘ rest₁ := by
                  rw [heqB]; exact Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _)
                rw [bagDeltaCmp_eq_listCmp hT₁ hT₂]
                have h1 : (old₁ ::ₘ rest₁) - {old₁} + {new₁} = new₁ ::ₘ rest₁ :=
                  multiset_cons_sub_singleton_add old₁ new₁ rest₁
                have h2 : (old₁ ::ₘ rest₁) - {old₂} + {new₂} = new₂ ::ₘ rest₂ := by
                  rw [heqB]; exact multiset_cons_sub_singleton_add old₂ new₂ rest₂
                rw [h1, h2]
                simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
                rfl
          | setF spec₂ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.symm.trans hz₂.2.2.1
              cases hkind
          | vecF spec₂ _ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.symm.trans hz₂.2.2
              cases hkind
      | setF spec₁ rest₁ =>
          cases f₂ with
          | lamF => cases hroot_eq
          | rigidF h₂ _ _ =>
              have hfc := findCarrier_of_mem hLaws hz₁.2.1
              rw [(NormTerm.app.inj hroot_eq).1, hz₂.2] at hfc; cases hfc
          | bagF spec₂ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.1.symm.trans hz₂.2.2
              cases hkind
          | setF spec₂ rest₂ =>
              obtain ⟨hh, hlist⟩ := NormTerm.app.inj hroot_eq
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 hh
              subst hspec
              have heqS : insert (plugPath p₁' (oldTermOf e₁)) rest₁ =
                  insert (plugPath p₂' (oldTermOf e₂)) rest₂ :=
                Finset.val_injective (toSortedList_injective hlist)
              have hnot₁ := hz₁.2.2.2
              have hnot₂ := hz₂.2.2.2
              dsimp only
              by_cases hold_eq : plugPath p₁' (oldTermOf e₁) = plugPath p₂' (oldTermOf e₂)
              · simp only [hold_eq, ↓reduceIte]
                have hrest : rest₁ = rest₂ := by
                  ext x
                  have hmem := congrArg (fun s => x ∈ s) heqS
                  simp only [hold_eq, Finset.mem_insert] at hmem
                  constructor
                  · intro hx
                    have hne : x ≠ plugPath p₂' (oldTermOf e₂) := fun h => hnot₁ (by rw [hold_eq, ← h]; exact hx)
                    exact (hmem.mp (Or.inr hx)).resolve_left hne
                  · intro hx
                    have hne : x ≠ plugPath p₂' (oldTermOf e₂) := fun h => hnot₂ (h ▸ hx)
                    exact (hmem.mpr (Or.inr hx)).resolve_left hne
                subst hrest
                rw [termCmp_rawFrame_eq hnt₁.2 hnt₂.2]
                exact liftedDeltaCmp_eq_termCmp hLaws p₁' e₁ p₂' e₂ (plugPath p₁' (oldTermOf e₁))
                  hcan₁ rfl hold_eq.symm hz₁.1 hz₂.1 he₁ he₂ hnt₁.1 hnt₂.1
              · simp only [hold_eq, ↓reduceIte]
                let old₁ := plugPath p₁' (oldTermOf e₁)
                let old₂ := plugPath p₂' (oldTermOf e₂)
                let new₁ := plugPath p₁' (rawEditTerm e₁)
                let new₂ := plugPath p₂' (rawEditTerm e₂)
                rw [setDeltaCmp_eq_listCmp]
                have h1 : (insert old₁ rest₁ \ {old₁}) ∪ {new₁} = insert new₁ rest₁ :=
                  finset_insert_sdiff_singleton_union hnot₁ new₁
                have h2 : (insert old₁ rest₁ \ {old₂}) ∪ {new₂} = insert new₂ rest₂ := by
                  rw [heqS]; exact finset_insert_sdiff_singleton_union hnot₂ new₂
                rw [h1, h2]
                simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
                rfl
          | vecF spec₂ _ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.1.symm.trans hz₂.2.2
              cases hkind
      | vecF spec₁ l₁ r₁ =>
          cases f₂ with
          | lamF => cases hroot_eq
          | rigidF h₂ _ _ =>
              have hfc := findCarrier_of_mem hLaws hz₁.2.1
              rw [(NormTerm.app.inj hroot_eq).1, hz₂.2] at hfc; cases hfc
          | bagF spec₂ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.symm.trans hz₂.2.2
              cases hkind
          | setF spec₂ _ =>
              have hspec := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 (NormTerm.app.inj hroot_eq).1
              rw [hspec] at hz₁
              have hkind := hz₁.2.2.symm.trans hz₂.2.2.1
              cases hkind
          | vecF spec₂ l₂ r₂ =>
              obtain ⟨hhead_eq, hargs_eq⟩ := NormTerm.app.inj hroot_eq
              have hspec_eq := carrier_eq_of_head_eq hLaws hz₁.2.1 hz₂.2.1 hhead_eq
              subst hspec_eq
              by_cases hlen : l₁.length = l₂.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨rfl, rfl⟩ := list_append_mid_eq_imp_ne_len hargs_eq hlen
                have hsub_eq : plugPath p₁' (oldTermOf e₁) = plugPath p₂' (oldTermOf e₂) := by
                  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                    List.cons.injEq] at hargs_eq
                  exact hargs_eq.1
                rw [termCmp_rawFrame_eq hnt₁.2 hnt₂.2]
                exact liftedDeltaCmp_eq_termCmp hLaws p₁' e₁ p₂' e₂ (plugPath p₁' (oldTermOf e₁))
                  hcan₁ rfl hsub_eq.symm hz₁.1 hz₂.1 he₁ he₂ hnt₁.1 hnt₂.1
              · simp only [hlen, ↓reduceIte]
                let old₁ := plugPath p₁' (oldTermOf e₁)
                let old₂ := plugPath p₂' (oldTermOf e₂)
                let new₁ := plugPath p₁' (rawEditTerm e₁)
                let new₂ := plugPath p₂' (rawEditTerm e₂)
                let args := l₁ ++ [old₁] ++ r₁
                have hargs₂ : args = l₂ ++ [old₂] ++ r₂ := hargs_eq
                have hi₁ : l₁.length < args.length := by simp [args]
                have hi₂ : l₂.length < args.length := by rw [hargs₂]; simp
                have hget₁ : args[l₁.length]'hi₁ = old₁ := list_append_getElem_mid l₁ r₁ old₁ hi₁
                have hget₂ : args[l₂.length]'hi₂ = old₂ := by
                  have hi₂' : l₂.length < (l₂ ++ [old₂] ++ r₂).length := by simp
                  have h := list_append_getElem_mid l₂ r₂ old₂ hi₂'
                  simpa only [hargs₂] using h
                have hset₁ : args.set l₁.length new₁ = l₁ ++ [new₁] ++ r₁ :=
                  list_append_set_mid l₁ r₁ old₁ new₁
                have hset₂ : args.set l₂.length new₂ = l₂ ++ [new₂] ++ r₂ := by
                  rw [hargs₂]; exact list_append_set_mid l₂ r₂ old₂ new₂
                have hdir₁ : editDirection e₁ = cmpOfLT new₁ old₁ := by
                  rw [cmpOfLT_normTerm]
                  exact editDirection_eq_plugPath_cmp hLaws hz₁.1 hcan₁ he₁ hnt₁.1
                have hdir₂ : editDirection e₂ = cmpOfLT new₂ old₂ := by
                  rw [cmpOfLT_normTerm]
                  exact editDirection_eq_plugPath_cmp hLaws hz₂.1 hcan₂ he₂ hnt₂.1
                simp only [rawFrame, termCmp, cmpOfLT_self, listTermCmp_eq_listCmp]
                change _ = listCmp (l₁ ++ [new₁] ++ r₁) (l₂ ++ [new₂] ++ r₂)
                rw [← hset₁, ← hset₂]
                by_cases hlt : l₁.length < l₂.length
                · simp only [hlt, ↓reduceIte]
                  rw [listCmp_set_disjoint args hlt hi₂ new₁ new₂, hget₁, hget₂, hdir₁, hdir₂]
                · simp only [hlt, ↓reduceIte]
                  have hgt : l₂.length < l₁.length := (lt_or_gt_of_ne hlen).resolve_left hlt
                  rw [listCmp_swap (args.set l₂.length new₂) (args.set l₁.length new₁),
                    listCmp_set_disjoint args hgt hi₁ new₂ new₁, hget₁, hget₂, hdir₁, hdir₂]
                  cases cmpOfLT new₂ old₂ <;> cases cmpOfLT new₁ old₁ <;> rfl

/-- Compare two candidate moves `m₁, m₂` on the same canonical root by lifting each move to its
effective site and comparing at their lowest common ancestor via local deltas. -/
def zipperDeltaCmp {H : Type*} [LinearOrder H] (laws : NormLaws H) (m₁ m₂ : Move H) : Ordering :=
  let m₁' := liftMove laws m₁
  let m₂' := liftMove laws m₂
  liftedDeltaCmp m₁'.zipper.reverse m₁'.edit m₂'.zipper.reverse m₂'.edit

/-- **Main ZipperLexDelta Theorem:** for any valid canonical `root` and any two valid moves
`m₁, m₂` at arbitrary places in `root`, `zipperDeltaCmp` agrees identically with comparing the
fully normalized successor terms via `termCmp`. -/
theorem zipperDeltaCmp_eq_termCmp {H : Type*} [LinearOrder H]
    {laws : NormLaws H} {root : NormTerm H} {m₁ m₂ : Move H}
    (hLaws : ValidLaws laws) (hRoot : IsCanonical laws root)
    (h₁ : ValidMove laws root m₁) (h₂ : ValidMove laws root m₂) :
    zipperDeltaCmp laws m₁ m₂ = termCmp (applyNormMove laws m₁) (applyNormMove laws m₂) := by
  obtain ⟨hclean₁, hnorm₁⟩ := normPlug_eq_plug_lifted hLaws hRoot h₁
  obtain ⟨hclean₂, hnorm₂⟩ := normPlug_eq_plug_lifted hLaws hRoot h₂
  rw [hnorm₁, hnorm₂]
  unfold zipperDeltaCmp applyRawMove
  dsimp only
  rw [rawPlug_eq_plugPath_reverse, rawPlug_eq_plugPath_reverse]
  have hroot₁ : plugPath (liftMove laws m₁).zipper.reverse (oldTermOf (liftMove laws m₁).edit) = root := by
    rw [← rawPlug_eq_plugPath_reverse]; exact hclean₁.valid.root_eq
  have hroot₂ : plugPath (liftMove laws m₂).zipper.reverse (oldTermOf (liftMove laws m₂).edit) = root := by
    rw [← rawPlug_eq_plugPath_reverse]; exact hclean₂.valid.root_eq
  have hz₁ : ZipperValid laws (liftMove laws m₁).zipper.reverse.reverse (oldTermOf (liftMove laws m₁).edit) := by
    rw [List.reverse_reverse]; exact hclean₁.valid.zipper_valid
  have hz₂ : ZipperValid laws (liftMove laws m₂).zipper.reverse.reverse (oldTermOf (liftMove laws m₂).edit) := by
    rw [List.reverse_reverse]; exact hclean₂.valid.zipper_valid
  have hnt₁ : NoTriggerSpine laws (liftMove laws m₁).zipper.reverse.reverse (rawEditTerm (liftMove laws m₁).edit) := by
    rw [List.reverse_reverse]; exact hclean₁.no_trigger
  have hnt₂ : NoTriggerSpine laws (liftMove laws m₂).zipper.reverse.reverse (rawEditTerm (liftMove laws m₂).edit) := by
    rw [List.reverse_reverse]; exact hclean₂.no_trigger
  exact liftedDeltaCmp_eq_termCmp hLaws _ _ _ _ root hRoot hroot₁ hroot₂ hz₁ hz₂
    hclean₁.valid.edit_valid hclean₂.valid.edit_valid hnt₁ hnt₂

/-- Select the lesser of two candidate moves using `zipperDeltaCmp`. -/
def pickMinMove {H : Type*} [LinearOrder H] (laws : NormLaws H) (m₁ m₂ : Move H) : Move H :=
  match zipperDeltaCmp laws m₁ m₂ with
  | .gt => m₂
  | _ => m₁

/-- Streaming fold selecting the least successor move across a non-empty list of candidates. -/
def foldMinMove {H : Type*} [LinearOrder H] (laws : NormLaws H)
    (first : Move H) (rest : List (Move H)) : Move H :=
  rest.foldl (pickMinMove laws) first

theorem pickMinMove_mem {H : Type*} [LinearOrder H] (laws : NormLaws H) (m₁ m₂ : Move H) :
    pickMinMove laws m₁ m₂ = m₁ ∨ pickMinMove laws m₁ m₂ = m₂ := by
  unfold pickMinMove
  cases zipperDeltaCmp laws m₁ m₂ <;> simp

theorem foldMinMove_mem {H : Type*} [LinearOrder H] (laws : NormLaws H)
    (first : Move H) (rest : List (Move H)) :
    foldMinMove laws first rest ∈ first :: rest := by
  unfold foldMinMove
  induction rest generalizing first with
  | nil => simp
  | cons m ms ih =>
      simp only [List.foldl_cons]
      have hmem := ih (pickMinMove laws first m)
      rcases List.mem_cons.mp hmem with heq | hms
      · rw [heq]
        rcases pickMinMove_mem laws first m with h | h <;> simp [h]
      · exact List.mem_cons_of_mem first (List.mem_cons_of_mem m hms)

theorem applyNormMove_pickMinMove_le {H : Type*} [LinearOrder H]
    {laws : NormLaws H} {root : NormTerm H} {m₁ m₂ : Move H}
    (hLaws : ValidLaws laws) (hRoot : IsCanonical laws root)
    (h₁ : ValidMove laws root m₁) (h₂ : ValidMove laws root m₂) :
    applyNormMove laws (pickMinMove laws m₁ m₂) ≤ applyNormMove laws m₁ ∧
      applyNormMove laws (pickMinMove laws m₁ m₂) ≤ applyNormMove laws m₂ := by
  unfold pickMinMove
  have hcmp := zipperDeltaCmp_eq_termCmp hLaws hRoot h₁ h₂
  cases h : zipperDeltaCmp laws m₁ m₂
  · rw [h] at hcmp
    exact ⟨le_rfl, le_of_lt (termCmp_eq_lt.mp hcmp.symm)⟩
  · rw [h] at hcmp
    exact ⟨le_rfl, le_of_eq (termCmp_eq_eq.mp hcmp.symm)⟩
  · rw [h] at hcmp
    exact ⟨le_of_lt (termCmp_eq_gt.mp hcmp.symm), le_rfl⟩

/-- **Streaming Least-Successor Corollary:** folding `zipperDeltaCmp` over any non-empty finite
list of valid candidate moves at arbitrary places in `root` yields a move whose normalized
successor is the exact minimum in `termLt` among all candidate normalized successors. -/
theorem foldMinMove_eq_minSuccessor {H : Type*} [LinearOrder H]
    {laws : NormLaws H} {root : NormTerm H}
    (hLaws : ValidLaws laws) (hRoot : IsCanonical laws root)
    (first : Move H) (rest : List (Move H))
    (hvalid : ∀ m ∈ first :: rest, ValidMove laws root m) :
    ∀ m ∈ first :: rest,
      applyNormMove laws (foldMinMove laws first rest) ≤ applyNormMove laws m := by
  unfold foldMinMove
  induction rest generalizing first with
  | nil =>
      intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      exact le_rfl
  | cons next ms ih =>
      simp only [List.foldl_cons]
      have hfirst : ValidMove laws root first := hvalid first List.mem_cons_self
      have hnext : ValidMove laws root next :=
        hvalid next (List.mem_cons_of_mem first List.mem_cons_self)
      have hpick_valid : ValidMove laws root (pickMinMove laws first next) := by
        rcases pickMinMove_mem laws first next with h | h <;> rw [h]
        · exact hfirst
        · exact hnext
      have hvalid' : ∀ m ∈ pickMinMove laws first next :: ms, ValidMove laws root m := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hms
        · exact hpick_valid
        · exact hvalid m (List.mem_cons_of_mem first (List.mem_cons_of_mem next hms))
      have hih := ih (pickMinMove laws first next) hvalid'
      have ⟨hle1, hle2⟩ := applyNormMove_pickMinMove_le hLaws hRoot hfirst hnext
      have hres_le_pick := hih (pickMinMove laws first next) List.mem_cons_self
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact le_trans hres_le_pick hle1
      · rcases List.mem_cons.mp hm' with rfl | hms
        · exact le_trans hres_le_pick hle2
        · exact hih m (List.mem_cons_of_mem _ hms)

end ZipperDeltaComparison

/-! ## Section 4: Concrete positive and negative controls -/

section Controls

/-- Concrete head alphabet ordered as
`pZero < pPar < pSet < pVec < pDrop < nQuote < amb < pair < tagA < tagB < tagC < tagD`. -/
inductive TestHead where
  | pZero
  | pPar
  | pSet
  | pVec
  | pDrop
  | nQuote
  | amb
  | pair
  | tagA
  | tagB
  | tagC
  | tagD
  deriving DecidableEq, Repr

/-- Rank embedding for computable linear ordering on `TestHead`. -/
def TestHead.toNat : TestHead → ℕ
  | .pZero => 0
  | .pPar => 1
  | .pSet => 2
  | .pVec => 3
  | .pDrop => 4
  | .nQuote => 5
  | .amb => 6
  | .pair => 7
  | .tagA => 8
  | .tagB => 9
  | .tagC => 10
  | .tagD => 11

theorem TestHead.toNat_injective : Function.Injective TestHead.toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [TestHead.toNat] at h)

instance instLinearOrderTestHead : LinearOrder TestHead where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := Nat.le_refl a.toNat
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := by omega
  le_antisymm _ _ h1 h2 := TestHead.toNat_injective (Nat.le_antisymm h1 h2)
  le_total a b := Nat.le_total a.toNat b.toNat
  compare a b := compare a.toNat b.toNat
  compare_eq_compareOfLessAndEq a b := by
    change compare a.toNat b.toNat = if a.toNat < b.toNat then .lt else if a = b then .eq else .gt
    cases a <;> cases b <;> decide
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))

/-- Flattening parallel bag carrier with unit `atom pZero`. -/
def pParSpec : CarrierSpec TestHead :=
  ⟨.pPar, .bag, true, some (.atom .pZero)⟩

/-- Flattening set carrier with unit `atom pZero`. -/
def pSetSpec : CarrierSpec TestHead :=
  ⟨.pSet, .set, true, some (.atom .pZero)⟩

/-- Flattening vector carrier with unit `atom pZero`. -/
def pVecSpec : CarrierSpec TestHead :=
  ⟨.pVec, .vec, true, some (.atom .pZero)⟩

/-- Test normalization laws with bag/set/vec flattening carriers and `(nQuote, pDrop)` /
`(pDrop, nQuote)` unary cancellations. -/
def testLaws : NormLaws TestHead :=
  ⟨[pParSpec, pSetSpec, pVecSpec], [(.nQuote, .pDrop), (.pDrop, .nQuote)]⟩

theorem testLaws_valid : ValidLaws testLaws where
  carriers_nodup := by decide
  cancel_outer_not_carrier := by
    intro p hp
    simp only [testLaws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  cancel_inner_not_carrier := by
    intro p hp
    simp only [testLaws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  unit_atomic := by
    intro spec hmem u hu
    simp only [testLaws, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
    · simp only [pParSpec, pSetSpec, pVecSpec, Option.some.injEq] at hu
      subst hu
      exact ⟨(fun b h => nomatch h), (fun h args heq => nomatch heq)⟩

theorem toSortedList_singleton {α : Type*} [LinearOrder α] (a : α) :
    toSortedList ({a} : Multiset α) = [a] :=
  toSortedList_eq_of_coe rfl (by simp)

theorem toSortedList_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a ≤ b) :
    toSortedList ({a, b} : Multiset α) = [a, b] :=
  toSortedList_eq_of_coe rfl (by simp [hab])

theorem toSortedList_triple {α : Type*} [LinearOrder α] {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    toSortedList ({a, b, c} : Multiset α) = [a, b, c] :=
  toSortedList_eq_of_coe rfl (by simp [hab, hbc, le_trans hab hbc])

theorem toSortedList_finset_singleton {α : Type*} [LinearOrder α] (a : α) :
    toSortedList ({a} : Finset α).val = [a] :=
  toSortedList_singleton a

theorem toSortedList_finset_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    toSortedList ({a, b} : Finset α).val = [a, b] := by
  have hnot : a ∉ ({b} : Multiset α) := by
    simp [ne_of_lt hab]
  have hval : ({a, b} : Finset α).val = ({a, b} : Multiset α) := by
    change Multiset.ndinsert a ({b} : Multiset α) = a ::ₘ ({b} : Multiset α)
    exact Multiset.ndinsert_of_notMem hnot
  rw [hval]
  exact toSortedList_pair (le_of_lt hab)

/-- Positive control 1: disjoint moves under a rigid constructor (`i₁ = 0 < i₂ = 1`).
Decreasing child 0 beats any move in child 1; increasing child 0 loses to any move in child 1. -/
theorem control_pos_1_rigid_disjoint :
    let mDec0 : Move TestHead :=
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagA)⟩
    let mInc0 : Move TestHead :=
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagD)⟩
    let mAny1 : Move TestHead :=
      ⟨[.rigidF .pair [.atom .tagB] []], .term (.atom .tagC) (.atom .tagA)⟩
    zipperDeltaCmp testLaws mDec0 mAny1 = .lt ∧
      termCmp (applyNormMove testLaws mDec0) (applyNormMove testLaws mAny1) = .lt ∧
      zipperDeltaCmp testLaws mInc0 mAny1 = .gt ∧
      termCmp (applyNormMove testLaws mInc0) (applyNormMove testLaws mAny1) = .gt := by
  dsimp only
  have hRoot : IsCanonical testLaws (.app .pair [.atom .tagB, .atom .tagC]) := by
    refine ⟨⟨trivial, trivial, trivial⟩, rfl⟩
  have hmDec0 : ValidMove testLaws (.app .pair [.atom .tagB, .atom .tagC])
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagA)⟩ :=
    ⟨rfl, ⟨rfl, trivial⟩, trivial⟩
  have hmInc0 : ValidMove testLaws (.app .pair [.atom .tagB, .atom .tagC])
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagD)⟩ :=
    ⟨rfl, ⟨rfl, trivial⟩, trivial⟩
  have hmAny1 : ValidMove testLaws (.app .pair [.atom .tagB, .atom .tagC])
      ⟨[.rigidF .pair [.atom .tagB] []], .term (.atom .tagC) (.atom .tagA)⟩ :=
    ⟨rfl, ⟨rfl, trivial⟩, trivial⟩
  have h1 := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hmDec0 hmAny1
  have h2 := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hmInc0 hmAny1
  have hev1 : termCmp (applyNormMove testLaws
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagA)⟩)
      (applyNormMove testLaws
      ⟨[.rigidF .pair [.atom .tagB] []], .term (.atom .tagC) (.atom .tagA)⟩) = .lt := by
    decide
  have hev2 : termCmp (applyNormMove testLaws
      ⟨[.rigidF .pair [] [.atom .tagC]], .term (.atom .tagB) (.atom .tagD)⟩)
      (applyNormMove testLaws
      ⟨[.rigidF .pair [.atom .tagB] []], .term (.atom .tagC) (.atom .tagA)⟩) = .gt := by
    decide
  exact ⟨h1.trans hev1, hev1, h2.trans hev2, hev2⟩

/-- Positive control 2: disjoint moves inside two separate ambients in a top-level parallel bag
(`bagF` LCA via `MultisetLexDelta`). -/
theorem control_pos_2_bag_disjoint_ambients :
    let amb1 : NormTerm TestHead := .app .amb [.atom .tagA, .atom .tagC]
    let amb2 : NormTerm TestHead := .app .amb [.atom .tagB, .atom .tagD]
    let m1 : Move TestHead :=
      ⟨[.rigidF .amb [.atom .tagA] [], .bagF pParSpec {amb2}], .term (.atom .tagC) (.atom .tagD)⟩
    let m2 : Move TestHead :=
      ⟨[.rigidF .amb [.atom .tagB] [], .bagF pParSpec {amb1}], .term (.atom .tagD) (.atom .tagA)⟩
    zipperDeltaCmp testLaws m1 m2 = .gt ∧
      termCmp (applyNormMove testLaws m1) (applyNormMove testLaws m2) = .gt := by
  dsimp only
  let amb1 : NormTerm TestHead := .app .amb [.atom .tagA, .atom .tagC]
  let amb2 : NormTerm TestHead := .app .amb [.atom .tagB, .atom .tagD]
  let amb1' : NormTerm TestHead := .app .amb [.atom .tagA, .atom .tagD]
  let amb2' : NormTerm TestHead := .app .amb [.atom .tagB, .atom .tagA]
  let root : NormTerm TestHead := .app .pPar [amb1, amb2]
  have hle12 : amb1 ≤ amb2 := by decide
  have hle1'2 : amb1' ≤ amb2 := by decide
  have hle12' : amb1 ≤ amb2' := by decide
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨⟨⟨trivial, trivial, trivial⟩, rfl⟩, ⟨⟨trivial, trivial, trivial⟩, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({amb1, amb2} : Multiset (NormTerm TestHead))) =
      .app .pPar [amb1, amb2]
    rw [toSortedList_pair hle12]
    rfl
  have hm1 : ValidMove testLaws root
      ⟨[.rigidF .amb [.atom .tagA] [], .bagF pParSpec {amb2}], .term (.atom .tagC) (.atom .tagD)⟩ := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({amb1, amb2} : Multiset (NormTerm TestHead))) = root
    rw [toSortedList_pair hle12]
  have hm2 : ValidMove testLaws root
      ⟨[.rigidF .amb [.atom .tagB] [], .bagF pParSpec {amb1}], .term (.atom .tagD) (.atom .tagA)⟩ := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({amb2, amb1} : Multiset (NormTerm TestHead))) = root
    have hcomm : ({amb2, amb1} : Multiset (NormTerm TestHead)) = {amb1, amb2} := Multiset.pair_comm amb2 amb1
    rw [hcomm, toSortedList_pair hle12]
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hm1 hm2
  have hnorm1 : applyNormMove testLaws
      ⟨[.rigidF .amb [.atom .tagA] [], .bagF pParSpec {amb2}], .term (.atom .tagC) (.atom .tagD)⟩ =
      .app .pPar [amb1', amb2] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({amb1', amb2} : Multiset (NormTerm TestHead))) =
      .app .pPar [amb1', amb2]
    rw [toSortedList_pair hle1'2]
    rfl
  have hnorm2 : applyNormMove testLaws
      ⟨[.rigidF .amb [.atom .tagB] [], .bagF pParSpec {amb1}], .term (.atom .tagD) (.atom .tagA)⟩ =
      .app .pPar [amb1, amb2'] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({amb2', amb1} : Multiset (NormTerm TestHead))) =
      .app .pPar [amb1, amb2']
    have hcomm : ({amb2', amb1} : Multiset (NormTerm TestHead)) = {amb1, amb2'} := Multiset.pair_comm amb2' amb1
    rw [hcomm, toSortedList_pair hle12']
    rfl
  have hev : termCmp (.app .pPar [amb1', amb2]) (.app .pPar [amb1, amb2']) = .gt := by decide
  rw [hnorm1, hnorm2] at hcmp ⊢
  exact ⟨hcmp.trans hev, hev⟩

/-- Positive control 3: moves inside a binder `lam` strictly preserve structural order. -/
theorem control_pos_3_binder_lam :
    let m1 : Move TestHead :=
      ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagA)⟩
    let m2 : Move TestHead :=
      ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagC)⟩
    zipperDeltaCmp testLaws m1 m2 = .lt ∧
      termCmp (applyNormMove testLaws m1) (applyNormMove testLaws m2) = .lt := by
  dsimp only
  have hRoot : IsCanonical testLaws (.lam (.app .pair [.bvar 0, .atom .tagB])) :=
    ⟨⟨trivial, trivial, trivial⟩, rfl⟩
  have hm1 : ValidMove testLaws (.lam (.app .pair [.bvar 0, .atom .tagB]))
      ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagA)⟩ :=
    ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
  have hm2 : ValidMove testLaws (.lam (.app .pair [.bvar 0, .atom .tagB]))
      ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagC)⟩ :=
    ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hm1 hm2
  have hev : termCmp
      (applyNormMove testLaws ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagA)⟩)
      (applyNormMove testLaws ⟨[.rigidF .pair [.bvar 0] [], .lamF], .term (.atom .tagB) (.atom .tagC)⟩) = .lt := by
    decide
  exact ⟨hcmp.trans hev, hev⟩

/-- Positive control 4: flattening lift — a member rewriting to `pPar [atom tagA, atom tagD]`
lifts into the enclosing `pPar` bag and agrees with full normalized comparison. -/
theorem control_pos_4_flattening_lift :
    let amb0 : NormTerm TestHead := .app .amb [.atom .tagA, .atom .tagB]
    let mFlat : Move TestHead :=
      ⟨[.bagF pParSpec {.atom .tagC}], .term amb0 (.app .pPar [.atom .tagA, .atom .tagD])⟩
    let mOther : Move TestHead :=
      ⟨[.bagF pParSpec {amb0}], .term (.atom .tagC) (.atom .tagB)⟩
    (liftMove testLaws mFlat).zipper = [] ∧
      applyNormMove testLaws mFlat = .app .pPar [.atom .tagA, .atom .tagC, .atom .tagD] ∧
      zipperDeltaCmp testLaws mFlat mOther = .lt ∧
      termCmp (applyNormMove testLaws mFlat) (applyNormMove testLaws mOther) = .lt := by
  dsimp only
  let amb0 : NormTerm TestHead := .app .amb [.atom .tagA, .atom .tagB]
  let root : NormTerm TestHead := .app .pPar [.atom .tagC, amb0]
  let mFlat : Move TestHead :=
    ⟨[.bagF pParSpec {.atom .tagC}], .term amb0 (.app .pPar [.atom .tagA, .atom .tagD])⟩
  let mOther : Move TestHead :=
    ⟨[.bagF pParSpec {amb0}], .term (.atom .tagC) (.atom .tagB)⟩
  have hleCA : NormTerm.atom .tagC ≤ amb0 := by decide
  have hleBA : NormTerm.atom .tagB ≤ amb0 := by decide
  have hleAD : (NormTerm.atom TestHead.tagA : NormTerm TestHead) ≤ .atom .tagD := by decide
  have hleAC : (NormTerm.atom TestHead.tagA : NormTerm TestHead) ≤ .atom .tagC := by decide
  have hleCD : (NormTerm.atom TestHead.tagC : NormTerm TestHead) ≤ .atom .tagD := by decide
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨trivial, ⟨⟨trivial, trivial, trivial⟩, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagC, amb0} : Multiset (NormTerm TestHead))) =
      .app .pPar [.atom .tagC, amb0]
    rw [toSortedList_pair hleCA]
    rfl
  have hnew_can : IsCanonical testLaws (.app .pPar [.atom .tagA, .atom .tagD]) := by
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagA, .atom .tagD} : Multiset (NormTerm TestHead))) =
      .app .pPar [.atom .tagA, .atom .tagD]
    rw [toSortedList_pair hleAD]
    rfl
  have hmFlat : ValidMove testLaws root mFlat := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, hnew_can⟩
    change NormTerm.app .pPar (toSortedList ({amb0, .atom .tagC} : Multiset (NormTerm TestHead))) = root
    rw [Multiset.pair_comm amb0 (.atom .tagC), toSortedList_pair hleCA]
  have hmOther : ValidMove testLaws root mOther := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({.atom .tagC, amb0} : Multiset (NormTerm TestHead))) = root
    rw [toSortedList_pair hleCA]
  have hlift_z : (liftMove testLaws mFlat).zipper = [] := by
    have hloc : liftLocalEdit testLaws mFlat =
        ⟨[], .bag pParSpec (amb0 ::ₘ {.atom .tagC}) {amb0}
          (([NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagD] : List (NormTerm TestHead)) :
            Multiset (NormTerm TestHead))⟩ := by
      unfold liftLocalEdit liftTerm
      simp only [mFlat, triggersCarrier, pParSpec, openMembers, mayCollapseLen,
        Multiset.card_singleton, Multiset.coe_card,
        decide_true, Bool.or_true, Bool.true_and, ↓reduceIte]
      rfl
    unfold liftMove
    rw [hloc, liftSetCollisions]
    rfl
  have hnorm1 : applyNormMove testLaws mFlat = .app .pPar [.atom .tagA, .atom .tagC, .atom .tagD] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, mFlat, toSortedList_singleton]
    have htri : (([NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagD, NormTerm.atom TestHead.tagC] :
          List (NormTerm TestHead)) : Multiset (NormTerm TestHead)) =
        ({NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagC, NormTerm.atom TestHead.tagD} :
          Multiset (NormTerm TestHead)) := by decide
    change wrapCarrier pParSpec (toSortedList (([NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagD,
        NormTerm.atom TestHead.tagC] : List (NormTerm TestHead)) : Multiset (NormTerm TestHead))) = _
    rw [htri, toSortedList_triple hleAC hleCD]
    rfl
  have hnorm2 : applyNormMove testLaws mOther = .app .pPar [.atom .tagB, amb0] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, mOther, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagB, amb0} : Multiset (NormTerm TestHead))) = _
    rw [toSortedList_pair hleBA]
    rfl
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hmFlat hmOther
  have hev : termCmp (.app .pPar [.atom .tagA, .atom .tagC, .atom .tagD])
      (.app .pPar [.atom .tagB, amb0]) = .lt := by decide
  rw [hnorm1, hnorm2] at hcmp ⊢
  exact ⟨hlift_z, rfl, hcmp.trans hev, hev⟩

/-- Positive control 5: multi-level chain lift — dropping `atom tagB` inside
`nQuote (pPar [atom tagB, pDrop (atom tagA)])` absorbs `pZero`, singleton-unwraps `pPar` to
`pDrop (atom tagA)`, and cancels `nQuote (pDrop (atom tagA))` to `atom tagA` (lifting 2 levels). -/
theorem control_pos_5_multilevel_chain_lift :
    let dropA : NormTerm TestHead := .app .pDrop [.atom .tagA]
    let mChain : Move TestHead :=
      ⟨[.bagF pParSpec {dropA}, .rigidF .nQuote [] []], .term (.atom .tagB) (.atom .pZero)⟩
    let mStay : Move TestHead :=
      ⟨[.bagF pParSpec {dropA}, .rigidF .nQuote [] []], .term (.atom .tagB) (.atom .tagC)⟩
    (liftMove testLaws mChain).zipper = [] ∧
      applyNormMove testLaws mChain = .atom .tagA ∧
      zipperDeltaCmp testLaws mChain mStay = .lt ∧
      termCmp (applyNormMove testLaws mChain) (applyNormMove testLaws mStay) = .lt := by
  dsimp only
  let dropA : NormTerm TestHead := .app .pDrop [.atom .tagA]
  let root : NormTerm TestHead := .app .nQuote [.app .pPar [.atom .tagB, dropA]]
  let mChain : Move TestHead :=
    ⟨[.bagF pParSpec {dropA}, .rigidF .nQuote [] []], .term (.atom .tagB) (.atom .pZero)⟩
  let mStay : Move TestHead :=
    ⟨[.bagF pParSpec {dropA}, .rigidF .nQuote [] []], .term (.atom .tagB) (.atom .tagC)⟩
  have hleBD : NormTerm.atom .tagB ≤ dropA := by decide
  have hleCD : NormTerm.atom .tagC ≤ dropA := by decide
  have hParCan : IsCanonical testLaws (.app .pPar [.atom .tagB, dropA]) := by
    refine ⟨⟨trivial, ⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagB, dropA} : Multiset (NormTerm TestHead))) = _
    rw [toSortedList_pair hleBD]
    rfl
  have hRoot : IsCanonical testLaws root := ⟨⟨hParCan, trivial⟩, rfl⟩
  have hmChain : ValidMove testLaws root mChain := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, rfl, trivial⟩, trivial⟩
    change NormTerm.app .nQuote [.app .pPar (toSortedList ({.atom .tagB, dropA} : Multiset _))] = root
    rw [toSortedList_pair hleBD]
  have hmStay : ValidMove testLaws root mStay := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, rfl, trivial⟩, trivial⟩
    change NormTerm.app .nQuote [.app .pPar (toSortedList ({.atom .tagB, dropA} : Multiset _))] = root
    rw [toSortedList_pair hleBD]
  have hlift_z : (liftMove testLaws mChain).zipper = [] := by
    have hloc : liftLocalEdit testLaws mChain =
        ⟨[], .term (rawFrame (.rigidF .nQuote [] []) (rawFrame (.bagF pParSpec {dropA}) (.atom .tagB)))
          (.atom .tagA)⟩ := by
      unfold liftLocalEdit liftTerm
      simp only [mChain, triggersCarrier, pParSpec, openMembers, mayCollapseLen,
        Multiset.card_singleton, Multiset.coe_nil, Multiset.card_zero, add_zero,
        decide_true, Bool.true_or, Bool.true_and, ↓reduceIte, toSortedList_singleton,
        collapses, wrapCarrier, dropA]
      rfl
    unfold liftMove
    rw [hloc, liftSetCollisions]
    rfl
  have hnorm1 : applyNormMove testLaws mChain = .atom .tagA := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, openMembers, mChain, toSortedList_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change normApp testLaws .nQuote [wrapCarrier pParSpec (toSortedList ({dropA} : Multiset _))] = _
    rw [toSortedList_singleton]
    rfl
  have hnorm2 : applyNormMove testLaws mStay = .app .nQuote [.app .pPar [.atom .tagC, dropA]] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, mStay, toSortedList_singleton]
    change normApp testLaws .nQuote [wrapCarrier pParSpec (toSortedList ({.atom .tagC, dropA} : Multiset _))] = _
    rw [toSortedList_pair hleCD]
    rfl
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hmChain hmStay
  have hev : termCmp (.atom .tagA) (.app .nQuote [.app .pPar [.atom .tagC, dropA]]) = .lt := rfl
  rw [hnorm1, hnorm2] at hcmp ⊢
  exact ⟨hlift_z, rfl, hcmp.trans hev, hev⟩

/-- Positive control 6: alpha-equivalence invariance on `SpelledTerm` (`(x. x)` vs `(y. y)` and
nested binders `(x. y. pair(x, y))` vs `(a. b. pair(a, b))`). -/
theorem control_pos_6_alpha_invariance :
    let idX : SpelledTerm TestHead := .lam "x" (.bvar 0)
    let idY : SpelledTerm TestHead := .lam "y" (.bvar 0)
    let nested1 : SpelledTerm TestHead := .lam "x" (.lam "y" (.app .pair [.bvar 1, .bvar 0]))
    let nested2 : SpelledTerm TestHead := .lam "a" (.lam "b" (.app .pair [.bvar 1, .bvar 0]))
    AlphaEquiv idX idY ∧ eraseNames idX = eraseNames idY ∧
      termCmp (eraseNames idX) (eraseNames idY) = .eq ∧
      AlphaEquiv nested1 nested2 ∧ eraseNames nested1 = eraseNames nested2 ∧
      termCmp (eraseNames nested1) (eraseNames nested2) = .eq := by
  dsimp only
  have h1 : AlphaEquiv (SpelledTerm.lam (H := TestHead) "x" (.bvar 0)) (.lam "y" (.bvar 0)) :=
    .lam "x" "y" (.bvar 0)
  have h2 : AlphaEquiv
      (SpelledTerm.lam (H := TestHead) "x" (.lam "y" (.app .pair [.bvar 1, .bvar 0])))
      (.lam "a" (.lam "b" (.app .pair [.bvar 1, .bvar 0]))) :=
    .lam "x" "a" (.lam "y" "b" (.app TestHead.pair (.cons (.bvar 1) (.cons (.bvar 0) .nil))))
  obtain ⟨heq1, hcmp1⟩ := eraseNames_alpha_invariant h1
  obtain ⟨heq2, hcmp2⟩ := eraseNames_alpha_invariant h2
  exact ⟨h1, heq1, hcmp1, h2, heq2, hcmp2⟩

/-- Positive control 7: streaming `foldMinMove` over 4 candidate moves at different places
(including flattening and unit-collapse) selects the exact minimum normalized successor,
winning with `pPar [atom tagA, atom tagC, atom tagD]`. -/
theorem control_pos_7_streaming_min_successor :
    let amb0 : NormTerm TestHead := .app .amb [.atom .tagB, .atom .tagC]
    let m1 : Move TestHead :=
      ⟨[.rigidF .amb [.atom .tagB] [], .bagF pParSpec {.atom .tagC}], .term (.atom .tagC) (.atom .tagD)⟩
    let m2 : Move TestHead :=
      ⟨[.bagF pParSpec {.atom .tagC}], .term amb0 (.app .pPar [.atom .tagA, .atom .tagD])⟩
    let m3 : Move TestHead :=
      ⟨[.bagF pParSpec {amb0}], .term (.atom .tagC) (.atom .pZero)⟩
    let m4 : Move TestHead :=
      ⟨[.rigidF .amb [] [.atom .tagC], .bagF pParSpec {.atom .tagC}], .term (.atom .tagB) (.atom .tagA)⟩
    (∀ m ∈ [m1, m2, m3, m4],
      applyNormMove testLaws (foldMinMove testLaws m1 [m2, m3, m4]) ≤ applyNormMove testLaws m) ∧
    applyNormMove testLaws (foldMinMove testLaws m1 [m2, m3, m4]) =
      .app .pPar [.atom .tagA, .atom .tagC, .atom .tagD] := by
  dsimp only
  let amb0 : NormTerm TestHead := .app .amb [.atom .tagB, .atom .tagC]
  let root : NormTerm TestHead := .app .pPar [.atom .tagC, amb0]
  let m1 : Move TestHead :=
    ⟨[.rigidF .amb [.atom .tagB] [], .bagF pParSpec {.atom .tagC}], .term (.atom .tagC) (.atom .tagD)⟩
  let m2 : Move TestHead :=
    ⟨[.bagF pParSpec {.atom .tagC}], .term amb0 (.app .pPar [.atom .tagA, .atom .tagD])⟩
  let m3 : Move TestHead :=
    ⟨[.bagF pParSpec {amb0}], .term (.atom .tagC) (.atom .pZero)⟩
  let m4 : Move TestHead :=
    ⟨[.rigidF .amb [] [.atom .tagC], .bagF pParSpec {.atom .tagC}], .term (.atom .tagB) (.atom .tagA)⟩
  have hleCA : NormTerm.atom .tagC ≤ amb0 := by decide
  have hleAD : (NormTerm.atom TestHead.tagA : NormTerm TestHead) ≤ .atom .tagD := by decide
  have hleAC : (NormTerm.atom TestHead.tagA : NormTerm TestHead) ≤ .atom .tagC := by decide
  have hleCD : (NormTerm.atom TestHead.tagC : NormTerm TestHead) ≤ .atom .tagD := by decide
  have hleC1 : (NormTerm.atom TestHead.tagC : NormTerm TestHead) ≤
      .app .amb [.atom .tagB, .atom .tagD] := by decide
  have hleC4 : (NormTerm.atom TestHead.tagC : NormTerm TestHead) ≤
      .app .amb [.atom .tagA, .atom .tagC] := by decide
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨trivial, ⟨⟨trivial, trivial, trivial⟩, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagC, amb0} : Multiset (NormTerm TestHead))) = _
    rw [toSortedList_pair hleCA]
    rfl
  have hnew2 : IsCanonical testLaws (.app .pPar [.atom .tagA, .atom .tagD]) := by
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({.atom .tagA, .atom .tagD} : Multiset (NormTerm TestHead))) = _
    rw [toSortedList_pair hleAD]
    rfl
  have hm1 : ValidMove testLaws root m1 := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({amb0, .atom .tagC} : Multiset _)) = root
    rw [Multiset.pair_comm amb0 (.atom .tagC), toSortedList_pair hleCA]
  have hm2 : ValidMove testLaws root m2 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, hnew2⟩
    change NormTerm.app .pPar (toSortedList ({amb0, .atom .tagC} : Multiset _)) = root
    rw [Multiset.pair_comm amb0 (.atom .tagC), toSortedList_pair hleCA]
  have hm3 : ValidMove testLaws root m3 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({.atom .tagC, amb0} : Multiset _)) = root
    rw [toSortedList_pair hleCA]
  have hm4 : ValidMove testLaws root m4 := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({amb0, .atom .tagC} : Multiset _)) = root
    rw [Multiset.pair_comm amb0 (.atom .tagC), toSortedList_pair hleCA]
  have hopt : ∀ m ∈ [m1, m2, m3, m4],
      applyNormMove testLaws (foldMinMove testLaws m1 [m2, m3, m4]) ≤ applyNormMove testLaws m := by
    apply foldMinMove_eq_minSuccessor testLaws_valid hRoot
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  have hnorm1 : applyNormMove testLaws m1 =
      .app .pPar [.atom .tagC, .app .amb [.atom .tagB, .atom .tagD]] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m1, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({.app .amb [.atom .tagB, .atom .tagD], .atom .tagC} :
      Multiset _)) = _
    rw [Multiset.pair_comm (NormTerm.app TestHead.amb [.atom .tagB, .atom .tagD]) (.atom .tagC),
      toSortedList_pair hleC1]
    rfl
  have hnorm2 : applyNormMove testLaws m2 = .app .pPar [.atom .tagA, .atom .tagC, .atom .tagD] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m2, toSortedList_singleton]
    have htri : (([NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagD, NormTerm.atom TestHead.tagC] :
          List (NormTerm TestHead)) : Multiset (NormTerm TestHead)) =
        ({NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagC, NormTerm.atom TestHead.tagD} :
          Multiset (NormTerm TestHead)) := by decide
    change wrapCarrier pParSpec (toSortedList (([NormTerm.atom TestHead.tagA, NormTerm.atom TestHead.tagD,
        NormTerm.atom TestHead.tagC] : List (NormTerm TestHead)) : Multiset (NormTerm TestHead))) = _
    rw [htri, toSortedList_triple hleAC hleCD]
    rfl
  have hnorm3 : applyNormMove testLaws m3 = amb0 := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, openMembers, m3, toSortedList_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({amb0} : Multiset _)) = amb0
    rw [toSortedList_singleton]
    rfl
  have hnorm4 : applyNormMove testLaws m4 =
      .app .pPar [.atom .tagC, .app .amb [.atom .tagA, .atom .tagC]] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m4, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({.app .amb [.atom .tagA, .atom .tagC], .atom .tagC} :
      Multiset _)) = _
    rw [Multiset.pair_comm (NormTerm.app TestHead.amb [.atom .tagA, .atom .tagC]) (.atom .tagC),
      toSortedList_pair hleC4]
    rfl
  refine ⟨hopt, ?_⟩
  have hmem := foldMinMove_mem testLaws m1 [m2, m3, m4]
  have hle2 := hopt m2 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with heq | heq | heq | heq
  · rw [heq, hnorm1, hnorm2] at hle2
    exact absurd hle2 (by decide)
  · rw [heq, hnorm2]
  · rw [heq, hnorm3, hnorm2] at hle2
    exact absurd hle2 (by decide)
  · rw [heq, hnorm4, hnorm2] at hle2
    exact absurd hle2 (by decide)

/-- Negative control 1: un-lifted flattening FAILS — treating `pPar [app tagC [], app tagC []]`
as an opaque single-member replacement inside `pPar` produces `.lt`, the exact opposite of the
true normalized comparison `.gt` (which `zipperDeltaCmp` returns). -/
theorem control_neg_1_unlifted_flattening_fails :
    let tB : NormTerm TestHead := .app .tagB []
    let tC : NormTerm TestHead := .app .tagC []
    let tD : NormTerm TestHead := .app .tagD []
    let m1 : Move TestHead := ⟨[.bagF pParSpec {tD}], .term tB (.app .pPar [tC, tC])⟩
    let m2 : Move TestHead := ⟨[.bagF pParSpec {tB}], .term tD tC⟩
    termCmp (applyRawMove m1) (applyRawMove m2) = .lt ∧
      termCmp (applyNormMove testLaws m1) (applyNormMove testLaws m2) = .gt ∧
      zipperDeltaCmp testLaws m1 m2 = .gt := by
  dsimp only
  let tB : NormTerm TestHead := .app .tagB []
  let tC : NormTerm TestHead := .app .tagC []
  let tD : NormTerm TestHead := .app .tagD []
  let pCC : NormTerm TestHead := .app .pPar [tC, tC]
  let root : NormTerm TestHead := .app .pPar [tB, tD]
  let m1 : Move TestHead := ⟨[.bagF pParSpec {tD}], .term tB pCC⟩
  let m2 : Move TestHead := ⟨[.bagF pParSpec {tB}], .term tD tC⟩
  have hleBD : tB ≤ tD := by decide
  have hleBC : tB ≤ tC := by decide
  have hleCC : tC ≤ tC := le_rfl
  have hleCD : tC ≤ tD := by decide
  have hleP : pCC ≤ tD := by decide
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({tB, tD} : Multiset _)) = _
    rw [toSortedList_pair hleBD]
    rfl
  have hpCC_can : IsCanonical testLaws pCC := by
    refine ⟨⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({tC, tC} : Multiset _)) = _
    rw [toSortedList_pair hleCC]
    rfl
  have hm1 : ValidMove testLaws root m1 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, hpCC_can⟩
    change NormTerm.app .pPar (toSortedList ({tB, tD} : Multiset _)) = root
    rw [toSortedList_pair hleBD]
  have hm2 : ValidMove testLaws root m2 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, ⟨trivial, rfl⟩⟩
    change NormTerm.app .pPar (toSortedList ({tD, tB} : Multiset _)) = root
    rw [Multiset.pair_comm tD tB, toSortedList_pair hleBD]
  have hraw1 : applyRawMove m1 = .app .pPar [pCC, tD] := by
    change NormTerm.app .pPar (toSortedList ({pCC, tD} : Multiset _)) = _
    rw [toSortedList_pair hleP]
  have hraw2 : applyRawMove m2 = .app .pPar [tB, tC] := by
    change NormTerm.app .pPar (toSortedList ({tC, tB} : Multiset _)) = _
    rw [Multiset.pair_comm tC tB, toSortedList_pair hleBC]
  have hnorm1 : applyNormMove testLaws m1 = .app .pPar [tC, tC, tD] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m1, pCC, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({tC, tC, tD} : Multiset _)) = _
    rw [toSortedList_triple hleCC hleCD]
    rfl
  have hnorm2 : applyNormMove testLaws m2 = .app .pPar [tB, tC] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m2, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({tC, tB} : Multiset _)) = _
    rw [Multiset.pair_comm tC tB, toSortedList_pair hleBC]
    rfl
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hm1 hm2
  have hevRaw : termCmp (.app .pPar [pCC, tD]) (.app .pPar [tB, tC]) = .lt := by decide
  have hevNorm : termCmp (.app .pPar [tC, tC, tD]) (.app .pPar [tB, tC]) = .gt := by decide
  rw [hnorm1, hnorm2] at hcmp ⊢
  rw [hraw1, hraw2]
  exact ⟨hevRaw, hevNorm, hcmp.trans hevNorm⟩

/-- Negative control 2: un-lifted singleton collapse FAILS — comparing `[app tagA []]` vs
`[app tagA [], app tagC []]` as bags yields `.lt`, whereas singleton-unwrapping `app tagA []`
against `app pPar [app tagA [], app tagC []]` (with `pPar < tagA`) yields `.gt` (matching
`zipperDeltaCmp`). -/
theorem control_neg_2_unlifted_singleton_collapse_fails :
    let tA : NormTerm TestHead := .app .tagA []
    let tB : NormTerm TestHead := .app .tagB []
    let tC : NormTerm TestHead := .app .tagC []
    let m1 : Move TestHead := ⟨[.bagF pParSpec {tA}], .term tB (.atom .pZero)⟩
    let m2 : Move TestHead := ⟨[.bagF pParSpec {tA}], .term tB tC⟩
    listCmp [tA] [tA, tC] = .lt ∧
      termCmp (applyNormMove testLaws m1) (applyNormMove testLaws m2) = .gt ∧
      zipperDeltaCmp testLaws m1 m2 = .gt := by
  dsimp only
  let tA : NormTerm TestHead := .app .tagA []
  let tB : NormTerm TestHead := .app .tagB []
  let tC : NormTerm TestHead := .app .tagC []
  let root : NormTerm TestHead := .app .pPar [tA, tB]
  let m1 : Move TestHead := ⟨[.bagF pParSpec {tA}], .term tB (.atom .pZero)⟩
  let m2 : Move TestHead := ⟨[.bagF pParSpec {tA}], .term tB tC⟩
  have hleAB : tA ≤ tB := by decide
  have hleAC : tA ≤ tC := by decide
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pParSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({tA, tB} : Multiset _)) = _
    rw [toSortedList_pair hleAB]
    rfl
  have hm1 : ValidMove testLaws root m1 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, trivial⟩
    change NormTerm.app .pPar (toSortedList ({tB, tA} : Multiset _)) = root
    rw [Multiset.pair_comm tB tA, toSortedList_pair hleAB]
  have hm2 : ValidMove testLaws root m2 := by
    refine ⟨?_, ⟨⟨by simp [testLaws], rfl⟩, trivial⟩, ⟨trivial, rfl⟩⟩
    change NormTerm.app .pPar (toSortedList ({tB, tA} : Multiset _)) = root
    rw [Multiset.pair_comm tB tA, toSortedList_pair hleAB]
  have hnorm1 : applyNormMove testLaws m1 = tA := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, openMembers, m1, toSortedList_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change wrapCarrier pParSpec (toSortedList ({tA} : Multiset _)) = tA
    rw [toSortedList_singleton]
    rfl
  have hnorm2 : applyNormMove testLaws m2 = .app .pPar [tA, tC] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pParSpec, canonicalizeMembers, m2, toSortedList_singleton]
    change wrapCarrier pParSpec (toSortedList ({tC, tA} : Multiset _)) = _
    rw [Multiset.pair_comm tC tA, toSortedList_pair hleAC]
    rfl
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hm1 hm2
  have hevBag : listCmp [tA] [tA, tC] = .lt := by decide
  have hevNorm : termCmp tA (.app .pPar [tA, tC]) = .gt := by decide
  rw [hnorm1, hnorm2] at hcmp ⊢
  exact ⟨hevBag, hevNorm, hcmp.trans hevNorm⟩

/-- Negative control 3: un-shifted binder move FAILS — moving `app pair [bvar 0, atom tagA]`
under a binder alongside sibling `app pair [bvar 0, atom tagB]` without shifting (`bvar 0 → bvar 1`)
reverses their relative order and yields a strictly different sorted bag. -/
theorem control_neg_3_unshifted_binder_move_fails :
    let incoming : NormTerm TestHead := .app .pair [.bvar 0, .atom .tagA]
    let sibling : NormTerm TestHead := .app .pair [.bvar 0, .atom .tagB]
    let shifted : NormTerm TestHead := deBruijnShift 0 1 incoming
    termCmp incoming sibling = .lt ∧
      termCmp shifted sibling = .gt ∧
      toSortedList ({incoming, sibling} : Multiset (NormTerm TestHead)) = [incoming, sibling] ∧
      toSortedList ({shifted, sibling} : Multiset (NormTerm TestHead)) = [sibling, shifted] ∧
      toSortedList ({incoming, sibling} : Multiset (NormTerm TestHead)) ≠
        toSortedList ({shifted, sibling} : Multiset (NormTerm TestHead)) := by
  dsimp only
  let incoming : NormTerm TestHead := .app .pair [.bvar 0, .atom .tagA]
  let sibling : NormTerm TestHead := .app .pair [.bvar 0, .atom .tagB]
  let shifted : NormTerm TestHead := deBruijnShift 0 1 incoming
  have hle1 : incoming ≤ sibling := by decide
  have hle2 : sibling ≤ shifted := by decide
  have hs1 : toSortedList ({incoming, sibling} : Multiset (NormTerm TestHead)) = [incoming, sibling] :=
    toSortedList_pair hle1
  have hs2 : toSortedList ({shifted, sibling} : Multiset (NormTerm TestHead)) = [sibling, shifted] := by
    rw [Multiset.pair_comm shifted sibling]
    exact toSortedList_pair hle2
  refine ⟨by decide, by decide, hs1, hs2, ?_⟩
  rw [hs1, hs2]
  decide

mutual
  /-- Naive display-name-sensitive comparator that wrongly compares binder strings. -/
  def spelledCmpWithNames {H : Type*} [LinearOrder H] : SpelledTerm H → SpelledTerm H → Ordering
    | .atom a₁, .atom a₂ => cmpOfLT a₁ a₂
    | .atom _, _ => .lt
    | .bvar _, .atom _ => .gt
    | .bvar i₁, .bvar i₂ => cmpOfLT i₁ i₂
    | .bvar _, _ => .lt
    | .lam _ _, .atom _ => .gt
    | .lam _ _, .bvar _ => .gt
    | .lam n₁ b₁, .lam n₂ b₂ =>
        match compare n₁ n₂ with
        | .eq => spelledCmpWithNames b₁ b₂
        | o => o
    | .lam _ _, .app _ _ => .lt
    | .app _ _, .atom _ => .gt
    | .app _ _, .bvar _ => .gt
    | .app _ _, .lam _ _ => .gt
    | .app h₁ xs₁, .app h₂ xs₂ =>
        match cmpOfLT h₁ h₂ with
        | .eq => spelledListCmpWithNames xs₁ xs₂
        | o => o

  /-- Mutual helper for `spelledCmpWithNames`. -/
  def spelledListCmpWithNames {H : Type*} [LinearOrder H] :
      List (SpelledTerm H) → List (SpelledTerm H) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
        match spelledCmpWithNames x y with
        | .eq => spelledListCmpWithNames xs ys
        | o => o
end

/-- Negative control 4: display-name ordering FAILS — comparing `SpelledTerm` by binder names
distinguishes the alpha-equivalent terms `(a. a)` and `(z. z)`, whereas `eraseNames` + `termCmp`
identifies them. -/
theorem control_neg_4_display_name_order_fails :
    let s₁ : SpelledTerm TestHead := .lam "a" (.bvar 0)
    let s₂ : SpelledTerm TestHead := .lam "z" (.bvar 0)
    AlphaEquiv s₁ s₂ ∧
      termCmp (eraseNames s₁) (eraseNames s₂) = .eq ∧
      spelledCmpWithNames s₁ s₂ = .lt ∧
      spelledCmpWithNames s₁ s₂ ≠ termCmp (eraseNames s₁) (eraseNames s₂) := by
  dsimp only
  have hα : AlphaEquiv (SpelledTerm.lam (H := TestHead) "a" (.bvar 0)) (.lam "z" (.bvar 0)) :=
    .lam "a" "z" (.bvar 0)
  have hcmp := (eraseNames_alpha_invariant hα).2
  have hbad : spelledCmpWithNames (SpelledTerm.lam (H := TestHead) "a" (.bvar 0))
      (.lam "z" (.bvar 0)) = .lt := by decide
  exact ⟨hα, hcmp, hbad, by rw [hbad, hcmp]; decide⟩

/-- Negative control 5: un-lifted deep set duplicate absorption FAILS — rewriting `tagB ↦ tagA`
inside `pSet [pDrop (atom tagA), pDrop (atom tagB)]` collides with sibling `pDrop (atom tagA)`,
collapsing the flattening set to `pDrop (atom tagA)` (`pSet < pDrop`), flipping the local order
`tagA < tagC` (`.lt`) to true normalized order `.gt` (which `zipperDeltaCmp` recovers via
`liftSetCollisions`). -/
theorem control_neg_5_unlifted_set_duplicate_absorption_fails :
    let dA : NormTerm TestHead := .app .pDrop [.atom .tagA]
    let m1 : Move TestHead :=
      ⟨[.rigidF .pDrop [] [], .setF pSetSpec {dA}], .term (.atom .tagB) (.atom .tagA)⟩
    let m2 : Move TestHead :=
      ⟨[.rigidF .pDrop [] [], .setF pSetSpec {dA}], .term (.atom .tagB) (.atom .tagC)⟩
    termCmp (.atom .tagA : NormTerm TestHead) (.atom .tagC) = .lt ∧
      termCmp (applyNormMove testLaws m1) (applyNormMove testLaws m2) = .gt ∧
      zipperDeltaCmp testLaws m1 m2 = .gt := by
  dsimp only
  let dA : NormTerm TestHead := .app .pDrop [.atom .tagA]
  let dB : NormTerm TestHead := .app .pDrop [.atom .tagB]
  let dC : NormTerm TestHead := .app .pDrop [.atom .tagC]
  let root : NormTerm TestHead := .app .pSet [dA, dB]
  let m1 : Move TestHead :=
    ⟨[.rigidF .pDrop [] [], .setF pSetSpec {dA}], .term (.atom .tagB) (.atom .tagA)⟩
  let m2 : Move TestHead :=
    ⟨[.rigidF .pDrop [] [], .setF pSetSpec {dA}], .term (.atom .tagB) (.atom .tagC)⟩
  have hltAB : dA < dB := by decide
  have hltAC : dA < dC := by decide
  have hnotBA : dB ∉ ({dA} : Finset (NormTerm TestHead)) := by simp [ne_of_gt hltAB]
  have hRoot : IsCanonical testLaws root := by
    refine ⟨⟨⟨⟨trivial, trivial⟩, rfl⟩, ⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩, ?_⟩
    simp only [normApp, testLaws, findCarrier, pSetSpec, canonicalizeMembers, openMembers,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hfin : ([dA, dB] : List (NormTerm TestHead)).toFinset = {dA, dB} := by
      ext x; simp
    change wrapCarrier pSetSpec (toSortedList ([dA, dB] : List _).toFinset.val) = _
    rw [hfin, toSortedList_finset_pair hltAB]
    rfl
  have hm1 : ValidMove testLaws root m1 := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl, hnotBA⟩, trivial⟩, trivial⟩
    change NormTerm.app .pSet (toSortedList (insert dB ({dA} : Finset (NormTerm TestHead))).val) = root
    have hcomm : insert dB ({dA} : Finset (NormTerm TestHead)) = {dA, dB} := by
      ext x; simp [or_comm]
    rw [hcomm, toSortedList_finset_pair hltAB]
  have hm2 : ValidMove testLaws root m2 := by
    refine ⟨?_, ⟨rfl, ⟨by simp [testLaws], rfl, hnotBA⟩, trivial⟩, trivial⟩
    change NormTerm.app .pSet (toSortedList (insert dB ({dA} : Finset (NormTerm TestHead))).val) = root
    have hcomm : insert dB ({dA} : Finset (NormTerm TestHead)) = {dA, dB} := by
      ext x; simp [or_comm]
    rw [hcomm, toSortedList_finset_pair hltAB]
  have hnorm1 : applyNormMove testLaws m1 = dA := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pSetSpec, canonicalizeMembers, openMembers, m1, toSortedList_finset_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hfin : ([dA, dA] : List (NormTerm TestHead)).toFinset = {dA} := by
      ext x; simp
    change wrapCarrier pSetSpec (toSortedList ([dA, dA] : List _).toFinset.val) = dA
    rw [hfin, toSortedList_finset_singleton]
    rfl
  have hnorm2 : applyNormMove testLaws m2 = .app .pSet [dA, dC] := by
    simp only [applyNormMove, normPlug, normEditTerm, normFrame, normApp, testLaws, findCarrier,
      pSetSpec, canonicalizeMembers, openMembers, m2, toSortedList_finset_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hfin : ([dC, dA] : List (NormTerm TestHead)).toFinset = {dA, dC} := by
      ext x; simp [or_comm]
    change wrapCarrier pSetSpec (toSortedList ([dC, dA] : List _).toFinset.val) = _
    rw [hfin, toSortedList_finset_pair hltAC]
    rfl
  have hcmp := zipperDeltaCmp_eq_termCmp testLaws_valid hRoot hm1 hm2
  have hevNorm : termCmp dA (.app .pSet [dA, dC]) = .gt := by decide
  rw [hnorm1, hnorm2] at hcmp ⊢
  exact ⟨by decide, hevNorm, hcmp.trans hevNorm⟩

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ZipperLexDelta
