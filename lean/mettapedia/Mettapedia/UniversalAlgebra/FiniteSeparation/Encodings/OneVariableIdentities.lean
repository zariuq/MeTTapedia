module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.FixedRewriteSystem
public import Mettapedia.UniversalAlgebra.FiniteSeparation.GuardedMonoidPresentations
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms
public import Mathlib.Basic.Finite.Sum

/-!
# Monadic rules as identities in one variable

A *monadic* system (unary symbols, identities `l(x) = r(x)` between words) is translated into
one-variable magma identities. Letter number `i` becomes the shape

    sh i x = rc i x ⋆ x,     rc 0 x = x ⋆ x,     rc (k+1) x = x ⋆ rc k x,

and a word becomes the nested shapes of its letters (outermost letter first).

* A magma satisfying the translated identities acts on itself by the shapes; this action
  satisfies the monadic identities (`finSepU_of_finSepM`).
* An action of the letters on any set `D` extends to a magma on `D ∪ (D × {0 … K-1}) ∪ {⊥}`:
  `y ⋆ y = (y,0)`, `y ⋆ (y,k) = (y,k+1)`, `(y, idx a) ⋆ y = a·y`, the points `(y,k)` and
  `⊥` are idempotent, and every other product is `⊥`. Every one-variable term takes the value
  `u` at an idempotent `u`, so the identities hold there; at a point `y` of `D` a word
  computes the action (`mv_models`). Finite if `D` is finite.

Hence the translation preserves finite separation in both directions (`onevar_iff`) and,
since the construction works for any `D`, separation by arbitrary models.

Applied to the guarded system of a finite group presentation (`GuardedMonoidPresentations`), a word
`w` is separated from the variable by a finite magma satisfying the translated identities
iff `w` survives in some finite quotient of the presented group (`onevar_group`). The
undecidability of the latter for a fixed presentation is a theorem of
Bridson and Wilton (2015, Thm 2.1, after Slobodskoi 1981); it is not proved here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.OneVariableIdentities

open Magma GuardedMonoidPresentations Relation

variable {α : Type}

/-! ## 1. Shapes -/

def rcT (t : MagmaTerm) : ℕ → MagmaTerm
  | 0 => .ap t t
  | k + 1 => .ap t (rcT t k)

def shT (i : ℕ) (t : MagmaTerm) : MagmaTerm := .ap (rcT t i) t

/-- The translation of a word, outermost letter first, around the variable `0`. -/
def wordT (idx : α → ℕ) : List α → MagmaTerm
  | [] => .var 0
  | a :: w => shT (idx a) (wordT idx w)

/-- The translated identities. -/
def transRules (idx : α → ℕ) (R : List (Rule α)) : List (MagmaTerm × MagmaTerm) :=
  R.map fun ρ => (wordT idx ρ.lhs, wordT idx ρ.rhs)

theorem rcT_occurs (t : MagmaTerm) (n : ℕ) : ∀ k, (rcT t k).occurs n = t.occurs n
  | 0 => by simp [rcT, MagmaTerm.occurs]
  | k + 1 => by simp [rcT, MagmaTerm.occurs, rcT_occurs t n k]

theorem wordT_occurs (idx : α → ℕ) (n : ℕ) (hn : n ≠ 0) : ∀ w, (wordT idx w).occurs n = false
  | [] => by simp [wordT, MagmaTerm.occurs, Ne.symm hn]
  | a :: w => by simp [wordT, shT, MagmaTerm.occurs, rcT_occurs, wordT_occurs idx n hn w]

section Values

variable {M : Type} (op : M → M → M)

def rcV (y : M) : ℕ → M
  | 0 => op y y
  | k + 1 => op y (rcV y k)

def shV (i : ℕ) (y : M) : M := op (rcV op y i) y

theorem rcT_eval (γ : ℕ → M) (t : MagmaTerm) : ∀ k, (rcT t k).eval op γ = rcV op (t.eval op γ) k
  | 0 => rfl
  | k + 1 => by simp only [rcT, MagmaTerm.eval, rcV, rcT_eval γ t k]

theorem wordT_eval (idx : α → ℕ) (γ : ℕ → M) : ∀ w : List α,
    (wordT idx w).eval op γ = evalW (fun a => shV op (idx a)) w (γ 0)
  | [] => rfl
  | a :: w => by simp only [wordT, shT, MagmaTerm.eval, rcT_eval, wordT_eval idx γ w, evalW_cons, shV]

end Values

/-- Finite separation for monadic identities (at some point of some finite model). -/
def FinSepU (R : List (Rule α)) (w₁ w₂ : List α) : Prop :=
  ∃ (D : Type) (_ : Finite D) (act : α → D → D) (c₀ : D),
    Models act R ∧ evalW act w₁ c₀ ≠ evalW act w₂ c₀

/-! ## 2. From a magma to an action -/

theorem finSepU_of_finSepM (idx : α → ℕ) (R : List (Rule α)) (w₁ w₂ : List α)
    (h : FinSepM (transRules idx R) (wordT idx w₁) (wordT idx w₂)) : FinSepU R w₁ w₂ := by
  obtain ⟨M, hM, op, hE, γ, hne⟩ := h
  refine ⟨M, hM, fun a => shV op (idx a), γ 0, ?_, ?_⟩
  · intro ρ hρ d
    have := hE _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩) (fun _ => d)
    simpa [wordT_eval] using this
  · rwa [wordT_eval, wordT_eval] at hne

/-! ## 3. From an action to a magma -/

/-- Points, intermediate states `(y, k)`, and `⊥`. -/
inductive MV (D : Type) (K : ℕ) : Type
  | pt (y : D) : MV D K
  | st (y : D) (k : Fin K) : MV D K
  | bot : MV D K

section Model

variable {D : Type} (K : ℕ) (idx : α → ℕ) (act : α → D → D)

open Classical in
noncomputable def mvOp : MV D K → MV D K → MV D K
  | .pt y, .pt y' => if h : y = y' ∧ 0 < K then .st y ⟨0, h.2⟩ else .bot
  | .pt y, .st y' k => if h : y = y' ∧ k.val + 1 < K then .st y ⟨k.val + 1, h.2⟩ else .bot
  | .pt _, .bot => .bot
  | .st y k, .pt y' =>
      if h : y = y' ∧ ∃ a, idx a = k.val then .pt (act (Classical.choose h.2) y) else .bot
  | .st y k, .st y' k' => if y = y' ∧ k = k' then .st y k else .bot
  | .st _ _, .bot => .bot
  | .bot, .pt _ => .bot
  | .bot, .st _ _ => .bot
  | .bot, .bot => .bot

theorem rcV_pt (y : D) : ∀ k (hk : k < K), rcV (mvOp K idx act) (.pt y) k = .st y ⟨k, hk⟩
  | 0, hk => by simp [rcV, mvOp, hk]
  | k + 1, hk => by
      simp only [rcV]
      rw [rcV_pt y k (by omega)]
      simp [mvOp, hk]

theorem shV_pt (hinj : Function.Injective idx) (hK : ∀ a, idx a < K) (a : α) (y : D) :
    shV (mvOp K idx act) (idx a) (.pt y) = .pt (act a y) := by
  simp only [shV]
  rw [rcV_pt K idx act y (idx a) (hK a)]
  have h : y = y ∧ ∃ a', idx a' = (⟨idx a, hK a⟩ : Fin K).val := ⟨rfl, a, rfl⟩
  simp only [mvOp, dite_eq_left h]
  rw [hinj (Classical.choose_spec h.2)]

/-- States and `⊥` are idempotent, so every word fixes them. -/
theorem idem (u : MV D K) (hu : ∀ y, u ≠ .pt y) : mvOp K idx act u u = u := by
  cases u with
  | pt y => exact absurd rfl (hu y)
  | st y k => simp [mvOp]
  | bot => rfl

theorem rcV_idem (u : MV D K) (hu : mvOp K idx act u u = u) : ∀ k, rcV (mvOp K idx act) u k = u
  | 0 => hu
  | k + 1 => by simp only [rcV]; rw [rcV_idem u hu k, hu]

theorem evalW_idem (u : MV D K) (hu : mvOp K idx act u u = u) :
    ∀ w : List α, evalW (fun a => shV (mvOp K idx act) (idx a)) w u = u
  | [] => rfl
  | a :: w => by simp only [evalW_cons, evalW_idem u hu w, shV, rcV_idem K idx act u hu, hu]

theorem evalW_pt (hinj : Function.Injective idx) (hK : ∀ a, idx a < K) (y : D) :
    ∀ w : List α, evalW (fun a => shV (mvOp K idx act) (idx a)) w (.pt y) = .pt (evalW act w y)
  | [] => rfl
  | a :: w => by
      simp only [evalW_cons, evalW_pt hinj hK y w]
      exact shV_pt K idx act hinj hK a _

/-- The magma satisfies the translated identities whenever the action satisfies the
monadic ones. -/
theorem mv_models (hinj : Function.Injective idx) (hK : ∀ a, idx a < K) (R : List (Rule α))
    (hR : Models act R) : MModels (mvOp K idx act) (transRules idx R) := by
  intro r hr γ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
  simp only [wordT_eval]
  cases hγ : γ 0 with
  | pt y => rw [evalW_pt K idx act hinj hK, evalW_pt K idx act hinj hK, hR ρ hρ y]
  | st y k =>
      rw [evalW_idem K idx act _ (idem K idx act _ (by simp)),
        evalW_idem K idx act _ (idem K idx act _ (by simp))]
  | bot =>
      rw [evalW_idem K idx act _ (idem K idx act _ (by simp)),
        evalW_idem K idx act _ (idem K idx act _ (by simp))]

omit idx act in
def mvCode : MV D K → Option D × Option (D × Fin K)
  | .pt y => (some y, none)
  | .st y k => (none, some (y, k))
  | .bot => (none, none)

omit idx act in
theorem mvCode_injective : Function.Injective (mvCode (D := D) K) := by
  intro x y h
  cases x <;> cases y <;> simp_all [mvCode]

omit idx act in
instance [Finite D] : Finite (MV D K) := Finite.of_injective _ (mvCode_injective K)

/-- Separation transfers from the action to the magma. -/
theorem mv_sep (hinj : Function.Injective idx) (hK : ∀ a, idx a < K) {w₁ w₂ : List α} {c₀ : D}
    (hne : evalW act w₁ c₀ ≠ evalW act w₂ c₀) :
    (wordT idx w₁).eval (mvOp K idx act) (fun _ => .pt c₀) ≠
      (wordT idx w₂).eval (mvOp K idx act) (fun _ => .pt c₀) := by
  rw [wordT_eval, wordT_eval, evalW_pt K idx act hinj hK, evalW_pt K idx act hinj hK]
  intro h
  exact hne (MV.pt.inj h)

end Model

/-- Translation theorem. For an injective numbering of the letters, finite separation of
two words under monadic identities is equivalent to finite separation of their translations
under the translated one-variable magma identities. -/
theorem onevar_iff (idx : α → ℕ) (hinj : Function.Injective idx) (K : ℕ) (hK : ∀ a, idx a < K)
    (R : List (Rule α)) (w₁ w₂ : List α) :
    FinSepU R w₁ w₂ ↔ FinSepM (transRules idx R) (wordT idx w₁) (wordT idx w₂) := by
  constructor
  · rintro ⟨D, hD, act, c₀, hR, hne⟩
    exact ⟨MV D K, inferInstance, mvOp K idx act, mv_models K idx act hinj hK R hR,
      fun _ => .pt c₀, mv_sep K idx act hinj hK hne⟩
  · exact finSepU_of_finSepM idx R w₁ w₂

/-! ## 4. The syntactic action: non-equivalent words are separated by some model -/

/-- Words modulo the rules; letters act by prefixing. -/
def synAct (R : List (Rule α)) (a : α) : Quot (Step R) → Quot (Step R) :=
  Quot.lift (fun w => Quot.mk _ (a :: w)) (fun w w' h => Quot.sound (by
    obtain ⟨ρ, hρ, p, q, rfl, rfl⟩ := h
    exact ⟨ρ, hρ, a :: p, q, by simp, by simp⟩))

theorem synAct_evalW (R : List (Rule α)) (v w : List α) :
    evalW (synAct R) v (Quot.mk _ w) = Quot.mk _ (v ++ w) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [evalW_cons, ih]; rfl

theorem synAct_models (R : List (Rule α)) : Models (synAct R) R := by
  intro ρ hρ d
  induction d using Quot.ind with
  | mk w =>
      rw [synAct_evalW, synAct_evalW]
      exact Quot.sound ⟨ρ, hρ, [], w, by simp, by simp⟩

/-- If two words are not equivalent under the monadic rules, some magma (of any size) satisfying the
translated identities separates their translations. -/
theorem sep_of_not_eqv (idx : α → ℕ) (hinj : Function.Injective idx) (K : ℕ)
    (hK : ∀ a, idx a < K) (R : List (Rule α)) {w₁ w₂ : List α}
    (h : ¬ EqvGen (Step R) w₁ w₂) :
    ∃ (M : Type) (op : M → M → M), MModels op (transRules idx R) ∧
      ∃ γ : ℕ → M, (wordT idx w₁).eval op γ ≠ (wordT idx w₂).eval op γ := by
  refine ⟨MV (Quot (Step R)) K, mvOp K idx (synAct R),
    mv_models K idx (synAct R) hinj hK R (synAct_models R), fun _ => .pt (Quot.mk _ []),
    mv_sep K idx (synAct R) hinj hK ?_⟩
  rw [synAct_evalW, synAct_evalW, List.append_nil, List.append_nil]
  intro heq
  exact h (Quot.eqvGen_exact heq)

/-! ## 5. Finite group presentations -/

section Groups

variable {X : Type} [Fintype X] [DecidableEq X]

def letterCode (rs : List (FreeGroup X)) :
    Letter (X × Bool) (GIdx rs) → (X × Bool) ⊕ (GIdx rs) ⊕ (GIdx rs)
  | .base b => .inl b
  | .guard j => .inr (.inl j)
  | .unguard j => .inr (.inr j)

omit [Fintype X] [DecidableEq X] in
theorem letterCode_injective (rs : List (FreeGroup X)) : Function.Injective (letterCode rs) := by
  intro x y h
  cases x <;> cases y <;> simp_all [letterCode]

instance (rs : List (FreeGroup X)) : Finite (Letter (X × Bool) (GIdx rs)) :=
  Finite.of_injective _ (letterCode_injective rs)

/-- For every finite group presentation `⟨X | rs⟩` there is a finite list of identities in one
binary operation and one variable such that, for every element
`w` of the free group: a finite magma satisfying them separates the translation of `w` from the
variable iff `w` survives in some finite quotient of the presented group; and if `w ≠ 1` in the free
group, some magma satisfying them separates the two. -/
theorem onevar_group (rs : List (FreeGroup X)) :
    ∃ (idx : Letter (X × Bool) (GIdx rs) → ℕ) (E1 : List (MagmaTerm × MagmaTerm)),
      E1 = transRules idx (guardedRules (groupPresentation rs)) ∧
      (∀ r ∈ E1, ∀ n, n ≠ 0 → r.1.occurs n = false ∧ r.2.occurs n = false) ∧
      ∀ w : FreeGroup X,
        (FinSepM E1 (wordT idx (w.toWord.map .base)) (.var 0) ↔
          ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : PresentedGroup {r | r ∈ rs} →* Q),
            φ (PresentedGroup.mk _ w) ≠ 1) ∧
        (w ≠ 1 → ∃ (M : Type) (op : M → M → M), MModels op E1 ∧
          ∃ γ : ℕ → M, (wordT idx (w.toWord.map .base)).eval op γ ≠ (MagmaTerm.var 0).eval op γ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Letter (X × Bool) (GIdx rs))
  let idx : Letter (X × Bool) (GIdx rs) → ℕ := fun a => (e a).val
  have hinj : Function.Injective idx := fun a b h => e.injective (Fin.ext h)
  have hK : ∀ a, idx a < n := fun a => (e a).isLt
  refine ⟨idx, _, rfl, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro r hr m hm
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨wordT_occurs idx m hm _, wordT_occurs idx m hm _⟩
  · have h1 := onevar_iff idx hinj n hK (guardedRules (groupPresentation rs))
      (w.toWord.map .base) []
    rw [show wordT idx ([] : List (Letter (X × Bool) (GIdx rs))) = .var 0 from rfl] at h1
    rw [← h1, ← finSep_iff_profinite_nontrivial rs w]
    simp only [FinSepU, evalW_nil]
  · intro hw
    have hne : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
    have := sep_of_not_eqv idx hinj n hK (guardedRules (groupPresentation rs))
      (base_words_apart (groupPresentation rs) hne)
    simpa [wordT] using this

end Groups

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.OneVariableIdentities
