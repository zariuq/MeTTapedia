module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BoundedChecking
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Three ways to merge laws into one that fail

* **Tuple encodings** (`pairing_trivial`). If a finite carrier has a binary map with two
  left inverses (`π₁ (p x y) = x`, `π₂ (p x y) = y`), it has at most one element. So laws that
  force term-definable projections of a term-definable pairing have no finite separators.
* **Guarded tags at a sink** (`guard_sink_trivial`). If the guard law `T_g ⋆ (T_f ⋆ x) = x` is
  encoded with tags `T_f, T_g` that are terms in the base variable alone, any model with a left
  zero (`u ⋆ y = u` for all `y`) has one element: at the base `u` both tags evaluate to `u`.
  Every sink design for the constant-free guarded encoding is therefore excluded.
* **The spine merge** (`spineMerge_not_faithful`). The natural single law conjoining the 19 laws of
  `Encodings.BinaryConstantFree` along one left spine, `(…((w ⋆ l₁) ⋆ l₂) … ⋆ l₁₉) ≈ (…((w ⋆ r₁) ⋆ r₂) … ⋆ r₁₉)`, holds in the
  3-element left clock `x ⋆ y = x + 1`. That magma violates the 19 laws and separates the input
  term from `acc` for **every** `e`. So the merged law loses the reduction completely: its finite
  separation problem on this family is trivially decidable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.SingleLawObstructions

open Magma Encodings.BinaryConstantFree Encodings.BoundedChecking Encodings.BinaryWithConstants
open FixedRewriteSystem

/-- Tuple encodings force triviality on finite carriers. -/
theorem pairing_trivial {D : Type} [Finite D] (p : D → D → D) (π₁ π₂ : D → D)
    (h₁ : ∀ x y, π₁ (p x y) = x) (h₂ : ∀ x y, π₂ (p x y) = y) : Subsingleton D := by
  have hinj : Function.Injective (fun q : D × D => p q.1 q.2) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only at h
    have e1 := h₁ x y
    have e2 := h₂ x y
    rw [h] at e1 e2
    rw [h₁] at e1
    rw [h₂] at e2
    rw [e1, e2]
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hle
  have hk : Nat.card D ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Nat.card D) with h0 | hpos
    · omega
    · exact Nat.le_of_mul_le_mul_left (by simpa using hle) hpos
  exact Finite.card_le_one_iff_subsingleton.mp hk

theorem eval_congr {M : Type} (op : M → M → M) {γ δ : ℕ → M} :
    ∀ t : MagmaTerm, (∀ i, t.occurs i = true → γ i = δ i) → t.eval op γ = t.eval op δ
  | .var i, h => h i (by simp [MagmaTerm.occurs])
  | .ap a b, h => by
      simp only [MagmaTerm.eval]
      rw [eval_congr op a (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
        eval_congr op b (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))]

theorem idem_eval {M : Type} (op : M → M → M) (u : M) (hu : op u u = u) :
    ∀ t : MagmaTerm, t.eval op (fun _ => u) = u
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.eval, idem_eval op u hu a, idem_eval op u hu b, hu]

/-- Guarded tags collapse at a left zero. -/
theorem guard_sink_trivial {M : Type} (op : M → M → M) (Tf Tg : MagmaTerm)
    (hf : ∀ i, Tf.occurs i = true → i = 0) (hg : ∀ i, Tg.occurs i = true → i = 0)
    (hlaw : MModels op [(.ap Tg (.ap Tf (.var 1)), .var 1)])
    (u : M) (hzero : ∀ y, op u y = u) : ∀ x : M, x = u := by
  intro x
  let γ : ℕ → M := fun i => if i = 1 then x else u
  have h := hlaw _ List.mem_cons_self γ
  have hTf : Tf.eval op γ = u := by
    rw [eval_congr op Tf (δ := fun _ => u) (fun i hi => by rw [hf i hi]; rfl)]
    exact idem_eval op u (hzero u) Tf
  have hTg : Tg.eval op γ = u := by
    rw [eval_congr op Tg (δ := fun _ => u) (fun i hi => by rw [hg i hi]; rfl)]
    exact idem_eval op u (hzero u) Tg
  simp only [MagmaTerm.eval, hTf, hTg, hzero] at h
  exact h.symm

/-! ## The spine merge and the left clock -/

/-- `(…((x_w ⋆ t₁) ⋆ t₂) … ⋆ t_k)`. -/
def spine (w : ℕ) (L : List MagmaTerm) : MagmaTerm := L.foldl MagmaTerm.ap (.var w)

/-- The natural single law merging a list of laws along one spine, with a fresh variable 20. -/
def spineMerge (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  (spine 20 (E.map Prod.fst), spine 20 (E.map Prod.snd))

def leftmost : MagmaTerm → ℕ
  | .var n => n
  | .ap a _ => leftmost a

def lspine : MagmaTerm → ℕ
  | .var _ => 0
  | .ap a _ => lspine a + 1

/-- The left clock on three points. -/
def clock (x _ : Fin 3) : Fin 3 := ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

theorem clock_eval (γ : ℕ → Fin 3) :
    ∀ t : MagmaTerm, (t.eval clock γ).val = ((γ (leftmost t)).val + lspine t) % 3
  | .var n => by
      have := (γ n).isLt
      simp only [MagmaTerm.eval, leftmost, lspine]
      omega
  | .ap a _ => by
      have ih := clock_eval γ a
      simp only [MagmaTerm.eval, clock, leftmost, lspine]
      omega

theorem spine_leftmost (w : ℕ) : ∀ (L : List MagmaTerm) (h : MagmaTerm), leftmost (L.foldl MagmaTerm.ap h) = leftmost h
  | [], _ => rfl
  | t :: L, h => by simp only [List.foldl_cons, spine_leftmost w L, leftmost]

theorem spine_lspine : ∀ (L : List MagmaTerm) (h : MagmaTerm), lspine (L.foldl MagmaTerm.ap h) = lspine h + L.length
  | [], _ => rfl
  | t :: L, h => by simp only [List.foldl_cons, spine_lspine L, lspine, List.length_cons]; omega

/-- The merged law holds in the clock (both sides: the fresh variable plus 19). -/
theorem clock_models_merge : MModels clock [spineMerge E] := by
  intro r hr γ
  simp only [List.mem_singleton] at hr
  subst hr
  apply Fin.ext
  rw [clock_eval, clock_eval]
  simp only [spineMerge, spine, spine_leftmost 20, spine_lspine, List.length_map]

theorem lspine_comb : ∀ k, lspine (comb k (.var 0)) = k + 1
  | 0 => rfl
  | k + 1 => by simp only [comb, lspine, lspine_comb k]

theorem leftmost_comb : ∀ k, leftmost (comb k (.var 0)) = 0
  | 0 => rfl
  | k + 1 => by simp only [comb, leftmost, leftmost_comb k]

theorem lspine_tag (s : MSym) : lspine (tag s) = code s + 3 := by
  simp only [tag, lspine, lspine_comb]

theorem leftmost_tag (s : MSym) : leftmost (tag s) = 0 := by
  simp only [tag, leftmost, leftmost_comb]

/-- The clock separates the input term from `acc` for every `e`. -/
theorem clock_separates (e : ℕ) : (qIn e).eval clock (fun _ => 0) ≠ qAcc.eval clock (fun _ => 0) := by
  have h1 : qIn e = .ap (.ap (.ap (.ap (tag .N) (trG (enc (enCode cU))))
      (trG (enc (enCont .halt)))) (trG (.ap (.ap (.k .cons) (enc (enNum e))) (.k .nil))))
      (trG (enc hnilT)) := by
    rw [qIn, enc_input]
    rfl
  have h2 : qAcc = tag .acc := by
    simp [qAcc, enc, accT, trG]
  intro h
  rw [h1, h2] at h
  have hv := congrArg Fin.val h
  rw [clock_eval, clock_eval] at hv
  simp only [lspine, lspine_tag, Encodings.BinaryConstantFree.code] at hv
  omega

/-- The clock violates the 19 laws (the halting law has spines 23 and 22). -/
theorem clock_not_models_E : ¬ MModels clock E := by
  intro h
  have h18 := congrArg Fin.val (h _ (List.mem_map.mpr ⟨18, List.mem_finRange 18, rfl⟩) (fun _ => 0))
  rw [clock_eval, clock_eval] at h18
  revert h18
  decide

/-- The spine merge fails. Some finite model of the merged single law separates the two
query terms for every `e`, and that model is not a model of the 19 laws. -/
theorem spineMerge_not_faithful :
    (∀ e, FinSepM [spineMerge E] (qIn e) qAcc) ∧ ¬ MModels clock E :=
  ⟨fun e => ⟨Fin 3, inferInstance, clock, clock_models_merge, fun _ => 0, clock_separates e⟩,
    clock_not_models_E⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.SingleLawObstructions
