module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation

/-!
# Rotations do not give every identity of the finite models

A law `x ≈ C[x]` with one occurrence of `x` on the right can be rotated in finite models
(`Magma.MirrorAndRotation`). For many such laws the law and its rotations give every identity that
holds in all finite models. Here is a law for which they do not:

    x ≈ (x ⋆ y) ⋆ ((y ⋆ y) ⋆ (y ⋆ y))        (`rotationGapLaw`)

* `rotationGap_not_finSepM`: every finite model satisfies `(u ⋆ (u ⋆ u)) ⋆ (u ⋆ (u ⋆ u)) ≈ u`. With
  `x := y` the law says `g (y ⋆ y) = y` for `g u = u ⋆ (u ⋆ u)`. So in a finite model `g` is the
  inverse of squaring, and `g u ⋆ g u = u`.
* `rotationGap_not_derives`: that identity does not follow from the law and its rotations. On `ℕ`
  let `x ⋆ y` swap `2k` and `2k+1` for even `y`, and swap `2k+1` and `2k+2` for odd `y`, with `0`
  fixed. Every right translation is an involution and `y ⋆ y = y + 1`, so the law and its rotations
  hold, but at `u = 0` the left side is `1`.
* `mixed_oneHole_bijective`: the general condition under which contexts with left and right steps
  are bijective in finite models.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationIncomplete

open Magma Magma.MirrorAndRotation

/-! ## 1. The law, its context and its rotations -/

/-- `sq t := t ⋆ t`. -/
def sqT (t : MagmaTerm) : MagmaTerm := .ap t t

/-- The outer step `· ⋆ ((y ⋆ y) ⋆ (y ⋆ y))` and the inner step `· ⋆ y` of the law. -/
def cOuter : Cx := .left .hole (sqT (sqT (.var 1)))
def cInner : Cx := .left .hole (.var 1)
def cFull : Cx := cOuter.comp cInner

/-- The law `x ≈ (x ⋆ y) ⋆ ((y ⋆ y) ⋆ (y ⋆ y))`. -/
def rotationGapLaw : MagmaTerm × MagmaTerm := (.var 0, cFull.fill (.var 0))

/-- Its rotation `x ≈ (x ⋆ ((y ⋆ y) ⋆ (y ⋆ y))) ⋆ y`. -/
def rotationGapRotation : MagmaTerm × MagmaTerm := (.var 0, cInner.fill (cOuter.fill (.var 0)))

/-- All rotations of the law: its context is split at depth 0, 1 or 2 on the path to `x`. -/
def rotationGapRotations : List (MagmaTerm × MagmaTerm) := [rotationGapLaw, rotationGapRotation]

/-- The extra involutive law `x ≈ (x ⋆ y) ⋆ y` also satisfied by our infinite model. -/
def involLaw : MagmaTerm × MagmaTerm := (.var 0, .ap (.ap (.var 0) (.var 1)) (.var 1))

theorem rotationGapLaw_is_oneHole :
    rotationGapLaw = (.var 0, (cOuter.comp cInner).fill (.var 0)) ∧
    cOuter.avoids 0 = true ∧ cInner.avoids 0 = true ∧ cFull.avoids 0 = true := by
  refine ⟨rfl, by decide, by decide, by decide⟩

theorem rotationGapRotations_are_rotations :
    ∀ r ∈ rotationGapRotations, ∃ (x : ℕ) (c d : Cx),
      (MagmaTerm.var x, (c.comp d).fill (.var x)) ∈ [rotationGapLaw] ∧
      c.avoids x = true ∧ d.avoids x = true ∧
      r = (MagmaTerm.var x, d.fill (c.fill (.var x))) := by
  intro r hr
  simp only [rotationGapRotations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨0, .hole, cFull, List.mem_singleton.mpr rfl, rfl, by decide, rfl⟩
  · exact ⟨0, cOuter, cInner, List.mem_singleton.mpr rfl, by decide, by decide, rfl⟩

/-! ## 2. An identity of all finite models -/

/-- The identity `(u ⋆ (u ⋆ u)) ⋆ (u ⋆ (u ⋆ u)) ≈ u`, that is `g u ⋆ g u ≈ u` for
`g u = u ⋆ (u ⋆ u)`. -/
def rotationGapLeft : MagmaTerm := sqT (.ap (.var 0) (sqT (.var 0)))
def rotationGapRight : MagmaTerm := .var 0

/-- Every finite model of the law satisfies the identity. -/
theorem rotationGap_not_finSepM : ¬ FinSepM [rotationGapLaw] rotationGapLeft rotationGapRight := by
  rintro ⟨M, hfin, op, hM, γ, hne⟩
  have _ : Finite M := hfin
  let sq : M → M := fun y => op y y
  let g : M → M := fun u => op u (op u u)
  have hgsq : ∀ y : M, g (sq y) = y := by
    intro y
    have h := hM rotationGapLaw (List.mem_singleton.mpr rfl) (fun _ => y)
    simpa [rotationGapLaw, cFull, cOuter, cInner, Cx.comp, Cx.fill, sqT, MagmaTerm.eval, g, sq] using h.symm
  have hsq_inj : Function.Injective sq := fun a b hab => by
    rw [← hgsq a, ← hgsq b, hab]
  have hsq_surj : Function.Surjective sq := Finite.injective_iff_surjective.mp hsq_inj
  have hsqg : ∀ u : M, sq (g u) = u := by
    intro u
    obtain ⟨y, rfl⟩ := hsq_surj u
    rw [hgsq y]
  apply hne
  simpa [rotationGapLeft, rotationGapRight, sqT, MagmaTerm.eval, sq, g] using hsqg (γ 0)

/-! ## 3. An infinite model of the law and its rotations in which the identity fails -/

/-- Parity-controlled right involutions on `ℕ`:
* for even `y`: swap `2k ↔ 2k + 1`,
* for odd `y`: fix `0` and swap `2k + 1 ↔ 2k + 2`. -/
def rotationGapOp (x y : ℕ) : ℕ :=
  if y % 2 = 0 then
    if x % 2 = 0 then x + 1 else x - 1
  else
    if x = 0 then 0
    else if x % 2 = 1 then x + 1 else x - 1

theorem rotationGapOp_invol (x y : ℕ) : rotationGapOp (rotationGapOp x y) y = x := by
  unfold rotationGapOp
  by_cases hy : y % 2 = 0
  · simp only [hy, ↓reduceIte]
    by_cases hx : x % 2 = 0
    · have hx1 : ¬ (x + 1) % 2 = 0 := by omega
      simp [hx, hx1]
    · have hx1 : (x - 1) % 2 = 0 := by omega
      simp only [hx, ↓reduceIte, hx1]
      omega
  · simp only [hy, ↓reduceIte]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp only [hx0, ↓reduceIte]
      by_cases hx1 : x % 2 = 1
      · have hpar : ¬ (x + 1) % 2 = 1 := by omega
        simp [hx1, hpar]
      · have hne : x - 1 ≠ 0 := by omega
        have hpar : (x - 1) % 2 = 1 := by omega
        simp only [hx1, ↓reduceIte, hne, hpar]
        omega

theorem rotationGapOp_diag (y : ℕ) : rotationGapOp y y = y + 1 := by
  unfold rotationGapOp
  by_cases hy : y % 2 = 0
  · simp [hy]
  · have hy0 : y ≠ 0 := by omega
    have hy1 : y % 2 = 1 := by omega
    simp [hy0, hy1]

theorem rotationGapOp_mod2_eq (x y y' : ℕ) (h : y % 2 = y' % 2) : rotationGapOp x y = rotationGapOp x y' := by
  simp [rotationGapOp, h]

theorem rotationGapOp_models_all : MModels rotationGapOp ([rotationGapLaw] ++ rotationGapRotations ++ [involLaw]) := by
  intro r hr γ
  simp only [rotationGapRotations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hsq2 : rotationGapOp (rotationGapOp (γ 1) (γ 1)) (rotationGapOp (γ 1) (γ 1)) = γ 1 + 2 := by
    rw [rotationGapOp_diag, rotationGapOp_diag]
  have hpar : (γ 1 + 2) % 2 = (γ 1) % 2 := by omega
  rcases hr with ((rfl | (rfl | rfl)) | rfl)
  · -- `rotationGapLaw`
    simp only [rotationGapLaw, cFull, cOuter, cInner, Cx.comp, Cx.fill, sqT, MagmaTerm.eval, hsq2]
    rw [rotationGapOp_mod2_eq _ _ (γ 1) hpar, rotationGapOp_invol]
  · -- `rotationGapLaw` (in `rotationGapRotations`)
    simp only [rotationGapLaw, cFull, cOuter, cInner, Cx.comp, Cx.fill, sqT, MagmaTerm.eval, hsq2]
    rw [rotationGapOp_mod2_eq _ _ (γ 1) hpar, rotationGapOp_invol]
  · -- `rotationGapRotation`
    simp only [rotationGapRotation, cOuter, cInner, Cx.fill, sqT, MagmaTerm.eval, hsq2]
    rw [rotationGapOp_mod2_eq _ _ (γ 1) hpar, rotationGapOp_invol]
  · -- `involLaw`
    simp only [involLaw, MagmaTerm.eval, rotationGapOp_invol]

theorem rotationGapOp_separates :
    rotationGapLeft.eval rotationGapOp (fun _ => 0) ≠ rotationGapRight.eval rotationGapOp (fun _ => 0) := by
  decide

/-- The identity does not follow from the law and all its rotations. -/
theorem rotationGap_not_derives :
    ¬ Derives ([rotationGapLaw] ++ rotationGapRotations) rotationGapLeft rotationGapRight := by
  intro hd
  have hmod : MModels rotationGapOp ([rotationGapLaw] ++ rotationGapRotations) := fun r hr γ =>
    rotationGapOp_models_all r (List.mem_append.mpr (Or.inl hr)) γ
  exact rotationGapOp_separates (sound hd rotationGapOp hmod (fun _ => 0))

/-- Nor does it follow with `x ≈ (x ⋆ y) ⋆ y` added. -/
theorem rotationGap_not_derives_with_involution :
    ¬ Derives ([rotationGapLaw] ++ rotationGapRotations ++ [involLaw]) rotationGapLeft rotationGapRight := by
  intro hd
  exact rotationGapOp_separates (sound hd rotationGapOp rotationGapOp_models_all (fun _ => 0))

/-- The rotations of a law do not give every identity of its finite models.
`rotationGapLaw` has the form `x ≈ C[x]` with one occurrence of `x` on the right,
`rotationGapRotations` are its rotations, `rotationGapLeft ≈ rotationGapRight` holds in every finite
model, and it is not derivable from the law and its rotations. -/
theorem rotations_incomplete :
    (rotationGapLaw = (.var 0, cFull.fill (.var 0)) ∧ cFull.avoids 0 = true) ∧
    (∀ r ∈ rotationGapRotations, ∃ (x : ℕ) (c d : Cx),
      (MagmaTerm.var x, (c.comp d).fill (.var x)) ∈ [rotationGapLaw] ∧
      c.avoids x = true ∧ d.avoids x = true ∧
      r = (MagmaTerm.var x, d.fill (c.fill (.var x)))) ∧
    ¬ FinSepM [rotationGapLaw] rotationGapLeft rotationGapRight ∧
    ¬ Derives ([rotationGapLaw] ++ rotationGapRotations) rotationGapLeft rotationGapRight :=
  ⟨⟨rfl, by decide⟩, rotationGapRotations_are_rotations, rotationGap_not_finSepM, rotationGap_not_derives⟩

/-! ## 4. When contexts with left and right steps are bijective in finite models -/

/-- Along any mixed left/right one-hole context `C = c ∘ d` whose side terms avoid `x`, every
single step along the path is bijective in every finite model of `x ≈ C[x]`. -/
theorem mixed_oneHole_bijective {E : List (MagmaTerm × MagmaTerm)} {x : ℕ} {c d : Cx}
    (hlaw : (MagmaTerm.var x, (c.comp d).fill (.var x)) ∈ E)
    (hc : c.avoids x = true) (hd : d.avoids x = true)
    {M : Type} [Finite M] (op : M → M → M) (hM : MModels op E) (γ : ℕ → M) :
    Function.Bijective (c.act op γ) ∧ Function.Bijective (d.act op γ) := by
  have hcd : ∀ z, c.act op γ (d.act op γ z) = z := by
    intro z
    have h := hM _ hlaw (Function.update γ x z)
    simp only [eval_fill, MagmaTerm.eval, Function.update_self] at h
    rw [act_update op γ x z _ (avoids_comp d hd c hc), act_comp] at h
    exact h.symm
  have hdc : ∀ z, d.act op γ (c.act op γ z) = z :=
    rotate (c.act op γ) (d.act op γ) hcd
  exact ⟨⟨fun a b h => by rw [← hdc a, ← hdc b, h], fun y => ⟨d.act op γ y, hcd y⟩⟩,
         ⟨fun a b h => by rw [← hcd a, ← hcd b, h], fun y => ⟨c.act op γ y, hdc y⟩⟩⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationIncomplete
