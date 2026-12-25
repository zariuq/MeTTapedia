module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics

/-!
# Mirror images and rotations of laws

**Duality** (`finSepM_mirror`). Reading every product backwards (`x ⋆ y ↦ y ⋆ x`) maps models
to models; finite separation is invariant under mirroring the laws and the query.

**Finite rotation** (`rotation`). A *one-hole* law has the shape `x ≈ C[x]`, where the variable
`x` occurs once on the right and not in the side terms of the context `C`. Split `C = c ∘ d`
(outer part `c`, inner part `d`). For every assignment of the other variables the law says
`c ∘ d = id` as maps of the model. On a finite carrier `c` is then a bijection with inverse `d`,
so `d ∘ c = id` as well: every finite model satisfies `x ≈ d[c[x]]`. The argument uses only
finiteness: no point, no equality tester or discriminator, no extra premise, and no
cancellativity, which is a consequence here, not an assumption.

**Negative criterion** (`rotation_criterion`). If `s ≈ t` is derivable from the laws together
with any of their rotations, no finite model separates `s` and `t`.

**Example** (`law_118_rotation`). For `x ≈ y ⋆ ((x ⋆ y) ⋆ y)`, the rotation gives
`x ≈ ((y ⋆ x) ⋆ y) ⋆ y`, which is law 274 of the Equational Theories Project. So law 118 implies law 274 in
finite magmas. `Logic.SaturatedModels.STAMPImplications` checks 210 implications of this kind.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation

/-! ## Duality -/

def _root_.Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MagmaTerm.mirror : MagmaTerm → MagmaTerm
  | .var n => .var n
  | .ap a b => .ap b.mirror a.mirror

theorem mirror_mirror : ∀ t : MagmaTerm, t.mirror.mirror = t
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.mirror, mirror_mirror a, mirror_mirror b]

theorem eval_mirror {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ t : MagmaTerm, t.mirror.eval (fun x y => op y x) γ = t.eval op γ
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.mirror, MagmaTerm.eval, eval_mirror op γ a, eval_mirror op γ b]

def mirrorLaws (E : List (MagmaTerm × MagmaTerm)) : List (MagmaTerm × MagmaTerm) := E.map fun r => (r.1.mirror, r.2.mirror)

theorem finSepM_mirror_of (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) (h : FinSepM E s t) :
    FinSepM (mirrorLaws E) s.mirror t.mirror := by
  obtain ⟨M, hM, op, hE, γ, hne⟩ := h
  refine ⟨M, hM, fun x y => op y x, ?_, γ, ?_⟩
  · intro r hr δ
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    simp only [eval_mirror]
    exact hE r0 hr0 δ
  · rwa [eval_mirror, eval_mirror]

/-- Duality. -/
theorem finSepM_mirror (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    FinSepM E s t ↔ FinSepM (mirrorLaws E) s.mirror t.mirror := by
  refine ⟨finSepM_mirror_of E s t, fun h => ?_⟩
  have := finSepM_mirror_of _ _ _ h
  have hE : mirrorLaws (mirrorLaws E) = E := by
    simp [mirrorLaws, List.map_map, Function.comp_def, mirror_mirror]
  rwa [hE, mirror_mirror, mirror_mirror] at this

/-! ## One-hole contexts -/

/-- A context with one hole: `left c u` is `c[·] ⋆ u`, `right u c` is `u ⋆ c[·]`. -/
inductive Cx : Type
  | hole : Cx
  | left (c : Cx) (u : MagmaTerm) : Cx
  | right (u : MagmaTerm) (c : Cx) : Cx

def Cx.fill : Cx → MagmaTerm → MagmaTerm
  | .hole, t => t
  | .left c u, t => .ap (c.fill t) u
  | .right u c, t => .ap u (c.fill t)

/-- `c.comp d` plugs `d` into the hole of `c`. -/
def Cx.comp : Cx → Cx → Cx
  | .hole, d => d
  | .left c u, d => .left (c.comp d) u
  | .right u c, d => .right u (c.comp d)

theorem fill_comp (d : Cx) (t : MagmaTerm) : ∀ c : Cx, (c.comp d).fill t = c.fill (d.fill t)
  | .hole => rfl
  | .left c u => by simp only [Cx.comp, Cx.fill, fill_comp d t c]
  | .right u c => by simp only [Cx.comp, Cx.fill, fill_comp d t c]

/-- The map of the model defined by a context. -/
def Cx.act {M : Type} (op : M → M → M) (γ : ℕ → M) : Cx → M → M
  | .hole, z => z
  | .left c u, z => op (c.act op γ z) (u.eval op γ)
  | .right u c, z => op (u.eval op γ) (c.act op γ z)

theorem eval_fill {M : Type} (op : M → M → M) (γ : ℕ → M) (t : MagmaTerm) :
    ∀ c : Cx, (c.fill t).eval op γ = c.act op γ (t.eval op γ)
  | .hole => rfl
  | .left c u => by simp only [Cx.fill, MagmaTerm.eval, Cx.act, eval_fill op γ t c]
  | .right u c => by simp only [Cx.fill, MagmaTerm.eval, Cx.act, eval_fill op γ t c]

/-- The side terms avoid `x`. -/
def Cx.avoids (x : ℕ) : Cx → Bool
  | .hole => true
  | .left c u => c.avoids x && !(u.occurs x)
  | .right u c => !(u.occurs x) && c.avoids x

theorem eval_update {M : Type} (op : M → M → M) (γ : ℕ → M) (x : ℕ) (z : M) :
    ∀ u : MagmaTerm, u.occurs x = false → u.eval op (Function.update γ x z) = u.eval op γ
  | .var n, h => by
      have hn : n ≠ x := by simpa [MagmaTerm.occurs] using h
      simp [MagmaTerm.eval, Function.update_of_ne hn]
  | .ap a b, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_false_iff] at h
      simp only [MagmaTerm.eval, eval_update op γ x z a h.1, eval_update op γ x z b h.2]

theorem act_update {M : Type} (op : M → M → M) (γ : ℕ → M) (x : ℕ) (z : M) :
    ∀ c : Cx, c.avoids x = true → c.act op (Function.update γ x z) = c.act op γ
  | .hole, _ => rfl
  | .left c u, h => by
      simp only [Cx.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h
      funext w
      simp only [Cx.act, act_update op γ x z c h.1, eval_update op γ x z u h.2]
  | .right u c, h => by
      simp only [Cx.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h
      funext w
      simp only [Cx.act, act_update op γ x z c h.2, eval_update op γ x z u h.1]

theorem avoids_comp {x : ℕ} (d : Cx) (hd : d.avoids x = true) :
    ∀ c : Cx, c.avoids x = true → (c.comp d).avoids x = true
  | .hole, _ => hd
  | .left c u, h => by
      simp only [Cx.comp, Cx.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨avoids_comp d hd c h.1, h.2⟩
  | .right u c, h => by
      simp only [Cx.comp, Cx.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, avoids_comp d hd c h.2⟩

theorem act_comp {M : Type} (op : M → M → M) (γ : ℕ → M) (d : Cx) (z : M) :
    ∀ c : Cx, (c.comp d).act op γ z = c.act op γ (d.act op γ z)
  | .hole => rfl
  | .left c u => by simp only [Cx.comp, Cx.act, act_comp op γ d z c]
  | .right u c => by simp only [Cx.comp, Cx.act, act_comp op γ d z c]

/-- On a finite carrier a right inverse is a left inverse. -/
theorem rotate {M : Type} [Finite M] (f g : M → M) (inv : ∀ t, f (g t) = t) (a : M) :
    g (f a) = a := by
  have sur : Function.Surjective f := fun u => ⟨g u, inv u⟩
  have inj : Function.Injective f := Finite.injective_iff_surjective.mpr sur
  exact inj (inv (f a))

/-- Finite rotation. -/
theorem rotation {E : List (MagmaTerm × MagmaTerm)} {x : ℕ} {c d : Cx}
    (hlaw : (MagmaTerm.var x, (c.comp d).fill (.var x)) ∈ E) (hc : c.avoids x = true)
    (hd : d.avoids x = true) {M : Type} [Finite M] (op : M → M → M) (hM : MModels op E)
    (γ : ℕ → M) : (MagmaTerm.var x).eval op γ = (d.fill (c.fill (.var x))).eval op γ := by
  have inv : ∀ z, c.act op γ (d.act op γ z) = z := by
    intro z
    have h := hM _ hlaw (Function.update γ x z)
    simp only [eval_fill, MagmaTerm.eval, Function.update_self] at h
    rw [act_update op γ x z _ (avoids_comp d hd c hc), act_comp] at h
    exact h.symm
  rw [eval_fill, eval_fill]
  exact (rotate (c.act op γ) (d.act op γ) inv _).symm

/-- Negative criterion. Derivability from the laws plus certified rotations excludes every
finite separator. -/
theorem rotation_criterion {E R : List (MagmaTerm × MagmaTerm)}
    (hR : ∀ r ∈ R, ∃ (x : ℕ) (c d : Cx), (MagmaTerm.var x, (c.comp d).fill (.var x)) ∈ E ∧
      c.avoids x = true ∧ d.avoids x = true ∧ r = (MagmaTerm.var x, d.fill (c.fill (.var x))))
    {s t : MagmaTerm} (h : Derives (E ++ R) s t) : ¬ FinSepM E s t := by
  rintro ⟨M, hfin, op, hE, γ, hne⟩
  apply hne
  refine sound h op ?_ γ
  intro r hr δ
  rcases List.mem_append.mp hr with h1 | h1
  · exact hE r h1 δ
  · obtain ⟨x, c, d, hl, hc, hd, rfl⟩ := hR r h1
    exact rotation hl hc hd op hE δ

/-! ## Example: row 118/274 -/

/-- `x ≈ y ⋆ ((x ⋆ y) ⋆ y)` with `x = x0`, `y = x1`. -/
def law118 : MagmaTerm × MagmaTerm :=
  (.var 0, .ap (.var 1) (.ap (.ap (.var 0) (.var 1)) (.var 1)))

def c118 : Cx := .right (.var 1) .hole
def d118 : Cx := .left (.left .hole (.var 1)) (.var 1)

/-- No finite model separates `x` from `((y ⋆ x) ⋆ y) ⋆ y`. -/
theorem law_118_rotation :
    ¬ FinSepM [law118] (.var 0) (.ap (.ap (.ap (.var 1) (.var 0)) (.var 1)) (.var 1)) := by
  refine rotation_criterion (R := [(MagmaTerm.var 0, d118.fill (c118.fill (.var 0)))]) ?_ ?_
  · intro r hr
    simp only [List.mem_singleton] at hr
    exact ⟨0, c118, d118, by simp [law118, c118, d118, Cx.comp, Cx.fill], by decide, by decide, hr⟩
  · exact Derives.trans (Derives.ax (r := (MagmaTerm.var 0, d118.fill (c118.fill (.var 0))))
      (by simp) MagmaTerm.var) (by simp [d118, c118, Cx.fill, subst_var]; exact Derives.refl _)

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation
