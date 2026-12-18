module

public import Mettapedia.GSLT.Topos.PresheafPredicateUniversalQuantifier

/-!
# Exact predicate extensions and their ambiguity

A test given on one presentation can be interpreted on another
exactly when it cannot separate inputs identified by the translation.
The possibilities form an interval. Requiring a witness in the
original presentation singles out its lower endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Topos.PredicateExtension

open _root_.CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C] {F G : C ⥤ Type w}
    (f : F ⟶ G) (P : Subfunctor F)

/-- Both directions are needed: no rejection of an old positive,
and no new positive at an old negative. -/
theorem interval (T : Subfunctor G) :
    T.preimage f = P ↔ P.image f ≤ T ∧ T ≤ forallAlong f P := by
  rw [Subfunctor.image_le_iff, ← preimage_le_iff_le_forallAlong, eq_comm, le_antisymm_iff]

theorem feasible :
    (∃ T : Subfunctor G, T.preimage f = P) ↔ P.image f ≤ forallAlong f P := by
  simp only [interval]
  exact ⟨fun ⟨_, a, b⟩ => le_trans a b, fun h => ⟨_, le_rfl, h⟩⟩

theorem feasible_iff :
    P.image f ≤ forallAlong f P ↔
      ∀ i (x y : F.obj i), f.app i x = f.app i y → x ∈ P.obj i → y ∈ P.obj i := by
  rw [← preimage_le_iff_le_forallAlong]
  constructor
  · intro h i x y same hx
    exact h i (show y ∈ ((P.image f).preimage f).obj i from ⟨x, hx, same⟩)
  · rintro h i y ⟨x, hx, same⟩
    exact h i x y same hx

/-- A positive answer with an original witness is unambiguous. -/
theorem restrict_to_range {T : Subfunctor G} (h : T.preimage f = P) :
    T ⊓ Subfunctor.range f = P.image f := by
  subst P
  ext i y
  change (y ∈ T.obj i ∧ ∃ x, f.app i x = y) ↔
    ∃ x, f.app i x ∈ T.obj i ∧ f.app i x = y
  constructor
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩

theorem witness_iff {T : Subfunctor G} (h : T.preimage f = P) :
    T ≤ Subfunctor.range f ↔ T = P.image f := by
  rw [← restrict_to_range f P h, eq_comm, inf_eq_left]

theorem unique_iff :
    (∃! T : Subfunctor G, T.preimage f = P) ↔ P.image f = forallAlong f P := by
  constructor
  · rintro ⟨T, t, uniq⟩
    have le := (feasible f P).mp ⟨T, t⟩
    exact (uniq _ ((interval ..).mpr ⟨le_rfl, le⟩)).trans
      (uniq _ ((interval ..).mpr ⟨le, le_rfl⟩)).symm
  · intro same
    refine ⟨P.image f, (interval ..).mpr ⟨le_rfl, same.le⟩, ?_⟩
    intro T h
    obtain ⟨lower, upper⟩ := (interval ..).mp h
    exact le_antisymm (upper.trans same.ge) lower

/-- Provided every test can be extended, uniqueness for all of
them is equivalent to coverage. Top already detects missing points. -/
theorem all_unique_iff (can : ∀ T : Subfunctor F, ∃ U : Subfunctor G, U.preimage f = T) :
    (∀ T : Subfunctor F, ∃! U : Subfunctor G, U.preimage f = T) ↔
      ∀ i, Function.Surjective (f.app i) := by
  constructor
  · intro h
    have top := (unique_iff ..).mp (h ⊤)
    rw [Subfunctor.image_top, forallAlong_top] at top
    intro i y
    change y ∈ (Subfunctor.range f).obj i
    rw [top]
    trivial
  · intro onto T
    obtain ⟨U, ok⟩ := can T
    refine ⟨U, ok, ?_⟩
    intro V h
    have eq (S : Subfunctor G) (law : S.preimage f = T) :=
      (witness_iff f T law).mp (fun i y _ => onto i y)
    exact (eq V h).trans (eq U ok).symm

end Mettapedia.GSLT.Topos.PredicateExtension
