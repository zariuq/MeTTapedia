module

public import Mettapedia.Languages.Lean.Spec.EqualityModel

/-!
# Adjoining equality computation to another interpretation

The old interpretation may already give meaning to data and recursors.
Its visible declarations must survive extension, and the previous rules
must be independent of Eq.rec. The proof uses the actual computation
laws of the new theory, so it also works after adding inert symbols.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualityModel

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open LE_InterpWith (InterpTypedWith)
open Revision (Theory Grows)
open Lean4Lean (VLevel recName)

variable {C D : Constant} {t old : Theory}

theorem retain (embed : ∀ {m c ls}, C m c ls → D m c ls)
    {ρ : Valuation} {m : TShape} {e A : Expr} (seen : InterpTypedWith C ρ m e A) :
    InterpTypedWith D ρ m e A := by
  obtain ⟨f,a,le,hf,ha,ty⟩ := seen
  exact ⟨f,a,le,hf.mono_Const embed,ha.mono_Const embed,ty⟩

/-- Only supported constants need a matching declaration in the old
environment. The equation condition concerns the new theory, including
the origins and permissions of its laws. -/
structure Independent (C : Constant) (old : Theory) : Prop where
  lower : Lower C
  joined : Directed C
  levels : Respects C
  fresh : ∀ m ls, ¬ C m (recName eqName) ls
  inert : ∀ m ls, ¬ C m eqReflName ls
  resident : ∀ ⦃m c ls⦄, C m c ls → ∃ ci, old.visible.lookup c = some ci
  constants : Declared C old
  equations : Active C old
  free : ∀ ⦃law⦄, old.equations law → ∀ ls,
    (zetaErase (law.lhs.instL ls)).mentions [recName eqName] = false ∧
    (zetaErase (law.rhs.instL ls)).mentions [recName eqName] = false ∧
    (zetaErase (law.type.instL ls)).mentions [recName eqName] = false

theorem Independent.adjoin (prior : Independent C old) (more : Grows old t)
    (h : Fragment t) (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law) :
    Model (WithRec C) t where
  lower := EqualityShapes.lower prior.lower
  joined := directed prior.lower prior.joined
  levels := respects prior.levels
  revision := h.extendsEq.revision.symm
  closed := h.closed
  noDelta := h.noDelta
  noProject := h.noProject
  noExpand := h.noExpand
  constants := declared h.extendsEq (by
    intro c ci ls lookup len ρ m supported
    obtain ⟨ci',stored⟩ := prior.resident supported
    have := Option.some.inj (lookup.symm.trans (more.visible.lookup stored))
    subst ci'
    refine retain (C := C) ?_ (prior.constants stored len supported)
    intro x n us sub
    apply WithRec.old _ sub
    rintro rfl
    exact prior.fresh x us sub)
  equations := by
    intro law ls yes len ρ
    rcases laws yes with rfl | earlier
    · exact iota_at prior.lower prior.joined prior.inert len ρ
    · obtain ⟨l,r,a⟩ := prior.free earlier ls
      exact preserves l r a (prior.equations earlier len ρ)

theorem nat_declared : Declared naturals natTheory := by
  intro c ci ls hit _ ρ m supported
  unfold InterpTypedWith naturals
  simp only [LE_InterpWith.iff_LE_InterpGen]
  cases supported with
  | natConst le =>
    cases Option.some.inj (hit.symm.trans natTheory_lookup_nat)
    exact ⟨TShape.nat,TShape.type,le,.natConst (TShape.le_refl _),
      .sort (by change TShape.type ≤ TShape.sort (vlevelNonZero (.succ .zero))
                rw [vlevelNonZero_succ]; exact TShape.le_refl _),TShape.HasType.nat_type⟩
  | natZero le =>
    cases Option.some.inj (hit.symm.trans natTheory_lookup_zero)
    exact ⟨TShape.zero,TShape.nat,le,.natZero (TShape.le_refl _),
      .natConst (TShape.le_refl _),TShape.HasType.zero_nat⟩
  | natSucc d a le =>
    cases Option.some.inj (hit.symm.trans natTheory_lookup_succ)
    exact natSucc_interp_typed (.natSucc d a le)
  | @natRec l m f a le ht ty bound =>
    cases Option.some.inj (hit.symm.trans natTheory_lookup_rec)
    have closed : (natRecType.instL [l]).ClosedN 0 :=
      Expr.ClosedN.instL (by decide : natRecType.ClosedN 0) _
    exact ⟨f,a,le,.natRec (TShape.le_refl _) ht ty bound,
      (LE_InterpGen.closed_iff closed).mp (LE_Interp0.toFull ty),ht⟩

theorem nat_active : Active naturals natTheory := by
  intro law ls used len ρ m
  unfold naturals InterpTypedWith
  simp only [LE_InterpWith.iff_LE_InterpGen]
  rcases natTheory_equations_iff.mp used with rfl | rfl
  · change ls.length = 1 at len
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp len
    exact natRecZeroEq_sound
  · change ls.length = 1 at len
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp len
    exact natRecSuccEq_sound

theorem nat_independent : Independent naturals natTheory where
  lower := nat_lower
  joined := nat_directed
  levels := nat_respects
  fresh := by
    intro m ls h
    generalize nm : recName eqName = c at h
    cases h <;> rw [← nameEqB_iff] at nm <;> contradiction
  inert := nat_has_no_refl
  resident := by
    intro m c ls h
    cases h with
    | natConst => exact ⟨_,natTheory_lookup_nat⟩
    | natZero => exact ⟨_,natTheory_lookup_zero⟩
    | natSucc => exact ⟨_,natTheory_lookup_succ⟩
    | natRec => exact ⟨_,natTheory_lookup_rec⟩
  constants := nat_declared
  equations := nat_active
  free := by
    intro law used ls
    rcases natTheory_equations_iff.mp used with rfl | rfl <;>
      rw [zetaErase_instL,zetaErase_instL,zetaErase_instL,Expr.mentions_instL,Expr.mentions_instL,
        Expr.mentions_instL] <;> decide

theorem with_naturals (h : Fragment t) (more : Grows natTheory t)
    (laws : ∀ ⦃law⦄, t.equations law →
      law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq) :
    Model (WithRec naturals) t :=
  nat_independent.adjoin more h (fun _ active => (laws active).imp_right natTheory_equations_iff.mpr)

end Mettapedia.Languages.Lean.Spec.EqualityModel
