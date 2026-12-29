module

public import Mettapedia.Languages.Lean.Spec.ShapeCalculus

/-!
# A finite observation model of installed equality

A successful equation is carried from the actual installed theory.
The two universe arguments of Eq.rec are preserved. Other constants
can be inactive in the model even when their types are nontrivial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualityModel

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open LE_InterpWith (InterpTypedWith FitsWith)
open Revision (Theory Derives Grows)
open Revision.HistoryControls (admitted equality)
open Revision.Controls (eqNew)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

variable {C : Constant} {t : Theory}

abbrev empty : Constant := fun _ _ _ => False
abbrev plain := WithRec empty
abbrev base := admitted eqNew

theorem empty_lower : Lower empty := by intro _ _ _ _ _ impossible; contradiction
theorem empty_directed : Directed empty := by intro _ _ _ _ impossible; contradiction
theorem empty_levels : Respects empty := by intro _ _ _ _ _ impossible; contradiction
theorem empty_refl (s : TShape) (ls : List VLevel) : ¬ empty s eqReflName ls := by
  intro impossible
  contradiction

theorem base_header : base.visible.lookup (recName eqName) = some (Block.recInfo eqDecl false 0) := by
  change (eqNew.after Env.empty).hideProofs.lookup (recName eqName) = _
  rw [Revision.Layout.Request.after,← Check.extendN_eq]
  rfl

theorem base_opaque {c : Name} {ci : ConstInfo} (hit : base.visible.lookup c = some ci) :
    ci.deltaValue? = none := by
  change (base.env.lookup c).map ConstInfo.hideProof = some ci at hit
  obtain ⟨entry,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  change (eqNew.records.foldl Env.extend Env.empty).lookup c = some entry at h
  rcases Env.lookup_foldl_extend h with ⟨member,_⟩ | impossible
  · have all : ∀ i ∈ eqNew.records, i.hideProof.deltaValue? = none := by
      change ∀ i ∈ [_,_,_], _
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro _ (rfl | rfl | rfl) <;> rfl
    exact all entry member
  · contradiction

theorem base_flags (n : Name) :
    base.allow Features.projections n = false ∧ base.allow Features.eta n = false := by
  have shape : base.index n =
      if nameEqB eqName n then some ⟨false,true,true,false,false⟩ else none := by
    change (Option.map Prod.snd
      (List.find? (fun p => nameEqB p.1.name n)
        [(eqDecl.types[0],(⟨false,true,true,false,false⟩ : Features))])).orElse (fun _ => none) = _
    simp only [List.find?]
    change (Option.map Prod.snd
      (match nameEqB eqName n with
       | true => some (eqDecl.types[0],(⟨false,true,true,false,false⟩ : Features))
       | false => none)).orElse (fun _ => none) = _
    cases nameEqB eqName n <;> rfl
  unfold Theory.allow
  rw [shape]
  split <;> exact ⟨rfl,rfl⟩

theorem base_law {law : Equation} :
    base.equations law ↔ law = eqIotaEqn := by
  have registered : eqNew.active (eqNew.extend Theory.empty.index) = [(eqName,eqIotaEqn)] := rfl
  constructor
  · rintro ⟨_,prior | ⟨_,_,used⟩,_⟩
    · contradiction
    rw [registered] at used
    exact (Prod.mk.inj (List.mem_singleton.mp used)).2
  · rintro rfl
    exact ⟨.recursor eqName, .inr ⟨_,rfl,by rw [registered]; exact List.mem_cons_self⟩,
      rfl,by decide⟩

theorem iota_at (lo : Lower C) (jo : Directed C) (inert : ∀ s ls, ¬ C s eqReflName ls)
    {ls : List VLevel} (len : ls.length = eqIotaEqn.uvars) (ρ : Valuation) :
    EquationAt (WithRec C) ρ (zetaErase (eqIotaEqn.lhs.instL ls))
      (zetaErase (eqIotaEqn.rhs.instL ls)) (zetaErase (eqIotaEqn.type.instL ls)) := by
  change ls.length = 2 at len
  match ls with
  | [v,u] => exact iota lo jo inert ρ v u
  | [] | [_] | _::_::_::_ => simp at len

/-- The extra recursor is typed by its registered telescope. All
inactive heads are irrelevant to this check. -/
theorem declared (more : Grows base t)
    (older : ∀ ⦃c ci⦄ ⦃ls : List VLevel⦄, t.visible.lookup c = some ci →
      ls.length = ci.uvars → ∀ ⦃ρ m⦄, C m c ls →
        InterpTypedWith (WithRec C) ρ m (.const c ls) (zetaErase (ci.type.instL ls))) :
    Declared (WithRec C) t := by
  intro c ci ls lookup len ρ m seen
  cases seen with
  | old _ h => exact older lookup len h
  | @recursor v u m graph =>
    have eq := Option.some.inj (lookup.symm.trans (more.visible.lookup base_header))
    subst ci
    exact constant_typed (C := C) (v := v) (u := u) (.const (.recursor graph))

/-- The attributes cover an extension by inert types or axioms. The
extension may not introduce a new computation or a new observer. -/
structure Fragment (t : Theory) : Prop where
  extendsEq : Grows base t
  closed : EnvClosed t.visible t.equations
  noDelta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  noProject : ∀ n, t.allow Features.projections n = false
  noExpand : ∀ n, t.allow Features.eta n = false

theorem plain_model (h : Fragment t) (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn) :
    Model plain t where
  lower := lower empty_lower
  joined := directed empty_lower empty_directed
  levels := respects empty_levels
  revision := h.extendsEq.revision.symm
  closed := h.closed
  noDelta := h.noDelta
  noProject := h.noProject
  noExpand := h.noExpand
  constants := declared h.extendsEq (by intro _ _ _ _ _ _ _ impossible; contradiction)
  equations := by
    intro law ls yes len ρ
    have := laws yes
    subst law
    exact iota_at empty_lower empty_directed empty_refl len ρ

theorem plain_eq : Model plain base :=
  plain_model ⟨Revision.Grows.refl _, (Revision.HistoryControls.first equality).valid.hidden,
    fun _ _ h => base_opaque h, fun n => (base_flags n).1,fun n => (base_flags n).2⟩
    (fun _ law => base_law.mp law)

end Mettapedia.Languages.Lean.Spec.EqualityModel
