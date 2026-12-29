module

public import Mettapedia.Languages.Lean.Spec.EqualityOrder
public import Mettapedia.Languages.Lean.Spec.EqualitySupport

/-!
# Soundness with typed diagonal support

The support restriction preserves the actual iota rule. Previously
available operations keep their interpretation, and the same two
checked histories work for this narrower interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualitySupport

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes EqualityModel
open LE_InterpWith (InterpTypedWith)
open Revision (Theory Grows)
open Lean4Lean (VLevel recName)

variable {C : Constant} {m α a x X p P z Z : TShape} {ρ : Valuation}
    {v u : VLevel} {t old : Theory}

theorem unchanged {e : Expr} (free : e.mentions [recName eqName] = false) :
    LE_InterpWith (Indexed C) ρ m e ↔ LE_InterpWith C ρ m e :=
  ⟨fun h => before free (h.mono_Const forget),
    restrict (c := recName eqName) (fun _ _ _ ne h => .old ne h) free⟩

theorem typed (seen : Indexed C m (recName eqName) [v,u]) :
    InterpTypedWith (Indexed C) ρ m (.const (recName eqName) [v,u]) (eqRecType.instL [v,u]) := by
  cases seen with
  | old ne => exact (ne rfl).elim
  | recursor graph =>
    obtain ⟨f,t,le,tf,decl,bound⟩ := graph
    have free : (eqRecType.instL [v,u]).mentions [recName eqName] = false := by
      rw [Expr.mentions_instL]
      decide
    have closed : (eqRecType.instL [v,u]).ClosedN 0 :=
      Expr.ClosedN.instL (by decide : eqRecType.ClosedN 0) _
    refine ⟨f,t,le,.const (.recursor ⟨f,t,TShape.le_refl _,tf,decl,bound⟩),?_,tf⟩
    exact (unchanged free).mpr ((LE_InterpWith.closed_iff closed).mp decl)

/-- The chosen index is shared in the reflexive instance. The minor can
therefore be observed through a single supported point. -/
theorem opened (lo : Lower C) (inert : ∀ s ls, ¬ C s eqReflName ls)
    (ha : LE_InterpWith (Indexed C) ρ a (.sort u)) (hα : α.HasType a)
    (hX : LE_InterpWith (Indexed C) (ρ.push α) X (.bvar 0)) (hx : x.HasType X)
    (hP : LE_InterpWith (Indexed C) ((ρ.push α).push x) P (motive v u)) (hp : p.HasType P)
    (hZ : LE_InterpWith (Indexed C) (((ρ.push α).push x).push p) Z (minorTy u)) (hz : z.HasType Z) :
    EquationAt (Indexed C) ((((ρ.push α).push x).push p).push z)
      (redex v u) (.bvar 0) (response u) := by
  have point := reflexive_point inert ((unchanged (by rfl)).mp ha) hα
    ((unchanged (by rfl)).mp hX) hx ((unchanged (motive_free v u)).mp hP) hp
    ((unchanged (minor_free u)).mp hZ) hz
  obtain ⟨f,h,le⟩ := issue lo point
  let σ := (((ρ.push α).push x).push p).push z
  have args : List.Forall₂ (LE_InterpWith (Indexed C) σ)
      [α,x,p,z,x,TShape.bot] (inputs u) :=
    .cons (.bvar (TShape.le_refl _))
      (.cons (.bvar (TShape.le_refl _))
        (.cons (.bvar (TShape.le_refl _))
          (.cons (.bvar (TShape.le_refl _))
            (.cons (.bvar (TShape.le_refl _)) (.cons (.bot (TShape.le_refl _)) .nil)))))
  have read : LE_InterpWith (Indexed C) σ z (redex v u) :=
    spine (lower lo) (.const (.recursor h)) args le
  intro m
  have bounded (obs : LE_InterpWith (Indexed C) σ m (redex v u)) : m ≤ z :=
    LE_InterpWith.bvar_iff.mp (eliminate lo (obs.mono_Const forget))
  exact ⟨⟨fun obs => .bvar (bounded obs),
    fun obs => read.mono (lower lo) (LE_InterpWith.bvar_iff.mp obs)⟩,
    fun obs => ⟨z,Z,bounded obs,read,hZ.weak,hz⟩⟩

theorem iota (lo : Lower C) (jo : Directed C)
    (inert : ∀ s ls, ¬ C s eqReflName ls) (ρ : Valuation) (v u : VLevel) :
    EquationAt (Indexed C) ρ (eqIotaEqn.lhs.instL [v,u]) (eqIotaEqn.rhs.instL [v,u])
      (eqIotaEqn.type.instL [v,u]) := by
  have small := lower lo
  have join := directed lo jo
  refine EquationAt.abstractOne small join fun ha hα =>
    EquationAt.abstractOne small join fun hX hx =>
      EquationAt.abstractOne small join fun hP hp =>
        EquationAt.abstractOne small join fun hZ hz => ?_
  exact opened (v := v) (u := u) lo inert ha hα hX hx hP hp hZ hz

/-- Only the equation that mentions the newly available head changes.
The old signatures and laws transfer by positive inclusion. -/
theorem install (prior : Independent C old) (more : Grows old t)
    (h : Fragment t) (laws : ∀ ⦃law⦄, t.equations law → law = eqIotaEqn ∨ old.equations law) :
    Model (Indexed C) t := by
  have keep : ∀ {m c ls}, C m c ls → Indexed C m c ls := by
    intro m c ls supported
    apply Indexed.old _ supported
    rintro rfl
    exact prior.fresh m ls supported
  refine ⟨lower prior.lower,directed prior.lower prior.joined,levels prior.levels,
    h.extendsEq.revision.symm,h.closed,h.noDelta,h.noProject,h.noExpand,?_,?_⟩
  · intro c ci ls lookup len ρ m seen
    cases seen with
    | old _ oldRead =>
      obtain ⟨_,stored⟩ := prior.resident oldRead
      cases Option.some.inj (lookup.symm.trans (more.visible.lookup stored))
      exact retain keep (prior.constants stored len oldRead)
    | @recursor v u m graph =>
      cases Option.some.inj (lookup.symm.trans (h.extendsEq.visible.lookup base_header))
      exact typed (C := C) (v := v) (u := u) (.recursor graph)
  · intro law ls yes len ρ
    rcases laws yes with rfl | earlier
    · change ls.length = 2 at len
      match ls with
      | [v,u] => exact iota prior.lower prior.joined prior.inert ρ v u
      | [] | [_] | _::_::_::_ => simp at len
    obtain ⟨l,r,_⟩ := prior.free earlier ls
    intro m
    obtain ⟨eq,ok⟩ := prior.equations earlier len ρ m
    exact ⟨(unchanged l).trans (eq.trans (unchanged r).symm),
      fun obs => retain keep (ok ((unchanged l).mp obs))⟩

theorem empty_independent : Independent EqualityModel.empty Theory.empty where
  lower := empty_lower
  joined := empty_directed
  levels := empty_levels
  fresh := by intro _ _ impossible; contradiction
  inert := empty_refl
  resident := by intro _ _ _ impossible; contradiction
  constants := by intro _ _ _ _ _ _ _ impossible; contradiction
  equations := by rintro _ _ ⟨_,impossible,_⟩; contradiction
  free := by rintro _ ⟨_,impossible,_⟩; contradiction

theorem equality : Model (Indexed EqualityModel.empty) base := by
  have prior := ((Order.checked Theory.init Revision.HistoryControls.equality).2.preserves
    Theory.init).1
  exact install empty_independent prior
    ⟨Grows.refl _,plain_eq.closed,plain_eq.noDelta,plain_eq.noProject,plain_eq.noExpand⟩
    (fun _ law => .inl (base_law.mp law))

theorem joint : Model (Indexed naturals) Order.forward ∧ Model (Indexed naturals) Order.reverse := by
  have law : ∀ ⦃d⦄, Order.forward.equations d → d = eqIotaEqn ∨ natTheory.equations d :=
    fun _ h => (Order.law_set.mp h).imp_right natTheory_equations_iff.mpr
  exact ⟨install nat_independent (Order.from_nat.trans Order.agreement.backward) Order.forward_fragment law,
    install nat_independent Order.from_nat Order.reverse_fragment
      (fun _ h => law (Order.agreement.backward.laws h))⟩

end Mettapedia.Languages.Lean.Spec.EqualitySupport
