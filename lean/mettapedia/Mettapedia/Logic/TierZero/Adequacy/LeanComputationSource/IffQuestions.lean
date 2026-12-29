module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffTyping
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingIff

/-!
# Both field equations and eta of the equivalence record

The two projections return the supplied maps in opposite directions.
The calculation uses the reference projection computation rule at
the actual constructor slots. Eta rebuilds the receiver from those
two projections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Through Reads)
open TypedProjection (Typed Allowed)
open _root_.Lean (DefinitionSafety)

namespace EquivalenceRecord

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {p q x y e : Expr}

abbrev built (p q x y : Expr) := (introduce p q).appN [x,y]

theorem two_parameters (left : Revision.Derives t U s Γ p p (.sort .zero))
    (right : Revision.Derives t U s Γ q q (.sort .zero)) :
    Through (Typed t U s Γ) 0 schema [p,q] (fields p q) := by
  refine .enter left ?_
  rw [Expr.inst,fields_subst]
  refine .enter right ?_
  rw [fields_subst]
  change Through _ _ (fields (p.lift.inst q) ((Expr.bvar 0).inst q)) [] _
  rw [Expr.lift,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero]
  exact .stop

theorem maps (left : Revision.Derives t U s Γ x x (implies p q))
    (right : Revision.Derives t U s Γ y y (implies q p)) :
    Through (Typed t U s Γ) 2 (fields p q) [x,y] (carrier p q) := by
  rw [fields,implies]
  refine .enter left ?_
  rw [Expr.lift,Expr.inst_lift_self,implies]
  refine .enter right ?_
  rw [Expr.lift,Expr.inst_lift_self]
  exact .stop

theorem reads_fields (current : t.revision = .v438) (closed : EnvClosed t.visible t.equations)
    (left : Revision.Derives t U s Γ p p (.sort .zero))
    (right : Revision.Derives t U s Γ q q (.sort .zero)) (e : Expr) :
    Reads (Allowed t U s Γ .zero) iffName e [p,q] 0 schema (implies p q) ∧
    Reads (Allowed t U s Γ .zero) iffName e [p,q] 1 schema (implies q p) := by
  have guard : t.fieldGuard .zero .zero := by
    rw [Theory.fieldGuard,current]
    exact fun _ _ => rfl
  have one : Allowed t U s Γ .zero (implies p q) :=
    ⟨.zero,trivial,implication_type closed left right,guard⟩
  have two : Allowed t U s Γ .zero (implies q p) :=
    ⟨.zero,trivial,implication_type closed right left,guard⟩
  refine ⟨⟨_,parameters p q,.here one⟩,_,parameters p q,.later (fun _ => one) ?_⟩
  rw [Expr.lift,Expr.inst_lift_self]
  exact .here two

variable (current : t.revision = .v438) (closed : EnvClosed t.visible t.equations)
    (installed : IffInstalled t.visible) (grant : t.allow Features.projections iffName)
    (left : Revision.Derives t U s Γ p p (.sort .zero))
    (right : Revision.Derives t U s Γ q q (.sort .zero))
include current closed installed grant left right

theorem reconstruct (enabled : t.allow Features.eta iffName)
    (obj : Revision.Derives t U s Γ e e (carrier p q)) :
    Revision.Derives t U s Γ e (RecordEta.expansion iffName iffIntroName [] [p,q] e 2) (carrier p q) := by
  have row := typed installed left right
  exact row.eta enabled rfl obj (TypedSpine.reconstruction closed row grant obj
    (two_parameters left right) (field_types current closed left right) (result p q))

theorem projections (forward : Revision.Derives t U s Γ x x (implies p q))
    (backward : Revision.Derives t U s Γ y y (implies q p)) :
    let obj := built p q x y
    Revision.Derives t U s Γ obj obj (carrier p q) ∧
    Revision.Derives t U s Γ (.proj iffName 0 obj) x (implies p q) ∧
    Revision.Derives t U s Γ (.proj iffName 1 obj) y (implies q p) := by
  intro obj
  have row := typed installed left right
  have all : Through (Typed t U s Γ) 0 schema ([p,q] ++ [x,y]) (carrier p q) :=
    ProjectionWalk.split.mpr ⟨_,two_parameters left right,maps forward backward⟩
  have term := TypedProjection.apply_all row.constructor all
  obtain ⟨a,b⟩ := reads_fields current closed left right obj
  refine ⟨term,row.compute grant (i := 0) (by decide) term a rfl all rfl
    (ReadbackWalk.join (parameters p q) .start) .same,?_⟩
  exact row.compute grant (i := 1) (by decide) term b rfl all rfl
    (ReadbackWalk.join (parameters p q) (TypeGeneration.second_field p q x)) .same

end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
