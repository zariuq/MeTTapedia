module

public import Mettapedia.Machines.Places.LeanClosures
public import Mettapedia.Machines.Places.ResidualAgreement

/-!
# Positive conversion shortcuts on Lean values

Two operands may be suspended after different amounts of work.
An equal residual is sufficient even with pending application or
strict frames. The original operands retain their typing obligations.
A miss says nothing about other conversion rules, in particular eta
or proof irrelevance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanClosures

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open LeanExpr Whnf Whnf.Residual LeanHeadService

variable {B Node : Type} {V : Backing exprSyntax B Node}
    {d left right : Nat} {x y : Cell Node} {A B' : Expr}
    {ext : Bool} (s : LeanStore V ext)
    {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    (admitted : CfgAdmitted ext pg s.cfg eqs)

local notation "draw" => denoteAt (leanBacking V ext) s d
local notation "head" => leanHeadService V ext
local notation "T" => FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
local notation "J" => TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
local notation "L" => Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ

include admitted in
theorem partial_typed (valid : x.Valid exprSyntax d) (typed : T (draw x) A) (n : Nat) :
    J (draw x) (draw (atStep head s d x n)) A ∧ T (draw (atStep head s d x n)) A :=
  leanFastSteps_typed_sound admitted typed (atStep_spec head s d valid n).2

include admitted in
theorem converts (okX : x.Valid exprSyntax d) (okY : y.Valid exprSyntax d)
    (typeX : T (draw x) A) (typeY : T (draw y) B') (cast : L B' A)
    (hit : meet head s d left right x y) : J (draw x) (draw y) A := by
  have a := (partial_typed s admitted okX typeX left).1
  have b := (partial_typed s admitted okY typeY right).1
  rw [(meet_iff head s d okX okY _ _).mp hit] at a
  exact .trans a (cast _ _ (.symm b))

include admitted in
theorem sorts {u v : VLevel} (okX : x.Valid exprSyntax d) (okY : y.Valid exprSyntax d)
    (typeX : T (draw x) (.sort u)) (typeY : T (draw y) (.sort v))
    (hit : meet head s d left right x y) : L (draw x) (draw y) := by
  have a := (partial_typed s admitted okX typeX left).1
  have b := (partial_typed s admitted okY typeY right).1
  rw [(meet_iff head s d okX okY _ _).mp hit] at a
  exact Check.Lift.trans (Check.Lift.of_sort a) (Check.Lift.of_sort (.symm b))

/-- The equal-head shortcut on completed computations is contained
in the family of finite residual comparisons. -/
theorem includes_final (okX : x.Valid exprSyntax d) (okY : y.Valid exprSyntax d)
    {fuel : Nat} (done : whnfEqPlaceCheck V ext s d fuel x y) :
    ∃ i j, meet head s d i j x y = true := by
  rw [greatest _ _ _ okX okY,agrees_iff]
  unfold whnfEqPlaceCheck at done
  cases a : runWhnf head s d fuel x with
  | none => rw [a] at done; contradiction
  | some p =>
    cases b : runWhnf head s d fuel y with
    | none => rw [a,b] at done; contradiction
    | some q =>
      rw [a,b] at done
      obtain ⟨vp,l,_⟩ := whnfPlace_sound head s d fuel okX a
      obtain ⟨vq,r,_⟩ := whnfPlace_sound head s d fuel okY b
      have eq := (eqPlaceAt_iff (leanBacking V ext) s vp.1 vp.2 vq.1 vq.2).mp done
      exact ⟨_,l,eq.symm ▸ r⟩

/-- Different allocated slots, including coalesced equal values,
can give a hit before either body is evaluated. -/
theorem immediate {e : Expr} {ρ : Nat → Nat} {l r : Node} {i j : Nat}
    (first : Nat → Cell Node) (second : Nat → Cell Node)
    (lc : V.denoteNode s.store l = body e)
    (rc : V.denoteNode s.store r = body (OpenTerms.ren ρ e))
    (okX : (packed l e first i).Valid exprSyntax d)
    (okY : (packed r (OpenTerms.ren ρ e) second j).Valid exprSyntax d) :
    meet head s d 0 0 (packed l e first i) (packed r (OpenTerms.ren ρ e) second j) ↔
      ∀ k, e.hasLooseBVar k = true → draw (second (ρ k)) = draw (first k) := by
  have hl : (leanBacking V ext).denoteNode s l = body e := lc
  have hr : (leanBacking V ext).denoteNode s r = body (OpenTerms.ren ρ e) := rc
  rw [start,eqPlaceAt_iff _ _ okX.1 okX.2 okY.1 okY.2,read s hl,read s hr,eq_comm,retarget]
  rfl

include admitted in
theorem on_rows {e f : Expr} {l r : Node} {i j : Nat}
    (first second : Nat → Cell Node)
    (lc : V.denoteNode s.store l = body e) (rc : V.denoteNode s.store r = body f)
    (okX : (packed l e first i).Valid exprSyntax d)
    (okY : (packed r f second j).Valid exprSyntax d)
    (typeX : T (esubst (draw ∘ first) e) A) (typeY : T (esubst (draw ∘ second) f) A)
    (hit : meet head s d left right (packed l e first i) (packed r f second j)) :
    J (esubst (draw ∘ first) e) (esubst (draw ∘ second) f) A := by
  have hl : (leanBacking V ext).denoteNode s l = body e := lc
  have hr : (leanBacking V ext).denoteNode s r = body f := rc
  rw [← read s hl first d i] at typeX ⊢
  rw [← read s hr second d j] at typeY ⊢
  exact converts s admitted okX okY typeX typeY (Check.Lift.refl _) hit

end Mettapedia.Machines.Places.LeanClosures
