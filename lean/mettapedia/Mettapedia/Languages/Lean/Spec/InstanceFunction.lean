module

public import Mettapedia.Languages.Lean.Spec.InstanceData

/-!
# A rigid function retains its instance through application

A finite graph maps the least possible input to an observable zero.
It can thereby distinguish different instances of an abstract function
even when the two actual arguments are completely unknown. The same
graph with a nontrivial test of the input will distinguish data arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation

open NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)
open EqualityModel (Fragment)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev arrow (a : Name) : Expr := .forallE (ground a) (ground a)

abbrev result : WShape 1 := WShape.zero
abbrev graph (test : WShape 1) := (WShape.lam' (WShapeFun.single test result)).T

theorem graph_type (x : WShape 1) (hx : x.HasType WShape.nat) :
    (graph x).HasType (WShape.forallE WShape.nat (WShapeFun.single x WShape.nat)).T :=
  TShape.HasType.T_iff.mpr (WShape.HasType.lam'_single hx Shape.HasType.zero_nat)

theorem graph_visible (x : WShape 1) : ¬ graph x ≤ TShape.bot := by
  intro low
  have out := TShape.app_mono low (TShape.le_refl x.T)
  rw [TShape.app_bot_l] at out
  exact nonzero (TShape.le_trans TShape.le_app_lam'_single out)

variable {t : Theory} {c a : Name} {ls ms : List VLevel} {U : Nat}
  {Γ : List LocalDecl} {p : Profile} {T : Expr}

theorem graph_point (entry : Entry t c (arrow a)) (free : ∀ us, p c us = none)
    (dom : p a [] = some TShape.nat) (test : WShape 1) (hx : test.HasType WShape.nat)
    (ls : List VLevel) : Point t p c ls (graph test) := by
  apply entry.observation free
  intro us _ σ
  have sees (τ : Valuation) :
      LE_InterpWith (observes p) τ (WShape.nat (n := 1)).T (ground a) := by
    refine .const ⟨_,dom,?_⟩
    have le := (TShape.lift_eqv (x := WShape.nat) (Nat.zero_le 1)).2
    rw [WShape.lift_nat] at le
    exact le
  exact ⟨_,.forallE_single (sees σ) hx (sees _), graph_type test hx⟩

abbrev uniform : WShape 1 := WShape.bot

theorem ignores (entry : Entry t c (arrow a)) (different : c ≠ a) (ls : List VLevel) :
    Point t (carrier a) c ls (graph uniform) :=
  graph_point entry (fun _ => by simp [select,different,unobserved])
    (select_hit ..) _ WShape.HasType.bot_nat ls

theorem restricts {g : TShape} {ρ : Valuation}
    (other : c ≠ recName eqName) (found : p c ls = some g)
    {f : TShape} (obs : LE_InterpWith (view p) ρ f (.const c ls)) : f ≤ g := by
  cases obs with
  | bot low => exact TShape.le_trans low (TShape.bot_le _)
  | const member =>
    cases member with
    | old _ h =>
      obtain ⟨_,hit,le⟩ := h
      cases Option.some.inj (found.symm.trans hit)
      exact le
    | recursor => contradiction

theorem through_call {ρ : Valuation} {x : Expr} {test : WShape 1}
    (head : c ≠ recName eqName) (found : p c ls = some (graph test))
    (input : LE_InterpWith (view p) ρ test.T x) :
    LE_InterpWith (view p) ρ TShape.zero (.app (.const c ls) x) :=
  .app (visible head found) input (TShape.le_app_lam'_single (v := result))

variable (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
    (ctx : SafeCtx t U Γ) (domain : Entry t a universeOne) (entry : Entry t c (arrow a))
    (different : c ≠ a)

include fragment laws ctx domain entry different

theorem function_iff (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (len : ls.length = entry.info.uvars) :
    (∃ T, Derives t U .safe Γ (.const c ls) (.const c ms) T) ↔ Equivalent ls ms :=
  exact_at fragment laws ctx entry (by simp [arrow,ground,Expr.LevelWF]) left right len
    (carrier_ok domain) (ignores entry different ls) (graph_visible _)

theorem application {x y : Expr}
    (proof : Derives t U .safe Γ (.app (.const c ls) x) (.app (.const c ms) y) T) :
    Equivalent ls ms := by
  by_contra miss
  let q := select (carrier a) c ls (graph uniform)
  have valid : Model (view q) t :=
    model fragment laws ((carrier_ok domain).add (ignores entry different ls))
  have move := (valid.sound_ctx ctx proof (valid.fits ctx)).1 (m := TShape.zero)
  simp only [stripExpr_const,stripExpr_app] at move
  have yes : LE_InterpWith (view q) Valuation.nil TShape.zero
      (.app (.const c ls) (stripExpr Γ x)) :=
    through_call (test := uniform) entry.recursor (select_hit ..) (.bot (TShape.le_bot.mpr rfl))
  obtain ⟨g,b,head,_,low⟩ := app_inv (move.mp yes)
  have empty := unseen entry.recursor (select_miss miss) head
  have out := TShape.app_mono empty (TShape.le_refl b)
  rw [TShape.app_bot_l] at out
  exact nonzero (TShape.le_trans low out)

end Mettapedia.Languages.Lean.Spec.InstanceObservation
