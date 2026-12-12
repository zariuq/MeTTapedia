module

public import Mathlib.Data.Setoid.Basic
public import Mettapedia.GSLT.Core.GSLT
public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextConversion

/-!
# GSLT reduction at a dependent result sort

Rule schemata have a declaration telescope and independent left and right
sorts. A declaration is qualified by typing both sides and converting their
sorts once in that telescope. A firing supplies a typed substitution.
Equations use the same instance discipline. The resulting finite runs
restrict exactly to the objects at the requested sort.

The index conversion belongs to a selected dependent presentation. Installing
a new type-level computation in that presentation requires its own authority.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive

variable {Head : Type} {n : Nat}

/-- A schematic equality or directed rewrite before its typing is checked. -/
structure Schema (Head : Type) where
  arity : Nat
  telescope : Ctx Head arity
  left : Tm Head arity
  right : Tm Head arity
  leftType : Tm Head arity
  rightType : Tm Head arity

structure Schema.Qualified (s : Schema Head) (R : Rules Head) : Prop where
  left : Judgment R s.telescope s.left s.leftType
  right : Judgment R s.telescope s.right s.rightType
  conversion : Conv R.headEq s.rightType s.leftType R.computation

/-- At a particular firing the result may be displayed at any convertible
sort in the actual ambient context. -/
def InstanceAt (R : Rules Head) (schemas : Set (Schema Head)) (Γ : Ctx Head n)
    (displayed left right : Tm Head n) : Prop :=
  ∃ s ∈ schemas, ∃ σ : Sub Head s.arity n,
    FormationSensitive.CtxMor R s.telescope Γ σ ∧ left = subst σ s.left ∧ right = subst σ s.right ∧
    Conv R.headEq (subst σ s.leftType) displayed R.computation

def Formed (R : Rules Head) (Γ : Ctx Head n) (type : Tm Head n) : Prop :=
  ∃ u, R.isUniverse u ∧ Judgment R Γ type (.head u)

theorem instance_endpoints {R : Rules Head} {schemas : Set (Schema Head)}
    (qualified : ∀ s ∈ schemas, s.Qualified R) {Γ : Ctx Head n} {type left right : Tm Head n}
    (formed : Formed R Γ type) (fires : InstanceAt R schemas Γ type left right) :
    Judgment R Γ left type ∧ Judgment R Γ right type := by
  obtain ⟨s, member, σ, args, rfl, rfl, displayed⟩ := fires
  obtain ⟨u, universeHead, typeChecked⟩ := formed
  obtain ⟨hl, hr, same⟩ := qualified s member
  refine ⟨⟨typeChecked.context, .conv (hl.typing.substitute args) typeChecked.typing universeHead displayed⟩, ?_⟩
  exact ⟨typeChecked.context, .conv (hr.typing.substitute args) typeChecked.typing universeHead
    (.trans _ _ _ (same.substitute σ) displayed)⟩

/-- A dependent use of a convertible argument permits replacement at its
original result sort. The proof transports the family under substitution. -/
theorem replace_convertible_argument {R : Rules Head} (universes : UniverseRegularity R)
    {Γ : Ctx Head n} {A l r : Tm Head n} {term family : Tm Head (n+1)}
    (use : Judgment R (.snoc Γ A) term family)
    (left : Judgment R Γ l A) (right : Judgment R Γ r A)
    (same : Conv R.headEq l r R.computation) :
    Judgment R Γ (inst0 l term) (inst0 l family) ∧
      Judgment R Γ (inst0 r term) (inst0 l family) := by
  have first : Judgment R Γ (inst0 l term) (inst0 l family) :=
    ⟨left.context, use.typing.instantiate left.typing⟩
  obtain ⟨u, hu, resultSort⟩ := first.regularity universes
  exact ⟨first, ⟨right.context, .conv (use.typing.instantiate right.typing) resultSort.typing hu
    (.symm _ _ (same.inst0Argument family))⟩⟩

variable (R : Rules Head) (equations rewrites : Set (Schema Head)) (Γ : Ctx Head n) (type : Tm Head n)

def Equated := Relation.EqvGen (InstanceAt R equations Γ type)

def modulo : GSLT where
  Term := Tm Head n
  equations := Relation.EqvGen.setoid (InstanceAt R equations Γ type)
  rewrites a b := ∃ x y, Equated R equations Γ type a x ∧ InstanceAt R rewrites Γ type x y ∧
    Equated R equations Γ type y b
  rewrites_resp_left before step := by
    obtain ⟨x,y,first,edge,last⟩ := step
    exact ⟨_, ⟨x,y,.trans _ _ _ (.symm _ _ before) first,edge,last⟩, .refl _⟩
  rewrites_resp_right step after := by
    obtain ⟨x,y,first,edge,last⟩ := step
    exact ⟨x,y,first,edge,.trans _ _ _ last after⟩

theorem equated_typing (good : ∀ s ∈ equations, s.Qualified R) (formed : Formed R Γ type)
    {a b : Tm Head n} (equated : Equated R equations Γ type a b) :
    Judgment R Γ a type ↔ Judgment R Γ b type := by
  induction equated with
  | rel _ _ generator =>
    obtain ⟨left,right⟩ := instance_endpoints good formed generator
    exact ⟨fun _ => right, fun _ => left⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

theorem step_preserves (eg : ∀ s ∈ equations, s.Qualified R) (rg : ∀ s ∈ rewrites, s.Qualified R)
    (formed : Formed R Γ type) {a b : Tm Head n}
    (step : (modulo R equations rewrites Γ type).Step a b) :
    Judgment R Γ a type ∧ Judgment R Γ b type := by
  obtain ⟨_,_,before,root,after⟩ := step
  obtain ⟨left,right⟩ := instance_endpoints rg formed root
  exact ⟨(equated_typing R equations Γ type eg formed before).mpr left,
    (equated_typing R equations Γ type eg formed after).mp right⟩

/-- The object theory at a result type has precisely its typed inhabitants. -/
def fiber : GSLT where
  Term := {t : Tm Head n // Judgment R Γ t type}
  equations := Setoid.comap Subtype.val (modulo R equations rewrites Γ type).equations
  rewrites a b := (modulo R equations rewrites Γ type).Step a.val b.val
  rewrites_resp_left before edge := by
    obtain ⟨x,y,first,root,last⟩ := edge
    exact ⟨_, ⟨x,y,.trans _ _ _ (.symm _ _ before) first,root,last⟩, .refl _⟩
  rewrites_resp_right step after :=
    (modulo R equations rewrites Γ type).rewrites_resp_right step after

/-- Restricting to the typed inhabitants loses no path, since every
intermediate endpoint is typed by the qualified generators. -/
theorem fiber_reach_iff (eg : ∀ s ∈ equations, s.Qualified R) (rg : ∀ s ∈ rewrites, s.Qualified R)
    (formed : Formed R Γ type) (a b : (fiber R equations rewrites Γ type).Term) :
    (fiber R equations rewrites Γ type).MultiStep a b ↔
      (modulo R equations rewrites Γ type).MultiStep a.val b.val := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | step edge _ ih => exact .step edge ih
  · intro path
    have liftPath : ∀ {x y : Tm Head n}, (p : (modulo R equations rewrites Γ type).MultiStep x y) →
        ∀ (hx : Judgment R Γ x type) (hy : Judgment R Γ y type),
          (fiber R equations rewrites Γ type).MultiStep ⟨x,hx⟩ ⟨y,hy⟩ :=
      @GSLT.MultiStep.rec (modulo R equations rewrites Γ type)
        (fun x y _ => ∀ (hx : Judgment R Γ x type) (hy : Judgment R Γ y type),
          (fiber R equations rewrites Γ type).MultiStep ⟨x,hx⟩ ⟨y,hy⟩)
        (fun _ _ _ => .refl _)
        (fun {x y z} edge _ ih hx hz => by
          have hy := (step_preserves R equations rewrites Γ type eg rg formed edge).2
          exact @GSLT.MultiStep.step (fiber R equations rewrites Γ type) ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ edge (ih hy hz))
    exact liftPath path a.property b.property

end Mettapedia.GSLT.LanguageDef.DependentSignatures
