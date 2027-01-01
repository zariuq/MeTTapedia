module

public import Mettapedia.Languages.Lean.Spec.InstanceFunction

/-!
# An observable data argument after equivalent prefixes

A second graph answers only at the shape assigned to the first
argument. Assign this shape to exactly the selected instances of one
data name. The result then detects a change of argument name or of
argument universe, even if the two function heads are spelled differently.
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

variable {t : Theory} {c a i j : Name} {ls ms xs ys : List VLevel} {U : Nat}
  {Γ : List LocalDecl} {p : Profile} {T A B : Expr}

theorem Entry.distinct (x : Entry t i A) (y : Entry t j B) (diff : A ≠ B) : i ≠ j := by
  rintro rfl
  have eq := Option.some.inj (x.present.symm.trans y.present)
  exact diff (x.typeOf.symm.trans ((congrArg ConstInfo.type eq).trans y.typeOf))

theorem absent_argument {ρ : Valuation}
    (other : j ≠ recName eqName) (empty : p j ys = none)
    (fn : c ≠ recName eqName) (full : p c ms = some (graph result))
    (seen : LE_InterpWith (view p) ρ TShape.zero (.app (.const c ms) (.const j ys))) :
    False := by
  obtain ⟨f,b,h,k,le⟩ := app_inv seen
  have blocked := unseen other empty k
  have top := restricts fn full h
  have fails : ¬ result.T ≤ b := fun he => nonzero (TShape.le_trans he blocked)
  have misses := (TShape.app_lam'_single_le (x := result) (v := result) b).2 fails
  exact nonzero (TShape.le_trans le (TShape.le_trans
    (TShape.app_mono top (TShape.le_refl b)) misses))

variable (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
    (ctx : SafeCtx t U Γ) (domain : Entry t a universeOne) (fn : Entry t c (arrow a))
    (first : Entry t i (ground a)) (second : Entry t j (ground a))

include fragment laws ctx domain fn first second

theorem inputs (proof : Derives t U .safe Γ
    (.app (.const c ls) (.const i xs)) (.app (.const c ms) (.const j ys)) T) :
    Equivalent ls ms ∧ i = j ∧ Equivalent xs ys := by
  have ca := fn.distinct domain (by intro eq; cases eq)
  have ci := fn.distinct first (by intro eq; cases eq)
  have cj := fn.distinct second (by intro eq; cases eq)
  have ia := first.distinct domain (by intro eq; cases eq)
  have ja := second.distinct domain (by intro eq; cases eq)
  have same := application fragment laws ctx domain fn ca proof
  refine ⟨same, ?_⟩
  by_contra changed
  let p := select (carrier a) i xs TShape.zero
  have base : Admissible t p := (carrier_ok domain).add (element_point first ia xs)
  have free : ∀ us, p c us = none := by
    intro us
    simp [p,carrier,select,ci,ca,unobserved]
  have dom : p a [] = some TShape.nat := by
    unfold p
    rw [select,ite_eq_right (Ne.symm ia)]
    exact select_hit ..
  have test := graph_point fn free dom result Shape.HasType.zero_nat ls
  let q := select p c ls (graph result)
  have valid : Model (view q) t := model fragment laws (base.add test)
  have incoming : q i xs = some TShape.zero := by
    unfold q
    rw [select,ite_eq_right (Ne.symm ci)]
    exact select_hit ..
  have outgoing : q j ys = none := by
    unfold q
    rw [select,ite_eq_right (Ne.symm cj)]
    by_cases name : i = j
    · subst j
      exact select_miss (fun eq => changed ⟨rfl,eq⟩)
    · simp [p,carrier,select,Ne.symm name,ja,unobserved]
  have other : q c ms = some (graph result) := by
    unfold q
    rw [select,ite_eq_left rfl,ite_eq_left same]
  have move := (valid.sound_ctx ctx proof (valid.fits ctx)).1 (m := TShape.zero)
  simp only [stripExpr_const,stripExpr_app] at move
  have left : LE_InterpWith (view q) Valuation.nil TShape.zero
      (.app (.const c ls) (.const i xs)) :=
    through_call (test := result) fn.recursor (select_hit ..)
      (visible (m := TShape.zero) first.recursor incoming)
  exact absent_argument second.recursor outgoing fn.recursor other (move.mp left)

omit fragment laws ctx domain second in
/-- Congruence needs only the public declarations of the two names.
It also records the exact common type. -/
theorem apply_same (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (len : ls.length = fn.info.uvars)
    (in_left : ∀ l ∈ xs, l.WF U) (in_right : ∀ l ∈ ys, l.WF U)
    (width : xs.length = first.info.uvars) (heads : Equivalent ls ms) (args : Equivalent xs ys) :
    Derives t U .safe Γ (.app (.const c ls) (.const i xs))
      (.app (.const c ms) (.const i ys)) (ground a) := by
  have d := @Derives.constDF t U .safe Γ _ _ _ _ fn.present fn.allowed
    (by rw [fn.typeOf]; simp [arrow,ground,Expr.LevelWF]) left right len heads
  have a' := @Derives.constDF t U .safe Γ _ _ _ _ first.present first.allowed
    (by rw [first.typeOf]; simp [ground,Expr.LevelWF]) in_left in_right width args
  rw [fn.typeOf] at d
  rw [first.typeOf] at a'
  exact .appDF (A := ground a) (B := ground a) d a'

omit second in
/-- Both directions for a common data name. There is no restriction
on the conversion path used to compare the applications. -/
theorem applied_iff
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (in_left : ∀ l ∈ xs, l.WF U) (in_right : ∀ l ∈ ys, l.WF U)
    (len : ls.length = fn.info.uvars) (width : xs.length = first.info.uvars) :
    (∃ T, Derives t U .safe Γ (.app (.const c ls) (.const i xs))
        (.app (.const c ms) (.const i ys)) T) ↔ Equivalent ls ms ∧ Equivalent xs ys := by
  constructor
  · rintro ⟨_,proof⟩
    obtain ⟨heads,_,args⟩ := inputs fragment laws ctx domain fn first first proof
    exact ⟨heads,args⟩
  · rintro ⟨heads,args⟩
    exact ⟨_,apply_same fn first left right len in_left in_right width heads args⟩

end Mettapedia.Languages.Lean.Spec.InstanceObservation
