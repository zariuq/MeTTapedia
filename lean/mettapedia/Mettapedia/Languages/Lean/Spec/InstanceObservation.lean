module

public import Mettapedia.Languages.Lean.Spec.EqualityModel

/-!
# Separating constant instances by finite observations

Assign at most one upper shape to each name and vector of levels.
All observations below that shape are allowed. The assignment must
respect level equality and give each active shape a type, but need
not make all the instances of a symbol observable.

The interpretation reinstates the actual equality recursor and its
computation rule. In a signature with no other active equations,
an observation of one instance rules out conversion at any type to
an instance with no observation above the bottom shape.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation

open NatWeakHead NatShapeLattice ProjectionShapes ShapeCalculus EqualityShapes
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)
open EqualityModel (Fragment)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev Profile := Name → List VLevel → Option TShape

def observes (p : Profile) : Constant :=
  fun m c ls => ∃ a, p c ls = some a ∧ m ≤ a

theorem lower (p : Profile) : Lower (observes p) := by
  rintro m n c ls le ⟨top, found, fits⟩
  exact ⟨top, found, TShape.le_trans le fits⟩

theorem directed (p : Profile) : Directed (observes p) := by
  rintro m n c ls ⟨a,ma,le⟩ ⟨b,nb,le'⟩
  cases Option.some.inj (ma.symm.trans nb)
  have both := (TShape.compat_refl a).mono le le'
  exact ⟨both,.inr ⟨a,ma,TShape.join_lub both le le'⟩⟩

abbrev view (p : Profile) := WithRec (observes p)

variable {t : Theory} {p : Profile} {m : TShape} {c : Name}
  {ls ms : List VLevel} {ρ : Valuation}

theorem visible (other : c ≠ recName eqName) (found : p c ls = some m) :
    LE_InterpWith (view p) ρ m (.const c ls) :=
  .const (.old other ⟨_,found,TShape.le_refl _⟩)

theorem unseen (other : c ≠ recName eqName) (empty : p c ls = none)
    (seen : LE_InterpWith (view p) ρ m (.const c ls)) : m ≤ TShape.bot := by
  cases seen with
  | bot low => exact low
  | const member =>
    cases member with
    | old _ h =>
      obtain ⟨_,hit,_⟩ := h
      rw [empty] at hit
      contradiction
    | recursor => contradiction

structure Admissible (t : Theory) (p : Profile) : Prop where
  levels : ∀ c ⦃us vs⦄, List.Forall₂ (· ≈ ·) us vs → p c us = p c vs
  refl : ∀ us, p eqReflName us = none
  recursor : ∀ us, p (recName eqName) us = none
  typed : ∀ ⦃n ci us a⦄, t.visible.lookup n = some ci → us.length = ci.uvars →
    p n us = some a → ∀ σ, ∃ d, LE_InterpWith (observes p) σ d (zetaErase (ci.type.instL us)) ∧ a.HasType d

theorem model (fragment : Fragment t) (laws : ∀ ⦃df⦄, t.equations df → df = eqIotaEqn)
    (ok : Admissible t p) : Model (view p) t where
  lower := EqualityShapes.lower (lower p)
  joined := EqualityShapes.directed (lower p) (directed p)
  levels := EqualityShapes.respects (by
    rintro m n us vs same ⟨a,hit,le⟩
    exact ⟨a,(ok.levels n same).symm.trans hit,le⟩)
  revision := fragment.extendsEq.revision.symm
  closed := fragment.closed
  noDelta := fragment.noDelta
  noProject := fragment.noProject
  noExpand := fragment.noExpand
  constants := EqualityModel.declared fragment.extendsEq (by
    rintro n ci us lookup len σ m ⟨a,hit,le⟩
    have ne : n ≠ recName eqName := by
      rintro rfl
      rw [ok.recursor] at hit
      contradiction
    obtain ⟨d,sees,typed⟩ := ok.typed lookup len hit σ
    refine ⟨a,d,le,visible ne hit,sees.mono_Const ?_,typed⟩
    rintro x name vs ⟨top,part,bound⟩
    refine WithRec.old ?_ ⟨top,part,bound⟩
    rintro rfl
    rw [ok.recursor] at part
    contradiction)
  equations := by
    intro df us present len σ
    cases laws present
    apply EqualityModel.iota_at (lower p) (directed p) _ len σ
    rintro a vs ⟨_,hit,_⟩
    rw [ok.refl] at hit
    contradiction

/-- Only the observation at the left endpoint has to be constructed.
The path may use arbitrary intermediate terms. -/
theorem separates {U : Nat} {Γ : List LocalDecl} {T : Expr}
    (valid : Model (view p) t) (ctx : SafeCtx t U Γ) (other : c ≠ recName eqName)
    (found : p c ls = some m) (nonzero : ¬ m ≤ TShape.bot) (missing : p c ms = none) :
    ¬ Derives t U .safe Γ (.const c ls) (.const c ms) T := by
  intro path
  have move := (valid.sound_ctx ctx path (valid.fits ctx)).1 (m := m)
  rw [stripExpr_closed (show (Expr.const c ls).ClosedN 0 from trivial),
      stripExpr_closed (show (Expr.const c ms).ClosedN 0 from trivial)] at move
  exact nonzero (unseen other missing (move.mp (visible other found)))

end Mettapedia.Languages.Lean.Spec.InstanceObservation
