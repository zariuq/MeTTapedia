module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductOperators

/-!
# Changing a domain and a body simultaneously

A request may use a domain reached by conversion. It need not
use the written domain. The observed domain supplies the same
input hypotheses on both sides. A representative admitted under
the requested domain is available under the written one as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A B D x a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {u v : VLevel} {c : Constant} {A' B' T : Expr}
variable {b : Expr}
variable {f g : Data → Expr → Data}

theorem Accepts.change (dom : w.path A A') (eq : X = Y)
    (under : ∀ J a, Realizes w (Given w J) X → w.typed a a A →
      f (Given w J) a = g (Given w J) a) :
    Accepts w s A X f D x I p ↔ Accepts w s A' Y g D x I p := by
  subst Y
  constructor
  · rintro ⟨path,val,J,fits,valid,body⟩
    refine ⟨dom.symm.trans path,val,J,fits,valid,?_⟩
    intro a arg
    rw [← under J a valid (path.symm.cast (arg.1.symm.trans arg.1))]
    exact body a arg
  · rintro ⟨path,val,J,fits,valid,body⟩
    have old := dom.trans path
    refine ⟨old,val,J,fits,valid,?_⟩
    intro a arg
    rw [under J a valid (old.symm.cast (arg.1.symm.trans arg.1))]
    exact body a arg

variable (model : w.model c)
include model

theorem Pair.supply (pair : Pair w C Γ ρ σ τ) (dom : w.judges Γ A A (.sort u))
    (same : Read w C ρ σ A = Read w C ρ τ A)
    (valid : Realizes w (Given w I) (Read w C ρ σ A)) (arg : w.typed a b (esubst σ A)) :
    Pair w C (.cdecl A :: Γ) (push ρ (Given w I)) (σ.cons a) (τ.cons b) :=
  pair.assume model dom arg (Given.closed w I) valid (same ▸ valid)

variable {left right : Operation}

theorem Models.binder (pair : Pair w C Γ ρ σ τ)
    (hd : w.judges Γ A A' (.sort u)) (dom : Valid w C Γ A A' (.sort u))
    (body : Models w C (.cdecl A :: Γ) left right T) :
    Accepts w s (esubst σ A) (Read w C ρ σ A)
      (fun X a => left (push ρ X) (σ.cons a)) D x I p ↔
    Accepts w s (esubst τ A') (Read w C ρ τ A')
      (fun X a => right (push ρ X) (τ.cons a)) D x I p := by
  apply Accepts.change (.one (pair.terms.congr hd)) (dom pair).1
  intro J a typed good
  exact (body (pair.supply model (hd.trans hd.symm) (dom.self model pair).1 typed good)).1

theorem Models.bind (hd : w.judges Γ A A' (.sort u)) (dom : Valid w C Γ A A' (.sort u))
    (body : Models w C (.cdecl A :: Γ) left right T) :
    Models w C Γ (bind w C A left) (bind w C A' right) (.forallE A T) := by
  intro ρ σ τ pair
  constructor
  · funext p
    cases p with
    | row s =>
      cases s with
      | value => exact propext (Models.binder model pair hd dom body)
      | type => rfl
    | _ => rfl
  · intro p seen
    cases p with
    | row s D x I p =>
      cases s with
      | type => exact False.elim seen
      | value =>
        rw [ProductObservation.bind,Function] at seen
        obtain ⟨path,arg,J,used,typed,all⟩ := seen
        have extend {a} (given : w.typed x a D) :=
          (pair.left model).supply model (hd.trans hd.symm) rfl typed (path.symm.cast given)
        have atX := extend arg
        obtain ⟨r,q,got,tight,kind,read⟩ := (body atX).2 (all x ⟨arg,by nofun⟩)
        refine ⟨.row .value D x J r,_,?_,.row used tight,.call,?_⟩
        · rw [ProductObservation.bind,Function]
          refine ⟨path,arg,J,Given.supplies _ _,typed,?_⟩
          intro a term
          have inner := extend term.1
          have same := (body.self model inner).1
          rw [same] at got
          exact got
        · rw [Read,Product]
          refine ⟨path,arg,J,rfl,typed,?_⟩
          intro a term
          obtain rfl := term.2 rfl
          exact ⟨q,kind,read⟩
    | _ => exact False.elim seen

theorem Valid.lam (hd : w.judges Γ A A' (.sort u)) (dom : Valid w C Γ A A' (.sort u))
    (body : Valid w C (.cdecl A :: Γ) B B' T) :
    Valid w C Γ (.lam A B) (.lam A' B') (.forallE A T) :=
  Models.bind (left := observe w C B) (right := observe w C B') model hd dom body

open NatShapeLattice (vlevelNonZero vlevelNonZero_imax)

theorem Valid.product (hd : w.judges Γ A A' (.sort u))
    (hb : w.judges (.cdecl A :: Γ) B B' (.sort v)) (dom : Valid w C Γ A A' (.sort u))
    (body : Valid w C (.cdecl A :: Γ) B B' (.sort v)) :
    Valid w C Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)) := by
  intro ρ σ τ pair
  constructor
  · funext p
    cases p with
    | product =>
      have change : Parts w (esubst σ A) (esubst σ.lift B) (esubst τ A') (esubst τ.lift B') :=
        ⟨.one (pair.terms.congr hd),
          .one ((pair.terms.lift_cdecl model (hd.trans hd.symm)).congr hb)⟩
      exact propext ⟨fun h => change.symm.trans h,fun h => change.trans h⟩
    | row s =>
      cases s with
      | type =>
        exact propext (Models.binder (left := observe w C B) (right := observe w C B')
          (T := .sort v) model pair hd dom body)
      | value => rfl
    | level => rfl
  · intro p seen
    cases p with
    | product => exact ⟨_,_,seen,.refl _,.product,rfl⟩
    | row s D x I p =>
      cases s with
      | value => exact False.elim seen
      | type =>
        rw [Read,Product] at seen
        have original := seen
        obtain ⟨path,arg,J,_,typed,all⟩ := seen
        obtain ⟨q,kind,instanceAt⟩ := all x ⟨arg,fun _ => rfl⟩
        have inner := (pair.left model).supply model (hd.trans hd.symm) rfl typed (path.symm.cast arg)
        obtain ⟨r,t,_,less,typeOf,read⟩ := (body inner).2 instanceAt
        have same := kind.fixed less
        subst r
        change t = Probe.level (vlevelNonZero v) at read
        subst t
        refine ⟨.row .type D x I p,_,original,.refl _,.request,?_⟩
        change Probe.level true = .level (vlevelNonZero (.imax u v))
        rw [vlevelNonZero_imax]
        cases h : vlevelNonZero v
        · rw [h] at typeOf
          exact (kind.no_proof typeOf).elim
        · rfl
    | level => exact False.elim seen

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
