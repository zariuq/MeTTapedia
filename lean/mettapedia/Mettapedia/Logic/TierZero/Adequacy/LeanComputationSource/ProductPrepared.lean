module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCalls

/-!
# Typed expressions with stable observations

These rules construct witnesses for domains of a dependent
telescope without assuming soundness of every constant in the
surrounding theory. They can thus be used when proving the
interpretation of the next active symbol.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A B x y a b : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst} {n : Nat}
variable {Γ : List LocalDecl} {u v : VLevel} {c : Constant} {A' B' T : Expr} {f g : Operation}

def Prepared (w : Target) (C : Interpretation) (Γ : List LocalDecl) (x y T : Expr) :=
  w.judges Γ x y T ∧ Valid w C Γ x y T

theorem Prepared.var (hit : LocalTyLookup Γ i A) :
    Prepared w C Γ (.bvar i) (.bvar i) A :=
  ⟨.bvar hit,fun _ _ _ pair => ⟨rfl,pair.first.variableAt hit⟩⟩

theorem Prepared.sort (left : u.WF w.levels) (right : v.WF w.levels) (eq : u ≈ v) :
    Prepared w C Γ (.sort u) (.sort v) (.sort (.succ u)) :=
  ⟨.sortDF left right eq,Valid.sort eq⟩

theorem Prepared.silent {n : Name} {ls us : List VLevel}
    (typed : w.judges Γ (.const n ls) (.const n us) T)
    (none : ∀ ks, C n ks = ProductObservation.silent) :
    Prepared w C Γ (.const n ls) (.const n us) T := by
  refine ⟨typed,?_⟩
  intro ρ σ τ _
  rw [Read,Read,none,none]
  exact ⟨rfl,fun _ bad => False.elim bad⟩

theorem Prepared.app (fn : Prepared w C Γ x y (.forallE A B)) (ok : Stable w C)
    (arg : Prepared w C Γ a b A) :
    Prepared w C Γ (.app x a) (.app y b) (B.inst a) :=
  ⟨.appDF fn.1 arg.1,Valid.app ok arg.1 fn.2 arg.2⟩

theorem Prepared.product (dom : Prepared w C Γ A A' (.sort u)) (model : w.model c)
    (body : Prepared w C (.cdecl A :: Γ) B B' (.sort v)) :
    Prepared w C Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)) :=
  ⟨.forallEDF dom.1 body.1,Valid.product model dom.1 body.1 dom.2 body.2⟩

theorem Prepared.left (h : Prepared w C Γ x y T) (model : w.model c) : Prepared w C Γ x x T :=
  ⟨h.1.trans h.1.symm,h.2.self model⟩

theorem Prepared.lam (dom : Prepared w C Γ A A' (.sort u)) (model : w.model c)
    (body : Valid w C (.cdecl A :: Γ) x y T) : Valid w C Γ (.lam A x) (.lam A' y) (.forallE A T) :=
  Valid.lam model dom.1 dom.2 body

theorem Prepared.bind (dom : Prepared w C Γ A A' (.sort u)) (model : w.model c)
    (body : Models w C (.cdecl A :: Γ) f g T) :
    Models w C Γ (ProductObservation.bind w C A f) (ProductObservation.bind w C A' g) (.forallE A T) :=
  Models.bind model dom.1 dom.2 body

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
