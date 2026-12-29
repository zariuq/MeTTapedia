module

public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Testing one dependent identity

A returned hypothesis can be used after comparing its open type with
the requested type. One such comparison suffices for every argument.
At a particular argument the two resulting types may be computed by
different derivations, even at different universes.

We prove the necessary transport of judgments without an injectivity
or unique typing assumption. Disjoint observations rule out this
conversion. A failed search or distinct printed indices do not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.IdentityObservation

open Lean4Lean Check
open NatLitArith (NatOp)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {s : Lean.DefinitionSafety} {Γ : List LocalDecl}
    {A P Q q L R x y : Expr} {i j u v : VLevel}

local notation "J" => TypedDefEq ext pg E eqs U s

/-- Conversion at the source fibers. The fast path of the comparison
checks syntax only and therefore needs one typing premise. -/
theorem open_conversion {search : Task → Res Expr}
    (correct : ResSound ext pg E eqs U s search)
    (formed : J Γ P P (.sort u)) (found : conv search Γ P Q = .ok ()) :
    ∃ w, J Γ P Q (.sort w) := by
  unfold conv at found
  split at found
  · next eq =>
    rw [← Expr.eqB_iff.mp eq]
    exact ⟨_,formed⟩
  · obtain ⟨T,answer,rest⟩ := Res.bind_eq_ok found
    obtain ⟨w,sortOk,_⟩ := Res.map_eq_ok rest
    exact ⟨w,toSort_sound correct sortOk _ _ (correct _ _ answer)⟩

/-- The extra binder for the evidence must shift every free variable
of Q. In particular its argument becomes the second most recent one. -/
theorem identity (closed : EnvClosed E eqs) (domain : J Γ A A (.sort u))
    (same : J (.cdecl A :: Γ) P Q (.sort v)) :
    J Γ (.lam A (.lam P (.bvar 0))) (.lam A (.lam P (.bvar 0)))
      (.forallE A (.forallE P Q.lift)) := by
  apply TypedDefEq.lamDF domain
  apply TypedDefEq.lamDF (same.trans same.symm)
  exact .defeqDF (TypedDefEq.weak closed (.cdecl P) same) (.bvar .zeroC)

/-- We need only transport between types. None of the three proofs
of equality needs to have inferred the same sort as another. -/
theorem observation (closed : EnvClosed E eqs)
    (same : J (.cdecl A :: Γ) P Q (.sort v))
    (argument : J Γ q q A)
    (left : J Γ (P.inst q) L (.sort i))
    (right : J Γ (Q.inst q) R (.sort j)) :
    J Γ x y L ↔ J Γ x y R := by
  have middle : J Γ (P.inst q) (Q.inst q) (.sort v) :=
    TypedDefEq.inst_cdecl closed same argument
  exact ⟨fun h => .defeqDF right (.defeqDF middle (.defeqDF left.symm h)),
    fun h => .defeqDF left (.defeqDF middle.symm (.defeqDF right.symm h))⟩

variable {eqL : List Equation} {arithL : List NatOp} {fuel : Nat}

/-- A successful reference comparison provides both the complete
proof term and the pointwise transport used by observations. -/
theorem checked (closed : EnvClosed E eqs)
    (laws : ∀ df ∈ eqL, eqs df)
    (families : ∀ op ∈ arithL, op.Family ext pg E eqs U s)
    (domain : J Γ A A (.sort u)) (formed : J (.cdecl A :: Γ) P P (.sort v))
    (found : conv (run ext pg E eqL arithL U s fuel) (.cdecl A :: Γ) P Q = .ok ()) :
    J Γ (.lam A (.lam P (.bvar 0))) (.lam A (.lam P (.bvar 0)))
      (.forallE A (.forallE P Q.lift)) ∧
    ∀ {q L R x y i j}, J Γ q q A → J Γ (P.inst q) L (.sort i) →
      J Γ (Q.inst q) R (.sort j) → (J Γ x y L ↔ J Γ x y R) := by
  obtain ⟨_,same⟩ := open_conversion (run_sound laws families fuel) formed found
  exact ⟨identity closed domain same,fun arg l r => observation closed same arg l r⟩

/-- A single typed distinction is enough at every fuel.
This refutes this comparison, never the truth of the proposed result. -/
theorem separates (closed : EnvClosed E eqs)
    (laws : ∀ df ∈ eqL, eqs df) (families : ∀ op ∈ arithL, op.Family ext pg E eqs U s)
    (formed : J (.cdecl A :: Γ) P P (.sort v)) (argument : J Γ q q A)
    (left : J Γ (P.inst q) L (.sort i)) (right : J Γ (Q.inst q) R (.sort j))
    (holds : J Γ x y L) (fails : ¬ J Γ x y R) (n : Nat) :
    conv (run ext pg E eqL arithL U s n) (.cdecl A :: Γ) P Q ≠ .ok () := by
  intro answer
  obtain ⟨_,same⟩ := open_conversion (run_sound laws families n) formed answer
  exact fails ((observation closed same argument left right).mp holds)

namespace Controls

/-- Under P : Prop, use the family (fun Q : Prop => Q) P. -/
def redex : Expr := .app (.lam (.sort .zero) (.bvar 0)) (.bvar 0)

def proof : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

def target (result : Expr) : Expr :=
  .forallE (.sort .zero) (.forallE (.bvar 0) result)

/-- Inside the final binder P is one position further away. -/
theorem shifted (pg : ProjGuardPolicy) :
    check true pg .empty [] [] 0 .safe 24 [] proof proof (target redex.lift) = true := by
  cases pg <;> decide +kernel

theorem unshifted (pg : ProjGuardPolicy) :
    check true pg .empty [] [] 0 .safe 24 [] proof proof (target redex) = false := by
  cases pg <;> decide +kernel

theorem proof_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg .empty (fun _ => False) 0 .safe [] proof proof (target redex.lift) := by
  exact check_sound (by simp) (by simp) (shifted pg)

end Controls

end Mettapedia.Languages.Lean.Spec.IdentityObservation
