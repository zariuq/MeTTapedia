module

public import Mettapedia.Languages.Lean.Spec.ClosureSubstitution

/-!
# The largest uniform region for a typed closure environment

A substitution acts on the local declarations and has the usual
weakening beyond them. In extended Lean, transport of all comparisons
forces precisely the checks on values of assumptions and definitions.
The necessity proof uses only a variable and the local zeta rule.
For individual requests the inverse direction can be confined to
the support of both operands and their type.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead

def Aligned (Γ Δ : List LocalDecl) (σ : Subst) :=
  ∀ i, σ (i + Γ.length) = .bvar (i + Δ.length)

def Transports (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ Δ : List LocalDecl) (σ : Subst) :=
  ∀ {x y T}, TypedDefEq true pg E eqs U safety Γ x y T →
    TypedDefEq true pg E eqs U safety Δ (esubst σ x) (esubst σ y) (esubst σ T)

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} {Γ Δ Ω : List LocalDecl} {σ τ : Subst}
    (closed : EnvClosed E eqs)

theorem Supplies.aligned {ext : Bool} (env : Supplies ext pg E eqs U safety Γ Δ σ) :
    Aligned Γ Δ σ := by
  induction env with
  | lift Γ extra =>
    intro i
    simp only [Subst.shift,List.length_append,Expr.bvar.injEq]
    omega
  | bind _ _ ih =>
    intro i
    rw [List.length_cons,← Nat.add_assoc,Subst.cons]
    exact ih i

include closed in
theorem necessary_values (tail : Aligned Γ Δ σ)
    (ok : Transports pg E eqs U safety Γ Δ σ) :
    Supplies true pg E eqs U safety Γ Δ σ := by
  induction Γ generalizing σ with
  | nil =>
    have shift : σ = Subst.shift Δ.length := funext tail
    rw [shift]
    simpa only [List.append_nil] using
      (Supplies.lift (ext := true) (pg := pg) (E := E) (eqs := eqs)
        (U := U) (safety := safety) [] Δ)
  | cons d Γ ih =>
    let rest : Subst := fun i => σ (i+1)
    have eta : σ = rest.cons (σ 0) := by
      funext i; cases i <;> rfl
    have aligned : Aligned Γ Δ rest := by
      intro i
      simpa only [rest,List.length_cons,Nat.add_assoc] using tail i
    have others : Transports pg E eqs U safety Γ Δ rest := by
      intro x y T h
      have applied := ok (h.weak closed d)
      rw [eta,lift_esubst_cons,lift_esubst_cons,lift_esubst_cons] at applied
      exact applied
    rw [eta]
    apply Supplies.bind (ih aligned others)
    cases d with
    | cdecl A =>
      have first := ok (TypedDefEq.bvar .zeroC)
      rw [eta,lift_esubst_cons] at first
      exact first
    | ldecl A v =>
      have first := ok (TypedDefEq.bvarZeta rfl .zero)
      rw [eta,lift_esubst_cons,lift_esubst_cons] at first
      exact first

include closed in
theorem uniform :
    Supplies true pg E eqs U safety Γ Δ σ ↔
      Aligned Γ Δ σ ∧ Transports pg E eqs U safety Γ Δ σ :=
  ⟨fun env => ⟨env.aligned,fun h => env.apply closed h⟩,
    fun h => necessary_values closed h.1 h.2⟩

include closed in
theorem Supplies.compose (first : Supplies true pg E eqs U safety Γ Δ σ)
    (second : Supplies true pg E eqs U safety Δ Ω τ) :
    Supplies true pg E eqs U safety Γ Ω (fun i => esubst τ (σ i)) := by
  apply necessary_values closed
  · intro i
    simp only [first.aligned i,esubst,second.aligned i]
  · intro x y T h
    simpa only [esubst_comp] using second.apply closed (first.apply closed h)

def Restores (σ τ : Subst) (e : Expr) :=
  ∀ i ∈ slots e, esubst τ (σ i) = .bvar i

theorem restores_iff (e : Expr) (σ τ : Subst) :
    esubst τ (esubst σ e) = e ↔ Restores σ τ e := by
  rw [esubst_comp]
  have h := read_iff e (fun i => esubst τ (σ i)) Subst.id
  rw [esubst_id] at h
  simp only [h,Agree,Restores,member,Subst.id]

include closed in
theorem compare_iff (forward : Supplies true pg E eqs U safety Γ Δ σ)
    (back : Supplies true pg E eqs U safety Δ Γ τ)
    {x y T : Expr} (left : Restores σ τ x) (right : Restores σ τ y)
    (domain : Restores σ τ T) :
    TypedDefEq true pg E eqs U safety Δ (esubst σ x) (esubst σ y) (esubst σ T) ↔
      TypedDefEq true pg E eqs U safety Γ x y T := by
  refine ⟨?_,forward.apply closed⟩
  intro known
  have original := back.apply closed known
  rwa [(restores_iff ..).mpr left,(restores_iff ..).mpr right,
    (restores_iff ..).mpr domain] at original

end Mettapedia.Languages.Lean.Spec.Closures
