module

public import Mettapedia.Languages.Lean.Spec.InferenceMemo

/-!
# Checking a binding view when the result type is not requested

A lambda still checks its domain and its body below a fresh binder.
An application still checks the argument at the declared domain. It
does not instantiate the codomain. A let checks its value, even if the
body never uses it. No lambda type or let result is constructed here.

The scope of the comparison is the same syntactic procedure as
`InferenceView`. In particular a failed visit does not establish that
a conversion is impossible.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView

open Mettapedia.Machines.SyntaxView

variable {X : Type} {a : Access Layer Expr X} {ext : Bool} {E : Env} {U : Nat}
    {safety : DefinitionSafety}

/-- Inference is requested only of children whose types the rule uses. -/
def validate (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (a : Access Layer Expr X) : Nat → X → Context → Bool
  | 0, _, _ => false
  | n+1, x, Γ =>
    let get := (typing ext E U safety).run expose a n
    match a.head x with
    | .bvar i => (Γ i).isSome
    | .sort u => decide (u.WF U)
    | .const c ls =>
      match E.lookup c with
      | some ci => decide (constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧
          (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars)
      | none => false
    | .app f u =>
      match get f Γ with
      | some (.forallE A _) => decide (get u Γ = some A)
      | _ => false
    | .lam A b =>
      match get A Γ with
      | some (.sort _) => validate ext E U safety a n b (extend Γ (fun _ => a.read A))
      | _ => false
    | .forallE A b =>
      match get A Γ, get b (extend Γ (fun _ => a.read A)) with
      | some (.sort _), some (.sort _) => true
      | _, _ => false
    | .letE A v b =>
      if ext then
        match get A Γ with
        | some (.sort _) =>
          if get v Γ = some (a.read A) then
            validate ext E U safety a n b (extend Γ (fun _ => a.read A))
          else false
        | _ => false
      else false
    | .lit l =>
      (rule ext E U safety ((typing ext E U safety).direct expose n) (.lit l) Γ).isSome
    | .proj .. => false

private theorem accepts {P : Prop} [Decidable P] (t : Expr) :
    decide P = (if P then some t else none).isSome := by
  by_cases h : P <;> simp [h]

theorem validate_eq (depth : Nat) (x : X) (Γ : Context) :
    validate ext E U safety a depth x Γ =
      ((typing ext E U safety).run expose a depth x Γ).isSome := by
  induction depth generalizing x Γ with
  | zero => rfl
  | succ n ih =>
    rw [validate, Procedure.run]
    have step : (typing ext E U safety).step = rule ext E U safety := rfl
    rw [step]
    cases a.head x with
    | bvar | proj | lit => rfl
    | sort u =>
      simp only [Functor.map, rule]
      exact accepts _
    | const c ls =>
      simp only [Functor.map, rule]
      cases E.lookup c with
      | none => rfl
      | some ci => exact accepts _
    | app f u =>
      simp only [Functor.map, rule]
      cases (typing ext E U safety).run expose a n f Γ with
      | none => rfl
      | some t =>
        cases t with
        | forallE => exact accepts _
        | _ => rfl
    | lam A b =>
      simp only [Functor.map, rule, ih]
      cases (typing ext E U safety).run expose a n A Γ with
      | none => rfl
      | some t =>
        cases t with
        | sort => exact Option.isSome_map.symm
        | _ => rfl
    | forallE A b =>
      simp only [Functor.map, rule]
      cases (typing ext E U safety).run expose a n A Γ with
      | none => rfl
      | some t =>
        cases t with
        | sort =>
          cases (typing ext E U safety).run expose a n b (extend Γ (fun _ => a.read A)) with
          | none => rfl
          | some w => cases w <;> rfl
        | _ => rfl
    | letE A v b =>
      simp only [Functor.map, rule, ih]
      cases ext with
      | false => rfl
      | true =>
        cases (typing true E U safety).run expose a n A Γ with
        | none => rfl
        | some t =>
          cases t with
          | sort =>
            by_cases ok : (typing true E U safety).run expose a n v Γ = some (a.read A) <;>
              simp [ok]
          | _ => rfl

theorem validate_iff (law : a.Accurate expose) (depth : Nat) (x : X) (Γ : List LocalDecl) :
    validate ext E U safety a depth x (localTy? Γ) = true ↔
      ∃ t, infer ext E U safety depth Γ (a.read x) = some t := by
  rw [validate_eq, ← infer_eq law]
  exact Option.isSome_iff_exists

theorem validate_sound (law : a.Accurate expose) {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {depth : Nat} {x : X} {Γ : List LocalDecl}
    (yes : validate ext E U safety a depth x (localTy? Γ) = true) :
    ∃ t, TypedHasType ext pg E eqs U safety Γ (a.read x) t := by
  obtain ⟨t, proof⟩ := (validate_iff law _ _ _).mp yes
  exact ⟨t, infer_sound proof⟩

end Mettapedia.Languages.Lean.Spec.ExpressionView
