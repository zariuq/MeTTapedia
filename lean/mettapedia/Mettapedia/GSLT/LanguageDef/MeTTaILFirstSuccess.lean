module

public import MeTTaIL.Semantics.Eval

/-!
# One traversal for pure evaluation and recorded queries

Root lookup is the only effect of the traversal. An interpretation of
that effect may return the reduct directly or retain its observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILFirstSuccess

open MeTTaIL

mutual
  @[specialize] def step {m : Type → Type} [Monad m] (read : AST → m (Option AST)) :
      AST → m (Option AST)
    | source@(.var _) => read source
    | source@(.sexp label args) => do
      match ← read source with
      | some reduct => pure (some reduct)
      | none =>
        let changed ← arguments read args
        pure (changed.map (.sexp label))
    | source@(.subst body replacement binder) => do
      match ← read source with
      | some reduct => pure (some reduct)
      | none =>
        match ← step read body with
        | some reduct => pure (some (.subst reduct replacement binder))
        | none =>
          let changed ← step read replacement
          pure (changed.map (fun reduct => .subst body reduct binder))

  @[specialize] def arguments {m : Type → Type} [Monad m] (read : AST → m (Option AST)) :
      List AST → m (Option (List AST))
    | [] => pure none
    | first :: rest => do
      match ← step read first with
      | some reduct => pure (some (reduct :: rest))
      | none =>
        let changed ← arguments read rest
        pure (changed.map (first :: ·))
end

@[specialize] def evaluate {m : Type → Type} [Monad m] (read : AST → m (Option AST)) :
    Nat → AST → m AST
  | 0, source => pure source
  | fuel + 1, source => do
    match ← step read source with
    | none => pure source
    | some reduct => evaluate read fuel reduct

section Interpretation

variable {m n : Type → Type} [Monad m] [Monad n]
variable (f : ∀ {α : Type}, m α → n α)
variable (preservePure : ∀ (α : Type) (value : α), f (pure value : m α) = pure value)
variable (preserveBind : ∀ {α β : Type} (x : m α) (next : α → m β),
  f (x >>= next) = (f x >>= fun result => f (next result)))
variable (read : AST → m (Option AST))

include preservePure preserveBind

mutual
  theorem map_step (source : AST) : f (step read source) = step (fun t => f (read t)) source := by
    cases source with
    | var name => rfl
    | sexp label args =>
      simp only [step, preserveBind]
      congr 1
      funext answer
      cases answer <;> simp only [preservePure, preserveBind, map_arguments args]
    | subst body replacement binder =>
      simp only [step, preserveBind]
      congr 1
      funext answer
      cases answer with
      | some reduct => exact preservePure _ _
      | none =>
        simp only [preserveBind, map_step body]
        congr 1
        funext result
        cases result <;>
          simp only [preservePure, preserveBind, map_step replacement]

  theorem map_arguments (args : List AST) :
      f (arguments read args) = arguments (fun t => f (read t)) args := by
    cases args with
    | nil => exact preservePure _ _
    | cons first rest =>
      simp only [arguments, preserveBind, map_step first]
      congr 1
      funext answer
      cases answer <;> simp only [preservePure, preserveBind, map_arguments rest]
end

theorem map_evaluate (fuel : Nat) (source : AST) :
    f (evaluate read fuel source) = evaluate (fun t => f (read t)) fuel source := by
  induction fuel generalizing source with
  | zero => exact preservePure _ _
  | succ fuel ih =>
    simp only [evaluate, preserveBind, map_step f preservePure preserveBind read]
    congr 1
    funext answer
    cases answer with
    | none => exact preservePure _ _
    | some reduct => exact ih reduct

end Interpretation

section FirstSuccess

variable (p : Presentation) (read : AST → Option AST)

mutual
  theorem step_eq (agrees : ∀ source, read source = (baseReducts p source).head?) (source : AST) :
      step (m := Id) read source = oneStep p source := by
    cases source with
    | var name =>
      have base := agrees (.var name)
      cases h : baseReducts p (.var name) <;> simpa [step, oneStep, h] using base
    | sexp label args =>
      change (match read (.sexp label args) with
        | some reduct => some reduct
        | none => (arguments (m := Id) read args).map (.sexp label)) = _
      rw [agrees]
      cases h : baseReducts p (.sexp label args) with
      | cons reduct tail => simp [oneStep, h]
      | nil => simp [oneStep, h, arguments_eq agrees args]
    | subst body replacement binder =>
      change (match read (.subst body replacement binder) with
        | some reduct => some reduct
        | none => match step (m := Id) read body with
          | some reduct => some (.subst reduct replacement binder)
          | none => (step (m := Id) read replacement).map (fun reduct => .subst body reduct binder)) = _
      rw [agrees]
      cases h : baseReducts p (.subst body replacement binder) with
      | cons reduct tail => simp [oneStep, h]
      | nil =>
        simp only [oneStep, h, List.head?_nil, step_eq agrees body]
        cases oneStep p body <;> simp [step_eq agrees replacement]

  theorem arguments_eq (agrees : ∀ source, read source = (baseReducts p source).head?) (args : List AST) :
      arguments (m := Id) read args = oneStepList p args := by
    cases args with
    | nil => rfl
    | cons first rest =>
      change (match step (m := Id) read first with
        | some reduct => some (reduct :: rest)
        | none => (arguments (m := Id) read rest).map (first :: ·)) = _
      rw [step_eq agrees first]
      cases h : oneStep p first <;> simp [oneStepList, h, arguments_eq agrees rest]
end

theorem evaluate_eq (agrees : ∀ source, read source = (baseReducts p source).head?)
    (fuel : Nat) (source : AST) :
    evaluate (m := Id) read fuel source = eval p fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    change (match step (m := Id) read source with
      | none => source
      | some reduct => evaluate (m := Id) read fuel reduct) = _
    rw [step_eq p read agrees]
    cases h : oneStep p source <;> simp [eval, h, ih]

end FirstSuccess

#print axioms map_evaluate
#print axioms evaluate_eq

end Mettapedia.GSLT.LanguageDef.MeTTaILFirstSuccess
