module

public import Mettapedia.OSLF.Syntax.BindingCloneFoldSubstitution

/-!
# Models of a binding signature in types

Give every sort a type of values, and every operation a function from the values of its arguments to a value of its
sort. An argument below binders counts as a function of the values of the bound variables. A term in the context `Γ`
is then a function of the values of its variables (`eval`), and a substitution is a composition (`eval_bind`).

No type has to have an element, so a model can show that a derivation depends on a variable of some sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding
open BindingCloneFoldSubstitution (interpret)
open FreeBindingTerms (FamilyArgs)

universe u

namespace TypeModel

/-- A value for each variable of a context. -/
abbrev Valuation {Srt : Type} (value : Srt → Type u) (Γ : List Srt) := (s : Srt) → Var Γ s → value s

namespace Valuation
variable {Srt : Type} {value : Srt → Type u} {Γ : List Srt}

/-- The valuation of the empty context. -/
def nil : Valuation value [] := fun _ v => nomatch v

/-- One more variable, in front. -/
def cons {a : Srt} (x : value a) (ρ : Valuation value Γ) : Valuation value (a :: Γ)
  | _, .zero => x
  | _, .succ v => ρ _ v

/-- Values for a list of new variables, in front of the old ones. -/
def append : {bs : List Srt} → Valuation value bs → Valuation value Γ → Valuation value (bs ++ Γ)
  | [], _, ρ => ρ
  | _ :: _, β, ρ => cons (β _ .zero) (append (fun s v => β s (.succ v)) ρ)
end Valuation

/-- The values of the arguments of an operation. -/
def ArgumentValues {Srt : Type} (value : Srt → Type u) : List (List Srt × Srt) → Type u
  | [] => PUnit
  | (bs, s) :: rest => (Valuation value bs → value s) × ArgumentValues value rest

end TypeModel

open TypeModel in
/-- A type of values for each sort and a function for each operation. -/
structure TypeModel (S : Signature) where
  value : S.Srt → Type u
  operation : ∀ {s : S.Srt} (o : S.Op s), ArgumentValues value (S.arity o) → value s

namespace TypeModel
variable {S : Signature} (M : TypeModel.{u} S)

/-- What a term in a context denotes: a function of the values of the variables. -/
abbrev Denotation (Γ : Ctx S) (s : S.Srt) : Type u := Valuation M.value Γ → M.value s

/-- The values of arguments that are given as functions of the values of the variables. -/
def arguments {Γ : Ctx S} (ρ : Valuation M.value Γ) :
    {arity : List (List S.Srt × S.Srt)} → FamilyArgs S M.Denotation arity Γ → ArgumentValues M.value arity
  | _, .nil => .unit
  | _, .cons head tail => (fun β => head (β.append ρ), arguments ρ tail)

/-- Substitution of functions of the values of the variables. -/
def substitution : BindingSubstitutionAlgebra.Algebra.{u} S where
  Carrier := M.Denotation
  injectVar v := fun ρ => ρ _ v
  substitute env t := fun ρ => t fun s v => env s v ρ
  substitute_var _ _ _ := rfl
  substitute_identity _ := rfl
  substitute_comp _ _ _ := rfl

theorem liftEnvironment_append {Γ Δ : Ctx S}
    (env : BindingSubstitutionAlgebra.Environment S M.Denotation Γ Δ) (ρ : Valuation M.value Δ) :
    ∀ (bs : List S.Srt) (β : Valuation M.value bs) (s : S.Srt) (v : Var (bs ++ Γ) s),
      M.substitution.liftEnvironment env bs s v (β.append ρ) = β.append (fun s v => env s v ρ) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, β, s, .succ v => liftEnvironment_append env ρ bs (fun s v => β s (.succ v)) s v

theorem arguments_substitute {Γ Δ : Ctx S}
    (env : BindingSubstitutionAlgebra.Environment S M.Denotation Γ Δ) (ρ : Valuation M.value Δ) :
    ∀ {arity : List (List S.Srt × S.Srt)} (args : FamilyArgs S M.Denotation arity Γ),
      M.arguments ρ (M.substitution.substituteArgs env args) = M.arguments (fun s v => env s v ρ) args
  | _, .nil => rfl
  | _, .cons (bs := bs) head tail => by
      refine Prod.ext (funext fun β => ?_) (arguments_substitute env ρ tail)
      exact congrArg head (funext fun s => funext fun v => M.liftEnvironment_append env ρ bs β s v)

/-- The model as an algebra of terms with substitution. -/
def algebra : BindingCloneAlgebra.Algebra.{u} S where
  substitution := M.substitution
  operation o args := fun ρ => M.operation o (M.arguments ρ args)
  operation_substitute env o args := funext fun ρ => congrArg (M.operation o) (M.arguments_substitute env ρ args).symm

/-- The value of a term at values of its variables. -/
def eval {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (ρ : Valuation M.value Γ) : M.value s :=
  interpret M.algebra t ρ

/-- The values of the arguments of an operation in a term. -/
def evalArgs {Γ : Ctx S} {arity : List (List S.Srt × S.Srt)} (args : Args S arity Γ) (ρ : Valuation M.value Γ) :
    ArgumentValues M.value arity :=
  M.arguments ρ (BindingCloneFoldSubstitution.interpretArgs M.algebra args)

variable {Γ Δ : Ctx S} {s : S.Srt}

@[simp] theorem eval_var (v : Var Γ s) (ρ : Valuation M.value Γ) : M.eval (.var v) ρ = ρ s v := rfl

theorem eval_op (o : S.Op s) (args : Args S (S.arity o) Γ) (ρ : Valuation M.value Γ) :
    M.eval (.op o args) ρ = M.operation o (M.evalArgs args ρ) := rfl

theorem eval_rename (r : Ren S Γ Δ) (t : Term S Γ s) (ρ : Valuation M.value Δ) :
    M.eval (rename r t) ρ = M.eval t fun s v => ρ s (r s v) :=
  congrFun (BindingCloneFoldSubstitution.interpret_rename M.algebra r t) ρ

theorem evalArgs_rename (r : Ren S Γ Δ) {arity : List (List S.Srt × S.Srt)} (args : Args S arity Γ)
    (ρ : Valuation M.value Δ) : M.evalArgs (renameArgs r args) ρ = M.evalArgs args fun s v => ρ s (r s v) := by
  refine (congrArg (M.arguments ρ) (BindingCloneFoldSubstitution.interpretArgs_rename M.algebra r args)).trans ?_
  exact M.arguments_substitute _ ρ _

/-- **The value of a term after a substitution** is its value at the values of what is substituted. -/
theorem eval_bind (σ : Sub S Γ Δ) (t : Term S Γ s) (ρ : Valuation M.value Δ) :
    M.eval (bind σ t) ρ = M.eval t fun s v => M.eval (σ s v) ρ :=
  congrFun (BindingCloneFoldSubstitution.interpret_bind M.algebra σ t) ρ

/-- A new variable does not change the value. -/
theorem eval_weaken {a : S.Srt} (t : Term S Γ s) (x : M.value a) (ρ : Valuation M.value Γ) :
    M.eval (weaken (t := a) t) (Valuation.cons x ρ) = M.eval t ρ :=
  M.eval_rename _ t _

/-- One term for the first variable. -/
theorem eval_inst {a : S.Srt} (t : Term S (a :: Γ) s) (x : Term S Γ a) (ρ : Valuation M.value Γ) :
    M.eval (inst t x) ρ = M.eval t (Valuation.cons (M.eval x ρ) ρ) := by
  refine (M.eval_bind _ t ρ).trans (congrArg (M.eval t) ?_)
  funext s v
  cases v <;> rfl

end TypeModel
end Mettapedia.OSLF.Binding
