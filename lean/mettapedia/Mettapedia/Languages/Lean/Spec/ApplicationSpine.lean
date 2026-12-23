module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Comparing dependent applications

An equation can fire at a prefix of an application. A recursor can also
take a step in its major premise while its parameters stay fixed. In both
cases the remaining arguments depend on the result of the prefix.

A spine records the comparisons of the arguments and any conversions of
the intervening types. Cutting the spine at a position retains the type at
that position. The head can come from an earlier telescope, while every
argument comparison takes place at the actual call site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

/-- The input type, two argument lists and the result type of an application.
The codomain is instantiated at the left argument, as in `TypedDefEq.appDF`. -/
inductive ApplicationSpine (R : Expr → Expr → Expr → Prop) :
    Expr → List Expr → List Expr → Expr → Prop where
  | nil {A} : ApplicationSpine R A [] [] A
  | arg {A B a b xs ys T} :
      R a b A → ApplicationSpine R (B.inst a) xs ys T →
      ApplicationSpine R (.forallE A B) (a :: xs) (b :: ys) T
  | convert {A B u xs ys T} :
      R A B (.sort u) → ApplicationSpine R B xs ys T → ApplicationSpine R A xs ys T

namespace ApplicationSpine

variable {R S : Expr → Expr → Expr → Prop} {A B T : Expr} {xs ys us vs : List Expr}

theorem length_eq (proof : ApplicationSpine R A xs ys T) : xs.length = ys.length := by
  induction proof with
  | nil => rfl
  | arg _ _ ih => exact congrArg Nat.succ ih
  | convert _ _ ih => exact ih

theorem map (proof : ApplicationSpine R A xs ys T)
    (send : ∀ {x y U}, R x y U → S x y U) : ApplicationSpine S A xs ys T := by
  induction proof with
  | nil => exact .nil
  | arg p _ ih => exact .arg (send p) ih
  | convert p _ ih => exact .convert (send p) ih

theorem append (first : ApplicationSpine R A xs ys B) (rest : ApplicationSpine R B us vs T) :
    ApplicationSpine R A (xs ++ us) (ys ++ vs) T := by
  induction first with
  | nil => exact rest
  | arg p _ ih => exact .arg p (ih rest)
  | convert p _ ih => exact .convert p (ih rest)

/-- Every cut retains the intervening dependent type. Conversely the
two pieces compose exactly when the result type meets the input type. -/
theorem split (n : Nat) :
    ApplicationSpine R A xs ys T ↔
      ∃ U, ApplicationSpine R A (xs.take n) (ys.take n) U ∧
        ApplicationSpine R U (xs.drop n) (ys.drop n) T := by
  constructor
  · intro proof
    induction proof generalizing n with
    | nil => simp only [List.take_nil, List.drop_nil]; exact ⟨_, .nil, .nil⟩
    | arg p q ih =>
      cases n with
      | zero => exact ⟨_, .nil, .arg p q⟩
      | succ n =>
        obtain ⟨U, first, rest⟩ := ih n
        exact ⟨U, .arg p first, rest⟩
    | convert p _ ih =>
      obtain ⟨U, first, rest⟩ := ih n
      exact ⟨U, .convert p first, rest⟩
  · rintro ⟨U, first, rest⟩
    simpa only [List.take_append_drop] using first.append rest

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : Nat} {safety : Lean.DefinitionSafety}
variable {Γ : List LocalDecl} {f g : Expr} {eqs : Equation → Prop}

theorem apply (arguments : ApplicationSpine
    (TypedDefEq ext pg E eqs U safety Γ) A xs ys T)
    (head : TypedDefEq ext pg E eqs U safety Γ f g A) :
    TypedDefEq ext pg E eqs U safety Γ (f.appN xs) (g.appN ys) T := by
  induction arguments generalizing f g with
  | nil => exact head
  | arg arg _ ih => exact ih (.appDF head arg)
  | convert cast _ ih => exact ih (.defeqDF cast head)

/-- The identity applied to the nearest local variable reduces to that
variable. Cutting away its binder would make the result ill scoped. -/
theorem local_argument (closed : EnvClosed E eqs) :
    let prop := Expr.sort .zero
    let x := Expr.bvar 0
    let y := Expr.app (.lam prop x) x
    ApplicationSpine (TypedDefEq ext pg E eqs U safety [.cdecl prop])
      (.forallE prop prop) [y] [x] prop ∧
    ¬ ApplicationSpine (TypedDefEq ext pg E eqs U safety [])
      (.forallE prop prop) [y] [x] prop := by
  intro prop x y
  have localTy (Δ : List LocalDecl) :
      TypedDefEq ext pg E eqs U safety (.cdecl prop :: Δ) x x prop :=
    .bvar (.zeroC (ty := prop))
  have redex : TypedDefEq ext pg E eqs U safety [.cdecl prop] y x prop :=
    .beta (B := prop) (localTy _) (localTy _)
  refine ⟨.arg redex .nil, ?_⟩
  intro escaped
  have head : TypedDefEq ext pg E eqs U safety []
      (.lam prop x) (.lam prop x) (.forallE prop prop) :=
    .lamDF (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) (localTy [])
  have h := TypedDefEq.closedN closed (escaped.apply head) trivial
  exact Nat.lt_irrefl 0 h.2.1.2

/-- Recheck a field or another repeated expression at a variable. Reverse
the beta step and follow it forward to type the exact instance. This uses
only the local judgments and works without a global closedness premise. -/
theorem beta_diagonal {a x : Expr}
    (body : TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) x x B)
    (argument : TypedDefEq ext pg E eqs U safety Γ a a A) :
    TypedDefEq ext pg E eqs U safety Γ (x.inst a) (x.inst a) (B.inst a) := by
  have step := TypedDefEq.beta body argument
  exact .trans (.symm step) step

/-- A comparison can be specialized by abstracting both sides, applying
both to the same argument and contracting the two redexes. -/
theorem beta_instance {a x y : Expr} {u : Lean4Lean.VLevel}
    (domain : TypedDefEq ext pg E eqs U safety Γ A A (.sort u))
    (body : TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) x y B)
    (argument : TypedDefEq ext pg E eqs U safety Γ a a A) :
    TypedDefEq ext pg E eqs U safety Γ (x.inst a) (y.inst a) (B.inst a) := by
  have lhs := TypedDefEq.beta (.trans body (.symm body)) argument
  have rhs := TypedDefEq.beta (.trans (.symm body) body) argument
  have middle := TypedDefEq.appDF (.lamDF domain body) argument
  exact .trans (.symm lhs) (.trans middle rhs)

/-- When the argument also changes, transport the right result along
the comparison of the two instantiated codomains. The latter is itself
obtained by abstraction, application and two beta steps at a sort. -/
theorem beta_transport {a b x y : Expr} {u v : Lean4Lean.VLevel}
    (domain : TypedDefEq ext pg E eqs U safety Γ A A (.sort u))
    (codomain : TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) B B (.sort v))
    (body : TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) x y B)
    (argument : TypedDefEq ext pg E eqs U safety Γ a b A) :
    TypedDefEq ext pg E eqs U safety Γ (x.inst a) (y.inst b) (B.inst a) := by
  have ha := TypedDefEq.trans argument (.symm argument)
  have hb := TypedDefEq.trans (.symm argument) argument
  have types : TypedDefEq ext pg E eqs U safety Γ
      (B.inst b) (B.inst a) (.sort v) :=
    .trans (.symm (.beta codomain hb))
      (.trans (.appDF (.lamDF domain codomain) (.symm argument)) (.beta codomain ha))
  have lhs := TypedDefEq.beta (.trans body (.symm body)) ha
  have rhs := TypedDefEq.beta (.trans (.symm body) body) hb
  exact .trans (.symm lhs)
    (.trans (.appDF (.lamDF domain body) argument) (.defeqDF types rhs))

/-- In a local definition the body may also use the defining equation.
The let comparison carries it until both zeta steps have been checked. -/
theorem zeta_instance {a x y : Expr} {u : Lean4Lean.VLevel}
    (enabled : ext = true)
    (domain : TypedDefEq ext pg E eqs U safety Γ A A (.sort u))
    (value : TypedDefEq ext pg E eqs U safety Γ a a A)
    (body : TypedDefEq ext pg E eqs U safety (.ldecl A a :: Γ) x y B) :
    TypedDefEq ext pg E eqs U safety Γ (x.inst a) (y.inst a) (B.inst a) := by
  have lhs := TypedDefEq.zeta enabled value (.trans body (.symm body))
  have rhs := TypedDefEq.zeta enabled value (.trans (.symm body) body)
  have middle := TypedDefEq.letDF enabled domain value body
  exact .trans (.symm lhs) (.trans middle rhs)

/-- A missing lift can change the local variable even though both
instantiations are well typed at exactly the same type. -/
theorem capture (eqs : Equation → Prop) :
    let prop := Expr.sort .zero
    let x := Expr.bvar 0
    let a := Expr.bvar 1
    let Γ := [LocalDecl.cdecl prop, .cdecl prop]
    let same := TypedDefEq ext pg E eqs U safety Γ
    same (x.lift.inst a) (x.lift.inst a) prop ∧
    same (x.inst a) (x.inst a) prop ∧
    x.lift.inst a ≠ x.inst a := by
  intro prop x a Γ same
  have here (Δ : List LocalDecl) :
      TypedDefEq ext pg E eqs U safety (.cdecl prop :: Δ) x x prop :=
    .bvar (.zeroC (ty := prop))
  have next (Δ : List LocalDecl) :
      TypedDefEq ext pg E eqs U safety (.cdecl prop :: .cdecl prop :: Δ) a a prop :=
    .bvar (.succ (.zeroC (ty := prop)))
  refine ⟨beta_diagonal (next [.cdecl prop]) (next []),
    beta_diagonal (here Γ) (next []), ?_⟩
  change Expr.bvar 0 ≠ Expr.bvar 1
  decide

end ApplicationSpine
end Mettapedia.Languages.Lean.Spec
