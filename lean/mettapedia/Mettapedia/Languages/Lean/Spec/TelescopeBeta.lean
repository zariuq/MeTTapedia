module

public import Mettapedia.Languages.Lean.Spec.Telescope
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# A function of several arguments, applied to all of them

`(fun (x₁ : A₁) … (xₙ : Aₙ) => b) a₁ … aₙ` is `b` with the arguments put in. One step of beta per
argument would instantiate the body `n` times, and type the function again for every argument that is
put in. Here the arguments replace their variables all at once (`Expr.substAll`; de Bruijn,
*Telescopic mappings in typed lambda calculus*, 1991). At the same time the substitution moves to a
larger scope: the function lives in the scope without its `k` innermost entries, so that one typing of
it serves every scope in which it is used.

* `Expr.substAll`: simultaneous substitution, and `substAll_eq_substArgs`: it is the substitution of
  one argument after the other.
* `Domains`, `Arguments`: the typings of the binders' types and of the arguments.
* `Arguments.subst`: substitution of typed arguments keeps judgments.
* `TypedDefEq.betas`: the equation, typed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## Simultaneous substitution -/

namespace Expr

/-- Replace the variables from `j` on by the terms `σ`, all at once: `j` by the first one, and so on.
The variables above them follow at `j + k`. The terms live in the scope outside. -/
def substAll (σ : List Expr) (k : Nat) : Expr → (j : Nat := 0) → Expr
  | .bvar i, j =>
    if i < j then .bvar i
    else match σ[i - j]? with
      | some a => if j = 0 then a else a.liftN j
      | none => .bvar (i - σ.length + k)
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app f a, j => .app (f.substAll σ k j) (a.substAll σ k j)
  | .lam A b, j => .lam (A.substAll σ k j) (b.substAll σ k (j + 1))
  | .forallE A b, j => .forallE (A.substAll σ k j) (b.substAll σ k (j + 1))
  | .letE A v b, j => .letE (A.substAll σ k j) (v.substAll σ k j) (b.substAll σ k (j + 1))
  | .lit l, _ => .lit l
  | .proj t i s, j => .proj t i (s.substAll σ k j)

theorem substAll_bvar (σ : List Expr) (k i j : Nat) : (Expr.bvar i).substAll σ k j =
    if i < j then .bvar i else (σ[i - j]?.map (·.liftN j)).getD (.bvar (i - σ.length + k)) := by
  unfold substAll
  split
  · rfl
  · cases σ[i - j]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      split
      · simp [*, liftN_zero]
      · rfl

/-- Without terms it is a lift. -/
theorem substAll_nil (k : Nat) (e : Expr) (j : Nat) : e.substAll [] k j = e.liftN k j := by
  induction e generalizing j with
  | bvar i => rw [substAll_bvar, liftN_bvar]; split <;> simp
  | app f a ihf iha => simp only [substAll, liftN, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [substAll, liftN, ihA, ihb]
  | letE A v b ihA ihv ihb => simp only [substAll, liftN, ihA, ihv, ihb]
  | proj _ _ s ihs => simp only [substAll, liftN, ihs]
  | sort | const | lit => rfl

/-- The innermost term can be put in last. -/
theorem substAll_cons (a : Expr) (σ : List Expr) (k : Nat) (e : Expr) (j : Nat) :
    e.substAll (a :: σ) k j = (e.substAll σ k (j + 1)).inst a j := by
  induction e generalizing j with
  | bvar i =>
    rw [substAll_bvar, substAll_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left (by omega : i < j + 1), inst_bvar_lt h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = j
      · subst h2
        rw [ite_eq_left (by omega : i < i + 1), inst_bvar_self]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, i = j + 1 + m := ⟨i - (j + 1), by omega⟩
        rw [ite_eq_right (by omega : ¬ j + 1 + m < j + 1), show j + 1 + m - j = m + 1 by omega,
          show j + 1 + m - (j + 1) = m by omega, List.getElem?_cons_succ]
        cases hm : σ[m]? with
        | some b =>
          simp only [Option.map_some, Option.getD_some]
          exact (inst_liftN_gap b a j 0 j (Nat.zero_le _) (by omega)).symm
        | none =>
          have := List.getElem?_eq_none_iff.mp hm
          simp only [Option.map_none, Option.getD_none, List.length_cons]
          rw [inst_bvar, ite_eq_right (by omega), ite_eq_right (by omega)]
          congr 1; omega
  | app f b ihf ihb => simp only [substAll, inst, ihf, ihb]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [substAll, inst, ihA, ihb]
  | letE A v b ihA ihv ihb => simp only [substAll, inst, ihA, ihv, ihb]
  | proj _ _ s ihs => simp only [substAll, inst, ihs]
  | sort | const | lit => rfl

/-- The outermost term can be put in first, into a term whose outer variables were lifted. -/
theorem substAll_snoc (a : Expr) (σ : List Expr) (k : Nat) (e : Expr) (j : Nat) :
    e.substAll (σ ++ [a]) k j =
      ((e.liftN k (σ.length + 1 + j)).inst a (σ.length + j)).substAll σ 0 j := by
  induction σ generalizing j with
  | nil =>
    rw [List.nil_append, substAll_cons, substAll_nil, substAll_nil, liftN_zero]
    simp [Nat.add_comm]
  | cons b σ ih =>
    rw [List.cons_append, substAll_cons, ih, substAll_cons, List.length_cons,
      show σ.length + 1 + (j + 1) = σ.length + 1 + 1 + j by omega,
      show σ.length + (j + 1) = σ.length + 1 + j by omega]

/-- **All at once is one after the other.** -/
theorem substAll_eq_substArgs (as : List Expr) (k : Nat) (e : Expr) :
    e.substAll as.reverse k = substArgs (e.liftN k as.length) as := by
  induction as generalizing e k with
  | nil => rw [List.reverse_nil, substAll_nil]; rfl
  | cons a as ih =>
    rw [List.reverse_cons, substAll_snoc, ih, liftN_zero, substArgs_cons]
    simp

/-- Substitution in a function of several arguments. -/
theorem substAll_lamTel_cons (σ : List Expr) (k : Nat) (A : Expr) (As : List Expr) (b : Expr)
    (j : Nat) : (lamTel (A :: As) b).substAll σ k j =
      .lam (A.substAll σ k j) ((lamTel As b).substAll σ k (j + 1)) := rfl

end Expr

/-! ## Typed telescopes -/

section Typed

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
  (safety : Lean.DefinitionSafety)

/-- `Domains Γ As Δ`: the domains `As` are types, each in the scope of those before it, and `Δ` is the
scope of the body. -/
inductive Domains : List Expr → List Expr → List Expr → Prop where
  | nil {Γ : List Expr} : Domains Γ [] Γ
  | cons {Γ Δ As : List Expr} {A : Expr} {l : VLevel} :
      TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) A A (.sort l) →
      Domains (A :: Γ) As Δ → Domains Γ (A :: As) Δ

/-- `Arguments Γ k σ As as`: the arguments `as` have the types `As`, in which the earlier arguments `σ`
are put in, the last one first, and the outer variables are lifted by `k`. -/
inductive Arguments (Γ : List Expr) (k : Nat) : List Expr → List Expr → List Expr → Prop where
  | nil {σ : List Expr} : Arguments Γ k σ [] []
  | cons {σ As as : List Expr} {A a : Expr} :
      TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) a a (A.substAll σ k) →
      Arguments Γ k (a :: σ) As as → Arguments Γ k σ (A :: As) (a :: as)

/-- The terms `σ` of the scope `Γ` can be put in for the innermost variables of the scope `Δ`. Below them
`Δ` is `Γ` without its `k` innermost entries. -/
inductive Instance (Γ : List Expr) (k : Nat) : List Expr → List Expr → Prop where
  | nil (fits : k ≤ Γ.length) : Instance Γ k [] (Γ.drop k)
  | cons {σ Δ : List Expr} {A a : Expr} : Instance Γ k σ Δ →
      TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) a a (A.substAll σ k) →
      Instance Γ k (a :: σ) (A :: Δ)

variable {ext pg E eqs U safety}

/-- The entries `Θ` inside a scope, with `σ` put in for what stands below them. -/
def substScope (σ : List Expr) (k : Nat) : List Expr → List Expr
  | [] => []
  | A :: Θ => A.substAll σ k Θ.length :: substScope σ k Θ

theorem length_substScope (σ : List Expr) (k : Nat) (Θ : List Expr) :
    (substScope σ k Θ).length = Θ.length := by
  induction Θ with
  | nil => rfl
  | cons _ _ ih => simp [substScope, ih]

/-- **Substitution of typed terms keeps judgments**, also below further entries `Θ`. -/
theorem Instance.subst (closed : EnvClosed E eqs) {Γ σ Δ : List Expr} {k : Nat}
    (I : Instance ext pg E eqs U safety Γ k σ Δ) : ∀ (Θ : List Expr) {e₁ e₂ T : Expr},
    TypedDefEq ext pg E eqs U safety ((Θ ++ Δ).map .cdecl) e₁ e₂ T →
    TypedDefEq ext pg E eqs U safety ((substScope σ k Θ ++ Γ).map .cdecl)
      (e₁.substAll σ k Θ.length) (e₂.substAll σ k Θ.length) (T.substAll σ k Θ.length) := by
  induction I with
  | nil fits =>
    intro Θ e₁ e₂ T H
    rw [Expr.substAll_nil, Expr.substAll_nil, Expr.substAll_nil]
    refine H.weakN closed ?_
    clear H
    induction Θ with
    | nil =>
      have := LiftCtx.zero (Γ := (Γ.drop k).map .cdecl) ((Γ.take k).map .cdecl)
        (n := k) (by simp [fits])
      rwa [← List.map_append, List.take_append_drop] at this
    | cons A Θ ih =>
      simp only [substScope, Expr.substAll_nil, List.cons_append, List.map_cons, List.length_cons]
      exact .succ (d := .cdecl A) ih
  | @cons σ Δ A a I ha ih =>
    intro Θ e₁ e₂ T H
    have inner := ih (Θ ++ [A]) (by simpa using H)
    rw [List.length_append, List.length_singleton] at inner
    simp only [Expr.substAll_cons]
    refine inner.instN closed (d₀ := .cdecl (A.substAll σ k)) ha ?_
    clear H inner
    induction Θ with
    | nil => exact .zero
    | cons B Θ ih =>
      simp only [substScope, List.cons_append, List.map_cons, List.length_cons,
        List.length_append, List.length_nil, Expr.substAll_cons]
      exact .succ (d := .cdecl (B.substAll σ k (Θ.length + 1))) ih

theorem Domains.lam {Γ Δ As : List Expr} {b c T : Expr}
    (D : Domains ext pg E eqs U safety Γ As Δ)
    (H : TypedDefEq ext pg E eqs U safety (Δ.map .cdecl) b c T) :
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) (Expr.lamTel As b) (Expr.lamTel As c)
      (Expr.forallTel As T) := by
  induction D with
  | nil => exact H
  | cons hA _ ih => exact .lamDF hA (ih H)

/-- Equal functions stay equal when they are applied to the arguments. -/
theorem Arguments.congr {Γ σ As as : List Expr} {k : Nat}
    (H : Arguments ext pg E eqs U safety Γ k σ As as) : ∀ {f g T : Expr},
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) f g ((Expr.forallTel As T).substAll σ k) →
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) (f.appN as) (g.appN as)
      (T.substAll (as.reverse ++ σ) k) := by
  induction H with
  | nil => intro f g T e; exact e
  | @cons σ As as A a ha _ ih =>
    intro f g T e
    have := ih (T := T) (by rw [Expr.substAll_cons]; exact .appDF e ha)
    simpa using this

/-- **A function of several arguments, applied to all of them, is its body with the arguments put in.**
The function lives in the scope without the `k` innermost entries of `Γ`, its domains and body are
typed there, and the arguments in `Γ`. -/
theorem TypedDefEq.betas (closed : EnvClosed E eqs) {Γ As as Δ : List Expr} {k : Nat} {b T : Expr}
    (fits : k ≤ Γ.length) (domains : Domains ext pg E eqs U safety (Γ.drop k) As Δ)
    (body : TypedDefEq ext pg E eqs U safety (Δ.map .cdecl) b b T)
    (arguments : Arguments ext pg E eqs U safety Γ k [] As as) :
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) (((Expr.lamTel As b).liftN k).appN as)
      (b.substAll as.reverse k) (T.substAll as.reverse k) := by
  -- with the earlier arguments `σ` put in, for the rest of the telescope
  suffices ∀ {σ Δ' : List Expr}, Instance ext pg E eqs U safety Γ k σ Δ' →
      Arguments ext pg E eqs U safety Γ k σ As as → Domains ext pg E eqs U safety Δ' As Δ →
      TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) (((Expr.lamTel As b).substAll σ k).appN as)
        (b.substAll (as.reverse ++ σ) k) (T.substAll (as.reverse ++ σ) k) by
    simpa [Expr.substAll_nil] using this (.nil fits) arguments domains
  clear arguments domains
  intro σ Δ' I arguments domains
  induction arguments generalizing Δ' with
  | nil =>
    cases domains
    exact I.subst closed [] body
  | @cons σ As as A a ha rest ih =>
    cases domains with
    | cons hA domains =>
      have first := TypedDefEq.beta (I.subst closed [A] (domains.lam body)) ha
      have next := ih (.cons I ha) domains
      rw [Expr.substAll_cons a σ k (Expr.lamTel As b) 0] at next
      simpa using (rest.congr (by rw [Expr.substAll_cons]; exact first)).trans next

end Typed

end Mettapedia.Languages.Lean.Spec
