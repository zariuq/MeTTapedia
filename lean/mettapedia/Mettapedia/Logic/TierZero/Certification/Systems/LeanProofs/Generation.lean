module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
public import Lean4Lean.Theory.Typing.Strong

/-!
# The types of Lean's terms, former by former

In an ordered environment of lean4lean and a well-formed context, a term has a type exactly when its
parts have types of the right form and the type is convertible with the one that the former of the term
gives: the declared type of a variable, the next sort for a sort, the type of a constant at its levels, the
codomain of a function at its argument, and the function type or its sort for the two binders
(`variable_iff`, `sort_iff`, `const_iff`, `app_iff`, `lam_iff`, `pi_iff`).

Two types are convertible when finitely many typed equalities connect them, each at some sort
(`Convertible`). One typed equality need not be enough: two of them compose when they are at the same
sort, and that the sort of a type is unique up to equality is not among the proved facts of lean4lean.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs

open Lean4Lean

/-- **Convertible types**: finitely many typed equalities connect them, each at some sort. -/
def Convertible (env : VEnv) (U : ℕ) (Γ : List VExpr) : VExpr → VExpr → Prop :=
  Relation.ReflTransGen fun A B => ∃ u, env.IsDefEq U Γ A B (.sort u)

variable {env : VEnv} {U : ℕ} {Γ : List VExpr}

namespace Convertible

theorem step {A B : VExpr} {u : VLevel} (equal : env.IsDefEq U Γ A B (.sort u)) : Convertible env U Γ A B :=
  .single ⟨u, equal⟩

theorem symm {A B : VExpr} (converts : Convertible env U Γ A B) : Convertible env U Γ B A := by
  induction converts with
  | refl => exact .refl
  | tail _ step back =>
    obtain ⟨u, equal⟩ := step
    exact .head ⟨u, equal.symm⟩ back

/-- Convertible types have the same terms. -/
theorem hasType {A B e : VExpr} (converts : Convertible env U Γ A B) (typed : env.HasType U Γ e A) :
    env.HasType U Γ e B := by
  induction converts with
  | refl => exact typed
  | tail _ step typed =>
    obtain ⟨_, equal⟩ := step
    exact .defeq equal typed

end Convertible

section Generation

variable (ordered : env.Ordered) (formed : OnCtx Γ (env.IsType U))
include ordered formed

/-- The level of a sort that is a type of a term has its parameters in scope. -/
theorem level_inScope {e : VExpr} {u : VLevel} (typed : env.HasType U Γ e (.sort u)) : u.WF U :=
  (VEnv.IsDefEq.isType ordered formed typed).sort_inv ordered

/-- Every type of a term is convertible with one that the former of the term gives. -/
theorem former_type {e T : VExpr} (typed : env.HasType U Γ e T) :
    ∃ A, env.HasTypeStrong U Γ e A false ∧ Convertible env U Γ A T := by
  have strong := (VEnv.IsDefEq.strong ordered formed typed).hasType'.1
  clear typed
  generalize same : true = last at strong
  induction strong with cases same
  | base given => exact ⟨_, given, .refl⟩
  | defeq _ equal _ _ _ _ _ ih =>
    obtain ⟨A, given, converts⟩ := ih formed rfl
    exact ⟨A, given, converts.tail ⟨_, equal.defeq⟩⟩

theorem variable_iff {i : ℕ} {T : VExpr} :
    env.HasType U Γ (.bvar i) T ↔ ∃ A, Lookup Γ i A ∧ Convertible env U Γ A T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | bvar declared => exact ⟨A, declared, converts⟩
  · rintro ⟨A, declared, converts⟩
    exact converts.hasType (.bvar declared)

theorem sort_iff {u : VLevel} {T : VExpr} :
    env.HasType U Γ (.sort u) T ↔ u.WF U ∧ Convertible env U Γ (.sort (.succ u)) T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | sort' inScope inScope' equal =>
      exact ⟨inScope, .head ⟨_, .sortDF (l := .succ u) (l' := .succ _) inScope inScope'
        (VLevel.succ_congr equal)⟩ converts⟩
  · rintro ⟨inScope, converts⟩
    exact converts.hasType (.sort inScope)

theorem const_iff {c : Name} {ls : List VLevel} {T : VExpr} :
    env.HasType U Γ (.const c ls) T ↔ ∃ ci, env.constants c = some ci ∧ (∀ l ∈ ls, l.WF U) ∧
      ls.length = ci.uvars ∧ Convertible env U Γ (ci.type.instL ls) T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | const declared inScope length => exact ⟨_, declared, inScope, length, converts⟩
  · rintro ⟨ci, declared, inScope, length, converts⟩
    exact converts.hasType (.const declared inScope length)

theorem app_iff {f x T : VExpr} :
    env.HasType U Γ (.app f x) T ↔ ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ x A ∧
      Convertible env U Γ (B.inst x) T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | app _ _ _ _ _ function argument => exact ⟨_, _, function.hasType, argument.hasType, converts⟩
  · rintro ⟨A, B, function, argument, converts⟩
    exact converts.hasType (.app function argument)

theorem lam_iff {A b T : VExpr} :
    env.HasType U Γ (.lam A b) T ↔ ∃ u B, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) b B ∧
      Convertible env U Γ (.forallE A B) T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | lam _ _ domain _ body => exact ⟨_, _, domain.hasType, body.hasType, converts⟩
  · rintro ⟨u, B, domain, body, converts⟩
    exact converts.hasType (.lam domain body)

theorem pi_iff {A b T : VExpr} :
    env.HasType U Γ (.forallE A b) T ↔ ∃ u v, env.HasType U Γ A (.sort u) ∧
      env.HasType U (A :: Γ) b (.sort v) ∧ Convertible env U Γ (.sort (.imax u v)) T := by
  constructor
  · intro typed
    obtain ⟨A, given, converts⟩ := former_type ordered formed typed
    cases given with
    | forallE _ _ domain body => exact ⟨_, _, domain.hasType, body.hasType, converts⟩
  · rintro ⟨u, v, domain, body, converts⟩
    exact converts.hasType (.forallE domain body)

end Generation

/-! ## Scope -/

/-- **A term is in scope** when its variables are among `size` and its levels are over `U` parameters. -/
def InScope (U size : ℕ) (e : VExpr) : Prop := e.ClosedN size ∧ e.LevelWF U

theorem context_levels : ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U) → OnCtx Γ fun _ A => A.LevelWF U
  | [], _ => trivial
  | _ :: _, ⟨formed, _, typed⟩ => ⟨context_levels formed, (typed.levelWF (context_levels formed)).1⟩

/-- A term that has a type is in scope. -/
theorem inScope_of_typed (ordered : env.Ordered) (formed : OnCtx Γ (env.IsType U)) {e A : VExpr}
    (typed : env.HasType U Γ e A) : InScope U Γ.length e :=
  ⟨VEnv.IsDefEq.closedN ordered typed (VEnv.CtxWF.closed ordered formed), (typed.levelWF (context_levels formed)).1⟩

/-! ## The declarations of a context -/

/-- The type that a context declares for a variable, moved into the whole context. -/
def declared? : List VExpr → ℕ → Option VExpr
  | [], _ => none
  | A :: _, 0 => some A.lift
  | _ :: Γ, i + 1 => (declared? Γ i).map VExpr.lift

theorem lookup_iff : ∀ {Γ : List VExpr} {i : ℕ} {A : VExpr}, Lookup Γ i A ↔ declared? Γ i = some A
  | [], _, _ => ⟨nofun, nofun⟩
  | _ :: _, 0, _ => ⟨fun | .zero => rfl, fun same => Option.some.inj same ▸ .zero⟩
  | _ :: _, _ + 1, _ => by
    simp only [declared?, Option.map_eq_some_iff]
    exact ⟨fun | .succ found => ⟨_, lookup_iff.mp found, rfl⟩,
      fun ⟨_, found, same⟩ => same ▸ .succ (lookup_iff.mpr found)⟩

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
