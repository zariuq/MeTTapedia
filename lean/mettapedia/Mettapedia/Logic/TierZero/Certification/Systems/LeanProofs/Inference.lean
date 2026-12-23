module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Runtimes
public import Mettapedia.Languages.Lean.Spec.Infer

/-!
# The verified type inference is a runtime of the definition

`Spec.infer` finds at most one type for a term, and it compares types as they are written. The types that it finds for
the terms of lean4lean (`Infers`) are the judgment of a type theory in which a type equals only itself (`inferring`).
**This theory satisfies the six clauses** (`inferring_satisfies`): asking the definition's questions, with operations
that compare types as they are written, finds the same types as the algorithm (`answer_infers`), at most one for each
term (`Infers.unique`).

The algorithm reads an environment of the specification. When lean4lean's environment is a reading of it
(`Spec.EnvSim`), the theory is within that of lean4lean, so its operations correspond to those of the host. That
the types it finds are types of Lean (`Infers.hasType`) then follows from the clauses, with nothing said about the
algorithm beyond them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean
open Lean4Lean
open ProofLanguage

/-! ## What the inference finds -/

variable {E : Spec.Env} {U : ℕ} {safety : Lean.DefinitionSafety}

/-- A greater depth finds the same type. -/
theorem infer_succ : ∀ {fuel : ℕ} {Γ : List Spec.LocalDecl} {e A : Spec.Expr},
    Spec.infer false E U safety fuel Γ e = some A → Spec.infer false E U safety (fuel + 1) Γ e = some A
  | 0, _, _, _, found => by cases found
  | _ + 1, _, .bvar _, _, found | _ + 1, _, .sort _, _, found | _ + 1, _, .const _ _, _, found => by
    simpa only [Spec.infer] using found
  | _ + 1, _, .letE _ _ _, _, found | _ + 1, _, .proj _ _ _, _, found => by simp [Spec.infer] at found
  | _ + 1, _, .lit (.natVal _), _, found | _ + 1, _, .lit (.strVal _), _, found => by
    simp only [Spec.infer] at found
    split at found <;> simp at found
  | fuel + 1, Γ, .app f a, C, found => by
    simp only [Spec.infer] at found
    split at found
    next A B function =>
      split at found
      next argument => simpa [Spec.infer, infer_succ function, infer_succ argument] using found
      next => cases found
    next => cases found
  | fuel + 1, Γ, .lam A b, C, found => by
    simp only [Spec.infer] at found
    split at found
    next u domain =>
      obtain ⟨B, body, same⟩ := Option.map_eq_some_iff.mp found
      simpa [Spec.infer, infer_succ domain, infer_succ body] using same
    next => cases found
  | fuel + 1, Γ, .forallE A b, C, found => by
    simp only [Spec.infer] at found
    split at found
    next u v domain body => simpa [Spec.infer, infer_succ domain, infer_succ body] using found
    next => cases found

theorem infer_deeper {fuel more : ℕ} (deeper : fuel ≤ more) {Γ : List Spec.LocalDecl} {e A : Spec.Expr}
    (found : Spec.infer false E U safety fuel Γ e = some A) : Spec.infer false E U safety more Γ e = some A := by
  induction deeper with
  | refl => exact found
  | step _ ih => exact infer_succ ih

variable (E U safety) in
/-- **The inference finds the type `A`** for the term `e` in the context `Γ`, at some depth. -/
def Infers (Γ : List VExpr) (e A : VExpr) : Prop :=
  ∃ fuel, Spec.infer false E U safety fuel (Spec.ctxOfV Γ) (Spec.ofV e) = some (Spec.ofV A)

/-- **The inference finds at most one type.** -/
theorem Infers.unique {Γ : List VExpr} {e A B : VExpr} (first : Infers E U safety Γ e A)
    (second : Infers E U safety Γ e B) : A = B := by
  obtain ⟨m, first⟩ := first
  obtain ⟨n, second⟩ := second
  have same := (infer_deeper (Nat.le_max_left m n) first).symm.trans (infer_deeper (Nat.le_max_right m n) second)
  exact Spec.ofV_injective (Option.some.inj same)

/-! ## Terms of the core -/

theorem forallE_core {A B : Spec.Expr} {C : VExpr} (same : .forallE A B = Spec.ofV C) :
    ∃ domain family, C = .forallE domain family ∧ A = Spec.ofV domain ∧ B = Spec.ofV family := by
  cases C <;> cases same
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem sort_core {u : VLevel} {C : VExpr} (same : .sort u = Spec.ofV C) : C = .sort u := by
  cases C <;> cases same
  rfl

theorem localTy?_ctxOfV : ∀ (Γ : List VExpr) (i : ℕ),
    Spec.localTy? (Spec.ctxOfV Γ) i = (declared? Γ i).map Spec.ofV
  | [], _ => rfl
  | A :: _, 0 => congrArg some (Spec.ofV_lift A).symm
  | _ :: Γ, i + 1 => by
    change (Spec.localTy? (Spec.ctxOfV Γ) i).map Spec.Expr.lift = ((declared? Γ i).map VExpr.lift).map Spec.ofV
    rw [localTy?_ctxOfV Γ i, Option.map_map, Option.map_map]
    exact congrArg (Option.map · _) (funext fun A => (Spec.ofV_lift A).symm)

section Core

variable (core : ∀ c declared, E.lookup c = some declared → Spec.constAllowed safety declared →
  ∃ type, Spec.toV declared.type = some type)
include core

/-- Where the types of the constants belong to the core, the inference stays in it: a term with a type is in scope, and
its type belongs to the core, over the same levels. -/
theorem infer_core : ∀ (e : VExpr) {Γ : List VExpr} {fuel : ℕ} {T : Spec.Expr},
    OnCtx Γ (fun _ A => A.LevelWF U) →
    Spec.infer false E U safety fuel (Spec.ctxOfV Γ) (Spec.ofV e) = some T →
    ∃ A, T = Spec.ofV A ∧ InScope U Γ.length e ∧ A.LevelWF U
  | _, _, 0, _, _, found => by cases found
  | .bvar i, Γ, _ + 1, T, levels, found => by
    simp only [Spec.ofV, Spec.infer, localTy?_ctxOfV, Option.map_eq_some_iff] at found
    obtain ⟨A, declared, rfl⟩ := found
    have lookup := lookup_iff.mpr declared
    exact ⟨A, rfl, ⟨lookup.lt, trivial⟩, levels.lookup lookup fun inScope => VExpr.levelWF_liftN.mpr inScope⟩
  | .sort u, _, _ + 1, _, _, found => by
    simp only [Spec.ofV, Spec.infer, Option.ite_none_right_eq_some, Option.some.injEq] at found
    obtain ⟨inScope, rfl⟩ := found
    exact ⟨.sort (.succ u), rfl, ⟨trivial, inScope⟩, inScope⟩
  | .const c us, _, _ + 1, _, _, found => by
    simp only [Spec.ofV, Spec.infer] at found
    split at found
    next declared lookup =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
      obtain ⟨⟨allowed, _, inScope, _⟩, rfl⟩ := found
      obtain ⟨type, read⟩ := core c declared lookup allowed
      exact ⟨type.instL us, by rw [Spec.eq_ofV_of_toV read, Spec.ofV_instL], ⟨trivial, inScope⟩,
        VExpr.LevelWF.instL inScope⟩
    next => cases found
  | .app f x, _, _ + 1, _, levels, found => by
    simp only [Spec.ofV, Spec.infer] at found
    split at found
    next function =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
      obtain ⟨argument, rfl⟩ := found
      obtain ⟨_, same, scope, inScope⟩ := infer_core f levels function
      obtain ⟨A, B, rfl, rfl, rfl⟩ := forallE_core same
      obtain ⟨_, _, scope', inScope'⟩ := infer_core x levels argument
      exact ⟨B.inst x, (Spec.ofV_inst x B 0).symm, ⟨⟨scope.1, scope'.1⟩, scope.2, scope'.2⟩,
        VExpr.LevelWF.inst inScope.2 scope'.2⟩
    next => cases found
  | .lam A b, Γ, _ + 1, _, levels, found => by
    simp only [Spec.ofV, Spec.infer] at found
    split at found
    next domain =>
      obtain ⟨_, body, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨_, _, scope, _⟩ := infer_core A levels domain
      obtain ⟨B, rfl, scope', inScope'⟩ := infer_core b (Γ := A :: Γ) ⟨levels, scope.2⟩ body
      exact ⟨.forallE A B, rfl, ⟨⟨scope.1, scope'.1⟩, scope.2, scope'.2⟩, scope.2, inScope'⟩
    next => cases found
  | .forallE A b, Γ, _ + 1, _, levels, found => by
    simp only [Spec.ofV, Spec.infer] at found
    split at found
    next u v domain body =>
      cases found
      obtain ⟨_, same, scope, inScope⟩ := infer_core A levels domain
      obtain ⟨_, same', scope', inScope'⟩ := infer_core b (Γ := A :: Γ) ⟨levels, scope.2⟩ body
      cases sort_core same
      cases sort_core same'
      exact ⟨.sort (.imax u v), rfl, ⟨⟨scope.1, scope'.1⟩, scope.2, scope'.2⟩, inScope, inScope'⟩
    next => cases found

end Core

/-! ## Its type theory -/

variable (E U safety) in
/-- **The type theory of the inference.** Its constants are those that the inference may use, with a declared type over
their own parameters; its contexts are over the parameters; and a type equals only itself. -/
def inferring : TypeTheory where
  constants c := do
    let declared ← E.lookup c
    let type ← Spec.toV declared.type
    if Spec.constAllowed safety declared ∧ declared.type.LevelWF declared.uvars then
      some ⟨declared.uvars, type⟩ else none
  parameters := U
  wellFormed Γ := OnCtx Γ fun _ A => A.LevelWF U
  equalTypes _ A := {A}
  typing Γ e := {A | Infers E U safety Γ e A}

section Satisfies

variable (core : ∀ c declared, E.lookup c = some declared → Spec.constAllowed safety declared →
  ∃ type, Spec.toV declared.type = some type)
include core

/-- The formers of terms generate what the inference finds. -/
theorem inferring_generated : (inferring E U safety).Generated where
  level levels := fun ⟨_, found⟩ => by
    obtain ⟨A, same, _, inScope⟩ := infer_core core _ levels found
    cases sort_core same
    exact inScope
  extended levels := fun ⟨_, found⟩ => by
    obtain ⟨_, _, scope, _⟩ := infer_core core _ levels found
    exact ⟨levels, scope.2⟩
  bvar {Γ i C} _ := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer, localTy?_ctxOfV, Option.map_eq_some_iff] at found
        obtain ⟨A, declared, same⟩ := found
        exact ⟨A, declared, (Spec.ofV_injective same).symm⟩
    · rintro ⟨A, declared, rfl⟩
      exact ⟨1, by simp only [Spec.ofV, Spec.infer, localTy?_ctxOfV, declared, Option.map_some]⟩
  sort {Γ u C} _ := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer, Option.ite_none_right_eq_some, Option.some.injEq] at found
        exact ⟨found.1, sort_core found.2⟩
    · rintro ⟨inScope, rfl⟩
      exact ⟨1, by simp only [Spec.ofV, Spec.infer, show u.WF U from inScope, ite_true]⟩
  const {Γ c us C} _ := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer] at found
        split at found
        next declared lookup =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
          obtain ⟨⟨allowed, levels, inScope, length⟩, same⟩ := found
          obtain ⟨type, read⟩ := core c declared lookup allowed
          rw [Spec.eq_ofV_of_toV read, ← Spec.ofV_instL] at same
          exact ⟨⟨declared.uvars, type⟩, by simp [inferring, lookup, read, allowed, levels], inScope, length,
            (Spec.ofV_injective same).symm⟩
        next => cases found
    · rintro ⟨constant, found, inScope, length, rfl⟩
      simp only [inferring, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at found
      obtain ⟨declared, lookup, type, read, ⟨allowed, levels⟩, rfl⟩ := found
      refine ⟨1, ?_⟩
      simp only [Spec.ofV, Spec.infer, lookup]
      rw [ite_eq_left ⟨allowed, levels, inScope, length⟩, Spec.eq_ofV_of_toV read, Spec.ofV_instL]
  app {Γ f x C} levels := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer] at found
        split at found
        next function =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at found
          obtain ⟨argument, same⟩ := found
          obtain ⟨_, core', _, _⟩ := infer_core core f levels function
          obtain ⟨A, B, rfl, rfl, rfl⟩ := forallE_core core'
          exact ⟨A, B, ⟨fuel, function⟩, ⟨fuel, argument⟩,
            (Spec.ofV_injective ((Spec.ofV_inst x B 0).trans same)).symm⟩
        next => cases found
    · rintro ⟨A, B, ⟨m, function⟩, ⟨n, argument⟩, rfl⟩
      refine ⟨max m n + 1, ?_⟩
      simp only [Spec.ofV, Spec.infer, infer_deeper (Nat.le_max_left m n) function,
        infer_deeper (Nat.le_max_right m n) argument, ite_true]
      exact congrArg some (Spec.ofV_inst x B 0).symm
  lam {Γ A b C} levels := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer] at found
        split at found
        next u domain =>
          obtain ⟨_, body, same⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨_, _, scope, _⟩ := infer_core core A levels domain
          obtain ⟨B, rfl, _, _⟩ := infer_core core b (Γ := A :: Γ) ⟨levels, scope.2⟩ body
          exact ⟨u, B, ⟨fuel, domain⟩, ⟨fuel, body⟩, (Spec.ofV_injective (v := .forallE A B) same).symm⟩
        next => cases found
    · rintro ⟨u, B, ⟨m, domain⟩, ⟨n, body⟩, rfl⟩
      refine ⟨max m n + 1, ?_⟩
      have domain := infer_deeper (Nat.le_max_left m n) domain
      have body := infer_deeper (Nat.le_max_right m n) body
      simp only [Spec.ofV] at domain ⊢
      simp only [Spec.infer, domain]
      exact Option.map_eq_some_iff.mpr ⟨_, body, rfl⟩
  forallE {Γ A b C} levels := by
    constructor
    · rintro ⟨_ | fuel, found⟩
      · cases found
      · simp only [Spec.ofV, Spec.infer] at found
        split at found
        next u v domain body =>
          exact ⟨u, v, ⟨fuel, domain⟩, ⟨fuel, body⟩, sort_core (Option.some.inj found)⟩
        next => cases found
    · rintro ⟨u, v, ⟨m, domain⟩, ⟨n, body⟩, rfl⟩
      refine ⟨max m n + 1, ?_⟩
      have domain := infer_deeper (Nat.le_max_left m n) domain
      have body : Spec.infer false E U safety (max m n) (.cdecl (Spec.ofV A) :: Spec.ctxOfV Γ) (Spec.ofV b) =
        some (.sort v) := infer_deeper (Nat.le_max_right m n) body
      simp only [Spec.ofV] at domain ⊢
      simp only [Spec.infer, domain, body]

/-- **The inference satisfies the definition.** -/
theorem inferring_satisfies : Satisfies (inferring E U safety).model definition :=
  (inferring_generated core).model_satisfies

/-- **The answers compute what the inference finds.** At the operations that compare types as they are written, what a
run leaves for a closed term gives the types that the inference finds for it. -/
theorem answer_infers {names : List String} {e : VExpr} {answer : Pattern} (run : Run names (ask e) answer)
    (A : VExpr) : A ∈ (value (inferring E U safety).model answer).types [] ↔ Infers E U safety [] e A := by
  have same := value_of_steps (inferring_satisfies (U := U) core) (leftCommutes _) run.steps []
  unfold value
  rw [← same]
  refine (mem_typesOf_model (inferring E U safety) (Γ := []) trivial e A).trans ⟨And.right, fun found => ⟨?_, found⟩⟩
  obtain ⟨_, _, scope, _⟩ := infer_core core e (Γ := []) trivial found.choose_spec
  exact scope

end Satisfies

/-! ## Its types are types of Lean -/

section Sound

variable {env : VEnv} {eqs : Spec.Equation → Prop} (reads : Spec.EnvSim E eqs safety env)
include reads

/-- The types of the constants that the inference may use belong to the core. -/
theorem core_of_reading (c : Name) (declared : Spec.ConstInfo) (lookup : E.lookup c = some declared)
    (allowed : Spec.constAllowed safety declared) : ∃ type, Spec.toV declared.type = some type := by
  obtain ⟨type, read, _⟩ := reads.const_sim lookup allowed
  exact ⟨type, read⟩

/-- The theory of the inference is within that of lean4lean's environment, when this is a reading of the environment
of the inference. -/
theorem inferring_within : (inferring E U safety).Within (theory env U) where
  parameters := rfl
  constants c constant found := by
    simp only [inferring, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at found
    obtain ⟨declared, lookup, type, read, ⟨allowed, _⟩, rfl⟩ := found
    obtain ⟨type', read', declares⟩ := reads.const_sim lookup allowed
    cases read.symm.trans read'
    exact declares
  wellFormed _ formed := context_levels formed
  equalTypes _ _ A := by
    rintro _ rfl
    exact .refl

/-- **The types that the inference finds are types of Lean**, by the definition: its operations satisfy the clauses and
correspond to those of the host. -/
theorem Infers.hasType (ordered : env.Ordered) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) {e A : VExpr}
    (found : Infers E U safety Γ e A) : env.HasType U Γ e A := by
  have core := core_of_reading reads
  refine (inferring_within reads).sound ordered (inferring_satisfies core) formed
    ((mem_typesOf_model (inferring E U safety) (context_levels formed) e A).mpr ⟨?_, found⟩)
  obtain ⟨_, _, scope, _⟩ := infer_core core e (context_levels formed) found.choose_spec
  exact scope

end Sound

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs
