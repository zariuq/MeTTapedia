module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Telescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

/-! # Combining proofs from Lean's logic and conversion definitions

An application can start with a derivation on the extended logic page
and continue with computed comparisons, or switch in the other direction
at any argument or type change. All contributions share one environment.
The conclusion has witnesses both on the page and in its translation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open ProofLanguage

namespace Context
variable (c : Context) (eqs : Mettapedia.Languages.Lean.Spec.Equation → Prop)

def OnPage (x y T : Expr) :=
  derives c.guard c.env eqs c.levels c.safety source
    ⟨c.locals.length, hyps c.locals, x ≡ y : T⟩

def Translated (x y T : Expr) :=
  answers c.guard c.env eqs c.levels c.safety source
    ⟨c.locals.length, hyps c.locals, x ≡ y : T⟩

def Contribution (x y T : Expr) :=
  c.Evidence x y T ∨ c.OnPage eqs x y T ∨ c.Translated eqs x y T

variable {c eqs} {x y T A : Expr} {xs ys : List Expr}

theorem Contribution.typed (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (part : c.Contribution eqs x y T) : c.judgment eqs x y T := by
  rcases part with found | written | computed
  · exact found.sound closed enabled
  · exact (derivable_iff closed c.locals x y T).mp written
  · exact (transform_iff closed c.locals x y T).mp computed

/-- The two lists can use different but convertible witnesses. Their
common result type always follows the substitutions on the left. -/
theorem assembled_on_page (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (fn : c.Contribution eqs x y A)
    (args : ApplicationSpine (c.Contribution eqs) A xs ys T) :
    c.OnPage eqs (x.appN xs) (y.appN ys) T ∧ c.Translated eqs (x.appN xs) (y.appN ys) T := by
  have chain : ApplicationSpine (c.judgment eqs) A xs ys T :=
    args.map fun h => h.typed closed enabled
  have root := chain.apply (fn.typed closed enabled)
  exact ⟨(derivable_iff closed c.locals _ _ _).mpr root,
    (transform_iff closed c.locals _ _ _).mpr root⟩

/-- Any successful schedule of the comparison definition gives an
answer of the translated logic, even without choosing a search order for it. -/
theorem run_on_page (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    {budget depth : Nat} {p : Pattern}
    (steps : Relation.ReflTransGen (Rewrites definition) query p)
    (found : T ∈ (eval (c.layer budget depth).model (stateValuation (c.layer budget depth).model)
      [Value.term x,Value.term y] p).types) :
    c.OnPage eqs x y T ∧ c.Translated eqs x y T := by
  have typed := c.every_run closed enabled steps found
  exact ⟨(derivable_iff closed c.locals _ _ _).mpr typed,
    (transform_iff closed c.locals _ _ _).mpr typed⟩

end Context

/-- Revised eliminations keep their permissions throughout the comparison.
Only the resulting equality is projected to the less restrictive logic. -/
theorem Permissions.translated {t : Revision.Theory} {policy : AxiomPolicy}
    {U : Nat} {s : Lean.DefinitionSafety} {Γ : List LocalDecl} {x y A : Expr} {p : Pattern}
    (history : Revision.History policy t)
    (steps : Relation.ReflTransGen (Rewrites definition) query p)
    (found : A ∈ (eval (operations t U s Γ).model (stateValuation (operations t U s Γ).model)
      [Value.term x,Value.term y] p).types) :
    answers t.guard t.visible t.equations U s source ⟨Γ.length,hyps Γ,x ≡ y : A⟩ :=
  (transform_iff history.valid.hidden Γ x y A).mpr
    (history.typed (licensed t U s Γ steps found))

section Controls
variable {pg : ProjGuardPolicy} {U : Nat} {s : Lean.DefinitionSafety}

/-- The extended page supplies the local definition. Conversion supplies
the argument Prop, giving a function Prop → Prop. Replacing the let by
an application would leave the body without the binder's known value.
This holds for both environments of `Refusals`, with the sort of the
declared type written or `hidden` behind a definition. -/
theorem let_and_application (hidden : Bool) :
    let c : Context := ⟨Refusals.env hidden,pg,[],U,s,[]⟩
    let a := Expr.sort (.succ (.succ .zero))
    let v := Expr.sort (.succ .zero)
    let e := Expr.letE a v Refusals.body
    let app := Expr.app (.lam a Refusals.body) v
    let prop := Expr.sort .zero
    c.Translated (Refusals.eqs hidden) (.app e prop) (.app e prop) (.forallE prop prop) ∧
      ∀ B, ¬ c.Contribution (Refusals.eqs hidden) app app B := by
  intro c a v e app prop
  let T := Expr.forallE v (.forallE (.bvar 0) (.bvar 1))
  have rules : ∀ df ∈ c.rules, Refusals.eqs hidden df := by simp [c]
  have head : c.Contribution (Refusals.eqs hidden) e e T := .inr (.inl Refusals.let_typed)
  constructor
  · have check : c.accepts 0 4 prop prop v := (c.accepts_iff ..).mpr rfl
    have arg : c.Contribution (Refusals.eqs hidden) prop prop v := .inl (.answer check)
    have args : ApplicationSpine (c.Contribution (Refusals.eqs hidden)) T [prop] [prop] (.forallE prop prop) :=
      .arg arg .nil
    exact (Context.assembled_on_page (Refusals.env_closed hidden) rules head args).2
  · intro B bad
    exact Refusals.no_application (pg := pg) (U := U) (safety := s) B
      ((derivable_iff (Refusals.env_closed hidden) [] app app B).mpr
        (bad.typed (Refusals.env_closed hidden) rules))

/-- An axiom named Nat cannot underwrite a numeral. This excludes every
comparison partner and every search budget for the given environment. -/
theorem axiom_nat (n : Nat) (other T : Expr) :
    let c : Context := ⟨natEnv,pg,[],U,s,[]⟩
    ¬ c.Contribution (fun _ => False) (.lit (.natVal n)) other T := by
  intro c part
  have closed : EnvClosed natEnv (fun _ => False) :=
    envClosed_empty.extend (ci := natAxiomInfo) trivial (by intro v h; cases h)
  have h := part.typed closed (by simp [c])
  exact Refusals.no_literal_for_axiom (pg := pg) (U := U) (safety := s) n T
    ((derivable_iff closed [] _ _ T).mpr (TypedDefEq.trans h (.symm h)))

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
