module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.OSLF.MeTTaIL.ClosedCaptures
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepDeclaredAgreement
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CertificateEquations

/-!
# Megalodon's two eta equations, as their module is read

`MegalodonConversion.module` states `fun x => f x = f` and `Fun a => f [a] = f`, each with the condition that the new
variable is not free in `f`. A term has no names, so the reader turns the condition into a declaration: `f` depends on no
binder. Here the language is taken from the module, as read (`named`) and with its binders' display names erased
(`canonical`), and what it says is proved of both.

* **The equations are these two** (`named_equations`, `canonical_equations`).
* **They hold of every function** (`eta_holds`, `typeEta_holds`): `f` may be closed, and it may use the variables around
  the abstraction.
* **They hold of nothing else**: an instance from left to right is an abstraction over a function that does not use the
  new variable (`eta_instances`, `typeEta_instances`). So `fun x => x x` is not a variable (`self_application_apart`),
  nor is `Fun a => a [a]` (`type_self_application_apart`), and no chain of equations in any context makes them one: a
  model of both equations tells them apart.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.Languages.Megalodon.EtaEquations

section
#module_file "../../../../../metta/gslt/examples/evaluation/MegalodonConversion.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero liftBVars_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule applyEquationAt mem_applyEquationAt_iff)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.OSLF.NativeTypes.GeneratedLogic (eval_fill_congr)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## What the module is read as -/

/-- Megalodon's conversion, as its module is read. -/
def named : LanguageDef := module_language_view% MegalodonConversion.language.toOption

/-- Its canonical presentation: binder display names erased, and with them the conditions that name a binder. -/
def canonical : LanguageDef := module_language_view% (some named.eraseBinderMetadata)

/-- `fun x => function x`, over a type. -/
def expansion (domain function : Pattern) (display : Option String) : Pattern :=
  .apply "Lam" [domain, .lambda display (.apply "App" [function, .bvar 0])]

/-- `Fun a => function [a]`. -/
def typeExpansion (function : Pattern) (display : Option String) : Pattern :=
  .apply "TypeLam" [.lambda display (.apply "TypeApp" [function, .bvar 0])]

/-- **`fun x => f x = f`**: `f` depends on no binder. -/
def eta (display : Option String) (premises : List Premise) : Equation :=
  { name := "Eta@0", typeContext := [("domain", .base "Tp"), ("f", .base "Tm")], premises
    left := expansion (.fvar "domain") (.fvar "f") display
    right := .fvar "f"
    bindings := some { dependencies := [("domain", []), ("f", [])]
                       occurrences := [⟨"domain", .left, [0], []⟩, ⟨"f", .left, [1, 0, 0], []⟩, ⟨"f", .right, [], []⟩] } }

/-- **`Fun a => f [a] = f`**: `f` depends on no binder. -/
def typeEta (display : Option String) (premises : List Premise) : Equation :=
  { name := "TypeEta@0", typeContext := [("f", .base "Tm")], premises
    left := typeExpansion (.fvar "f") display
    right := .fvar "f"
    bindings := some { dependencies := [("f", [])]
                       occurrences := [⟨"f", .left, [0, 0, 0], []⟩, ⟨"f", .right, [], []⟩] } }

/-- **The module is read as these two equations**, with the names of their binders and the conditions on them. -/
theorem named_equations : named.equations =
    [eta (some "x") [.freshness ⟨"x", .fvar "f"⟩], typeEta (some "a") [.freshness ⟨"a", .fvar "f"⟩]] := by
  decide +kernel

theorem canonical_equations : canonical.equations = [eta none [], typeEta none []] := by decide +kernel

/-! ## The instances of each equation -/

/-- The declaration an equation is read through, from one side to the other. -/
abbrev declaration (equation : Equation) (orientation : Orientation) : RuleBindingSpec :=
  (orientedRule equation orientation).bindings.getD { dependencies := [] }

theorem declaration_eq {equation : Equation} {orientation : Orientation} {spec : RuleBindingSpec}
    (bound : (orientedRule equation orientation).bindings = some spec) : spec = declaration equation orientation := by
  rw [declaration, bound]
  rfl

/-- **What an expanded function matches**: an abstraction of a function that does not use the new variable, applied to
that variable. -/
theorem matches_expanded_iff {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : ℕ} {path : List ℕ}
    {assignment found : Assignment} {head : String} {display : Option String} {met : Pattern}
    (dependencies : dependencies? spec "f" = some [])
    (arguments : arguments? rule spec "f" .left (path ++ [0] ++ [0]) = some []) (unbound : lookup assignment "f" = none) :
    found ∈ matchAtWith literalBodyComparison rule spec ambient .left path depth assignment
        (.lambda display (.apply head [.fvar "f", .bvar 0])) met ↔
      ∃ (binder : Option String) (function : Pattern), function.isWellScopedAt ambient = true ∧
        met = .lambda binder (.apply head [liftBVars 0 (depth + 1) function, .bvar 0]) ∧
        found = ("f", ⟨[], ambient, function⟩) :: assignment := by
  simp only [mem_matchAtWith_lambda, mem_matchAtWith_apply, mem_matchArgsAtWith_cons, mem_matchArgsAtWith_nil,
    mem_matchAtWith_bvar]
  constructor
  · rintro ⟨binder, inner, rfl, targets, rfl, function, rest, middle, rfl, captured, argument, rest', after, rfl,
      ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨body, inScope, rfl, rfl⟩ := (captures_closed_iff dependencies arguments unbound).mp captured
    exact ⟨binder, body, inScope, rfl, rfl⟩
  · rintro ⟨binder, function, inScope, rfl, rfl⟩
    exact ⟨binder, _, rfl, _, rfl, _, _, _, rfl,
      (captures_closed_iff dependencies arguments unbound).mpr ⟨function, inScope, rfl, rfl⟩, _, _, _, rfl, ⟨rfl, rfl⟩,
      rfl, rfl⟩

/-- A right side that is the metavariable `f` is its value. -/
theorem produces_function {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : ℕ} {assignment : Assignment}
    {function : Pattern} (right : rule.right = .fvar "f") (arguments : arguments? rule spec "f" .right [] = some [])
    (inScope : function.isWellScopedAt ambient = true) :
    reduct? rule spec ambient (("f", ⟨[], ambient, function⟩) :: assignment) = some function := by
  rw [reduct?, instantiateAt?, right, instantiateWith?,
    show lookup (("f", (⟨[], ambient, function⟩ : ContextualValue)) :: assignment) "f" = some ⟨[], ambient, function⟩ by
      simp [lookup, List.find?], arguments]
  simp [placed_closed inScope, liftBVars_zero]

/-- A function in scope is in scope below a new variable. -/
theorem lifted_inScope {ambient : ℕ} {function : Pattern} (inScope : function.isWellScopedAt ambient = true) :
    (liftBVars 0 1 function).isWellScopedAt (ambient + 1) = true := by
  simpa using liftBVars_isWellScopedAt (ambient := ambient) (cutoff := 0) (shift := 1) (by simpa using inScope)

/-- A right side that expands `f` holds its value, lifted past the new variable. -/
theorem produces_expanded {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : ℕ} {path : List ℕ}
    {assignment : Assignment} {head : String} {display : Option String} {function : Pattern}
    (found : lookup assignment "f" = some ⟨[], ambient, function⟩)
    (arguments : arguments? rule spec "f" .right (path ++ [0] ++ [0]) = some [])
    (inScope : function.isWellScopedAt ambient = true) :
    instantiateWith? Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar rule spec ambient .right path depth assignment
        (.lambda display (.apply head [.fvar "f", .bvar 0])) =
      some (.lambda display (.apply head [liftBVars 0 (depth + 1) function, .bvar 0])) := by
  simp only [instantiateWith?, instantiateArgsWith?, found, arguments, placed_closed inScope, Option.bind_eq_bind,
    Option.bind_some]

theorem eta_matches_iff {display : Option String} {premises : List Premise} {ambient : ℕ} {source : Pattern}
    {found : Assignment} :
    found ∈ matchRuleAt (orientedRule (eta display premises) .forward) (declaration (eta display premises) .forward)
        ambient source ↔
      ∃ (domain function : Pattern) (binder : Option String), domain.isWellScopedAt ambient = true ∧
        function.isWellScopedAt ambient = true ∧ source = expansion domain (liftBVars 0 1 function) binder ∧
        found = [("f", ⟨[], ambient, function⟩), ("domain", ⟨[], ambient, domain⟩)] := by
  have left : (orientedRule (eta display premises) .forward).left =
      .apply "Lam" [.fvar "domain", .lambda display (.apply "App" [.fvar "f", .bvar 0])] := rfl
  simp only [matchRuleAt, matchRuleWithAt, left, mem_matchAtWith_apply, mem_matchArgsAtWith_cons,
    mem_matchArgsAtWith_nil, expansion]
  constructor
  · rintro ⟨targets, rfl, domain, rest, middle, rfl, domainCaptured, expanded, rest', after, rfl, functionCaptured,
      rfl, rfl⟩
    obtain ⟨body, domainScope, rfl, rfl⟩ := (captures_closed_iff rfl rfl rfl).mp domainCaptured
    obtain ⟨binder, function, functionScope, rfl, rfl⟩ := (matches_expanded_iff rfl rfl rfl).mp functionCaptured
    exact ⟨_, function, binder, domainScope, functionScope, by rw [liftBVars_zero], rfl⟩
  · rintro ⟨domain, function, binder, domainScope, functionScope, rfl, rfl⟩
    exact ⟨_, rfl, domain, _, _, rfl, (captures_closed_iff rfl rfl rfl).mpr
      ⟨domain, domainScope, (liftBVars_zero _ _).symm, rfl⟩, _, _, _, rfl,
      (matches_expanded_iff rfl rfl rfl).mpr ⟨binder, function, functionScope, rfl, rfl⟩, rfl, rfl⟩

theorem typeEta_matches_iff {display : Option String} {premises : List Premise} {ambient : ℕ} {source : Pattern}
    {found : Assignment} :
    found ∈ matchRuleAt (orientedRule (typeEta display premises) .forward)
        (declaration (typeEta display premises) .forward) ambient source ↔
      ∃ (function : Pattern) (binder : Option String), function.isWellScopedAt ambient = true ∧
        source = typeExpansion (liftBVars 0 1 function) binder ∧ found = [("f", ⟨[], ambient, function⟩)] := by
  have left : (orientedRule (typeEta display premises) .forward).left =
      .apply "TypeLam" [.lambda display (.apply "TypeApp" [.fvar "f", .bvar 0])] := rfl
  simp only [matchRuleAt, matchRuleWithAt, left, mem_matchAtWith_apply, mem_matchArgsAtWith_cons,
    mem_matchArgsAtWith_nil, typeExpansion]
  constructor
  · rintro ⟨targets, rfl, expanded, rest, after, rfl, functionCaptured, rfl, rfl⟩
    obtain ⟨binder, function, functionScope, rfl, rfl⟩ := (matches_expanded_iff rfl rfl rfl).mp functionCaptured
    exact ⟨function, binder, functionScope, rfl, rfl⟩
  · rintro ⟨function, binder, functionScope, rfl, rfl⟩
    exact ⟨_, rfl, _, _, _, rfl,
      (matches_expanded_iff rfl rfl rfl).mpr ⟨binder, function, functionScope, rfl, rfl⟩, rfl, rfl⟩

/-- **The instances of `fun x => f x = f`**, from left to right: the abstraction, over any type, of a function that does
not use the new variable. -/
theorem eta_instances {ambient : ℕ} {source target : Pattern} :
    target ∈ applyEquationAt canonical ambient (eta none []) .forward source ↔
      target.isWellScopedAt ambient = true ∧ ∃ (domain : Pattern) (binder : Option String),
        domain.isWellScopedAt ambient = true ∧ source = expansion domain (liftBVars 0 1 target) binder := by
  rw [mem_applyEquationAt_iff]
  constructor
  · rintro ⟨-, -, targetScope, spec, captured, bound, -, matched, reduct⟩
    obtain rfl := declaration_eq bound
    obtain ⟨domain, function, binder, domainScope, functionScope, rfl, rfl⟩ := eta_matches_iff.mp matched
    rw [produces_function rfl rfl functionScope, Option.some.injEq] at reduct
    subst reduct
    exact ⟨targetScope, domain, binder, domainScope, rfl⟩
  · rintro ⟨targetScope, domain, binder, domainScope, rfl⟩
    refine ⟨rfl, ?_, targetScope, _, _, rfl, by decide, eta_matches_iff.mpr
      ⟨domain, target, binder, domainScope, targetScope, rfl, rfl⟩, produces_function rfl rfl targetScope⟩
    simp [expansion, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, domainScope, lifted_inScope targetScope]

/-- **The instances of `Fun a => f [a] = f`**, from left to right. -/
theorem typeEta_instances {ambient : ℕ} {source target : Pattern} :
    target ∈ applyEquationAt canonical ambient (typeEta none []) .forward source ↔
      target.isWellScopedAt ambient = true ∧ ∃ binder : Option String,
        source = typeExpansion (liftBVars 0 1 target) binder := by
  rw [mem_applyEquationAt_iff]
  constructor
  · rintro ⟨-, -, targetScope, spec, captured, bound, -, matched, reduct⟩
    obtain rfl := declaration_eq bound
    obtain ⟨function, binder, functionScope, rfl, rfl⟩ := typeEta_matches_iff.mp matched
    rw [produces_function rfl rfl functionScope, Option.some.injEq] at reduct
    subst reduct
    exact ⟨targetScope, binder, rfl⟩
  · rintro ⟨targetScope, binder, rfl⟩
    refine ⟨rfl, ?_, targetScope, _, _, rfl, by decide, typeEta_matches_iff.mpr ⟨target, binder, targetScope, rfl, rfl⟩,
      produces_function rfl rfl targetScope⟩
    simp [typeExpansion, Pattern.isWellScopedAt, Pattern.isWellScopedListAt, lifted_inScope targetScope]

/-! ## A model of both equations -/

/-- **A model in which both equations hold**: an abstraction is whether it is constant, `Lam` and `TypeLam` negate, and an
application is its argument when its function holds, and true otherwise. -/
def model : FiniteModel Bool where
  junk := false
  lam function := function false == function true
  operation
    | "Lam", [_, body] | "TypeLam", [body] => !body
    | "App", [function, argument] | "TypeApp", [function, argument] => if function then argument else true
    | _, _ => false

/-- The value of a term at values of its free variables. -/
abbrev valueAt (free : List Bool) (term : Pattern) : Bool := eval model (stateValuation model) free term

theorem valueAt_lam (free : List Bool) (domain body : Pattern) (binder : Option String) :
    valueAt free (.apply "Lam" [domain, .lambda binder body]) =
      !(valueAt (false :: free) body == valueAt (true :: free) body) := rfl

theorem valueAt_typeLam (free : List Bool) (body : Pattern) (binder : Option String) :
    valueAt free (.apply "TypeLam" [.lambda binder body]) =
      !(valueAt (false :: free) body == valueAt (true :: free) body) := rfl

theorem valueAt_app (free : List Bool) (function argument : Pattern) :
    valueAt free (.apply "App" [function, argument]) = if valueAt free function then valueAt free argument else true :=
  rfl

theorem valueAt_typeApp (free : List Bool) (function argument : Pattern) :
    valueAt free (.apply "TypeApp" [function, argument]) =
      if valueAt free function then valueAt free argument else true := rfl

theorem valueAt_newest (free : List Bool) (bound : Bool) : valueAt (bound :: free) (.bvar 0) = bound := rfl

/-- A term lifted past a binder does not depend on its variable. -/
theorem valueAt_lifted (free : List Bool) (bound : Bool) (term : Pattern) :
    valueAt (bound :: free) (liftBVars 0 1 term) = valueAt free term := by
  rw [valueAt, eval_liftBVars (stateValuation_independent model), dropAt_zero]
  rfl

theorem valueAt_expansion (free : List Bool) (domain function : Pattern) (binder : Option String) :
    valueAt free (expansion domain (liftBVars 0 1 function) binder) = valueAt free function := by
  simp only [expansion, valueAt_lam, valueAt_app, valueAt_lifted, valueAt_newest]
  cases valueAt free function <;> rfl

theorem valueAt_typeExpansion (free : List Bool) (function : Pattern) (binder : Option String) :
    valueAt free (typeExpansion (liftBVars 0 1 function) binder) = valueAt free function := by
  simp only [typeExpansion, valueAt_typeLam, valueAt_typeApp, valueAt_lifted, valueAt_newest]
  cases valueAt free function <;> rfl

/-- `fun x => x x` is false, whatever its free variables are. -/
theorem valueAt_selfApplication (free : List Bool) (domain : Pattern) (binder : Option String) :
    valueAt free (expansion domain (.bvar 0) binder) = false := rfl

theorem valueAt_typeSelfApplication (free : List Bool) (binder : Option String) :
    valueAt free (typeExpansion (.bvar 0) binder) = false := rfl

/-- **An instance of `fun x => f x = f` keeps the value**, in both directions and in both presentations: whatever the
premises bind besides. -/
theorem eta_keeps {display : Option String} {premises : List Premise} {orientation : Orientation} {ambient : ℕ}
    {captured extra : Assignment} {source target : Pattern}
    (matched : captured ∈ matchRuleAt (orientedRule (eta display premises) orientation)
      (declaration (eta display premises) orientation) ambient source)
    (reduct : reduct? (orientedRule (eta display premises) orientation) (declaration (eta display premises) orientation)
      ambient (captured ++ extra) = some target) (free : List Bool) : valueAt free source = valueAt free target := by
  cases orientation with
  | forward =>
    obtain ⟨domain, function, binder, -, functionScope, rfl, rfl⟩ := eta_matches_iff.mp matched
    rw [List.cons_append, produces_function rfl rfl functionScope, Option.some.injEq] at reduct
    rw [← reduct]
    exact valueAt_expansion free domain function binder
  | reverse =>
    obtain ⟨function, functionScope, lifted, rfl⟩ : ∃ body : Pattern, body.isWellScopedAt ambient = true ∧
        source = liftBVars 0 0 body ∧ captured = [("f", ⟨[], ambient, body⟩)] :=
      (captures_closed_iff rfl rfl rfl).mp matched
    rw [liftBVars_zero] at lifted
    subst lifted
    rw [reduct?, instantiateAt?, show (orientedRule (eta display premises) .reverse).right =
      .apply "Lam" [.fvar "domain", .lambda display (.apply "App" [.fvar "f", .bvar 0])] from rfl, instantiateWith?]
      at reduct
    simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at reduct
    obtain ⟨_, ⟨domain, -, _, ⟨body, placed, _, rfl, rfl⟩, rfl⟩, rfl⟩ := reduct
    obtain rfl := Option.some.inj (placed.symm.trans (produces_expanded rfl rfl functionScope))
    exact (valueAt_expansion free domain source display).symm

/-- **An instance of `Fun a => f [a] = f` keeps the value**, likewise. -/
theorem typeEta_keeps {display : Option String} {premises : List Premise} {orientation : Orientation} {ambient : ℕ}
    {captured extra : Assignment} {source target : Pattern}
    (matched : captured ∈ matchRuleAt (orientedRule (typeEta display premises) orientation)
      (declaration (typeEta display premises) orientation) ambient source)
    (reduct : reduct? (orientedRule (typeEta display premises) orientation)
      (declaration (typeEta display premises) orientation) ambient (captured ++ extra) = some target)
    (free : List Bool) : valueAt free source = valueAt free target := by
  cases orientation with
  | forward =>
    obtain ⟨function, binder, functionScope, rfl, rfl⟩ := typeEta_matches_iff.mp matched
    rw [List.cons_append, produces_function rfl rfl functionScope, Option.some.injEq] at reduct
    rw [← reduct]
    exact valueAt_typeExpansion free function binder
  | reverse =>
    obtain ⟨function, functionScope, lifted, rfl⟩ : ∃ body : Pattern, body.isWellScopedAt ambient = true ∧
        source = liftBVars 0 0 body ∧ captured = [("f", ⟨[], ambient, body⟩)] :=
      (captures_closed_iff rfl rfl rfl).mp matched
    rw [liftBVars_zero] at lifted
    subst lifted
    rw [reduct?, instantiateAt?, show (orientedRule (typeEta display premises) .reverse).right =
      .apply "TypeLam" [.lambda display (.apply "TypeApp" [.fvar "f", .bvar 0])] from rfl, instantiateWith?] at reduct
    simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at reduct
    obtain ⟨_, ⟨body, placed, _, rfl, rfl⟩, rfl⟩ := reduct
    obtain rfl := Option.some.inj (placed.symm.trans (produces_expanded rfl rfl functionScope))
    exact (valueAt_typeExpansion free source display).symm

/-- **A language that states the two equations**, under any display names and conditions, and no collection. -/
structure States (language : LanguageDef) : Prop where
  equations : ∃ (display typeDisplay : Option String) (premises typePremises : List Premise),
    language.equations = [eta display premises, typeEta typeDisplay typePremises]
  bags : language.usesCollection .hashBag = false
  sets : language.usesCollection .hashSet = false
  algebras : language.hasAlgebraDeclarations = false

theorem named_states : States named where
  equations := ⟨_, _, _, _, named_equations⟩
  bags := by decide +kernel
  sets := by decide +kernel
  algebras := by decide +kernel

theorem canonical_states : States canonical where
  equations := ⟨_, _, _, _, canonical_equations⟩
  bags := by decide +kernel
  sets := by decide +kernel
  algebras := by decide +kernel

variable {relEnv : RelationEnv} {language : LanguageDef}

/-- **An instance of either equation keeps the value**, at all values of the free variables. -/
theorem instance_keeps (states : States language) {source target : Pattern}
    (authored : AuthoredEquation relEnv language source target) (free : List Bool) :
    valueAt free source = valueAt free target := by
  obtain ⟨display, typeDisplay, premises, typePremises, equations⟩ := states.equations
  have either : ∀ equation ∈ language.equations, readsRaw equation = false ∧
      (equation = eta display premises ∨ equation = typeEta typeDisplay typePremises) := by
    intro equation member
    rw [equations, List.mem_cons, List.mem_singleton] at member
    rcases member with rfl | rfl
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  have keeps : ∀ {equation : Equation} {orientation : Orientation} {ambient : ℕ} {captured extra : Assignment},
      equation ∈ language.equations →
      captured ∈ matchRuleAt (orientedRule equation orientation) (declaration equation orientation) ambient source →
      reduct? (orientedRule equation orientation) (declaration equation orientation) ambient (captured ++ extra) =
        some target → valueAt free source = valueAt free target := by
    intro equation orientation ambient captured extra member matched reduct
    rcases (either equation member).2 with rfl | rfl
    · exact eta_keeps matched reduct free
    · exact typeEta_keeps matched reduct free
  cases authored with
  | forward member read _ _ => exact absurd (readsRaw_of_readsOriented read) (by simp [(either _ member).1])
  | reverse member read _ _ => exact absurd (readsRaw_of_readsOriented read) (by simp [(either _ member).1])
  | declared member _ applied =>
    obtain ⟨-, -, -, spec, captured, bound, -, matched, reduct⟩ := (mem_applyEquationAt_iff _ _ _ _ _ _).mp applied
    obtain rfl := declaration_eq bound
    exact keeps member matched (extra := []) (by simpa using reduct)
  | premised member _ _ instance_ =>
    obtain ⟨spec, captured, final, bound, -, -, matched, -, reduct, -⟩ := instance_
    obtain rfl := declaration_eq bound
    exact keeps member matched reduct

/-- **Terms equal by the equations have equal values.** -/
theorem equivalent_keeps (states : States language) {first second : Pattern}
    (same : Equivalent relEnv language first second) (free : List Bool) : valueAt free first = valueAt free second := by
  induction same generalizing free with
  | rel _ _ step =>
    obtain ⟨context, generated⟩ := step
    refine eval_fill_congr model (stateValuation model) (fun outer => ?_) context free
    rcases generated with authored | derived
    · exact instance_keeps states authored outer
    · exact absurd derived (Mettapedia.GSLT.LanguageDef.EquationSemantics.no_derivedInstance_of_no_derived_laws
        states.bags states.sets states.algebras _ _)
  | refl => rfl
  | symm _ _ _ previous => exact (previous free).symm
  | trans _ _ _ _ _ first second => exact (first free).trans (second free)

/-! ## What the module says -/

/-- **`fun x => f x = f`**, for every function and every type: `f` may be closed, and it may use the variables around the
abstraction. -/
theorem eta_holds {ambient : ℕ} {domain function : Pattern} (binder : Option String)
    (domainScope : domain.isWellScopedAt ambient = true) (functionScope : function.isWellScopedAt ambient = true) :
    Equivalent relEnv canonical (expansion domain (liftBVars 0 1 function) binder) function :=
  .rel _ _ (.inContext .hole (.inl (.declared (equation := eta none []) (orientation := .forward) (ambient := ambient)
    (by rw [canonical_equations]; simp) rfl (eta_instances.mpr ⟨functionScope, domain, binder, domainScope, rfl⟩))))

/-- **`Fun a => f [a] = f`**, likewise. -/
theorem typeEta_holds {ambient : ℕ} {function : Pattern} (binder : Option String)
    (functionScope : function.isWellScopedAt ambient = true) :
    Equivalent relEnv canonical (typeExpansion (liftBVars 0 1 function) binder) function :=
  .rel _ _ (.inContext .hole (.inl (.declared (equation := typeEta none []) (orientation := .forward)
    (ambient := ambient) (by rw [canonical_equations]; simp) rfl (typeEta_instances.mpr ⟨functionScope, binder, rfl⟩))))

/-- **As the module is read, the condition is about free names**: the equation holds of every function in which no free
name is `x`. A term has no free names. -/
theorem named_eta_holds {ambient : ℕ} {domain function : Pattern} (binder : Option String)
    (domainScope : domain.isWellScopedAt ambient = true) (functionScope : function.isWellScopedAt ambient = true)
    (unnamed : Mettapedia.OSLF.MeTTaIL.Substitution.isFresh "x" function = true) :
    Equivalent relEnv named (expansion domain (liftBVars 0 1 function) binder) function := by
  have fresh : [("f", function), ("domain", domain)] ∈ Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv relEnv named
      [("f", function), ("domain", domain)] (.freshness ⟨"x", .fvar "f"⟩) := by
    have applied : applyBindings [("f", function), ("domain", domain)] (.fvar "f") = function := by
      simp [applyBindings]
    simp only [Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv, applied]
    change _ ∈ (if Mettapedia.OSLF.MeTTaIL.Substitution.isFresh "x" function = true then
      [[("f", function), ("domain", domain)]] else ([] : List Bindings))
    simp [unnamed]
  have produced := produces_function (rule := orientedRule (eta (some "x") [.freshness ⟨"x", .fvar "f"⟩]) .forward)
    (spec := declaration (eta (some "x") [.freshness ⟨"x", .fvar "f"⟩]) .forward)
    (assignment := [("domain", ⟨[], ambient, domain⟩)]) rfl rfl functionScope
  refine .rel _ _ (.inContext .hole (.inl (.premised (equation := eta (some "x") [.freshness ⟨"x", .fvar "f"⟩])
    (orientation := .forward) (ambient := ambient) (by rw [named_equations]; simp) rfl (by simp [eta])
    ⟨_, _, _, rfl, by decide, ?_, eta_matches_iff.mpr ⟨domain, function, binder, domainScope, functionScope, rfl, rfl⟩,
      .cons (.base rfl fresh) (.nil _), produced, functionScope⟩)))
  simp [Pattern.isWellScopedAt, Pattern.isWellScopedListAt, domainScope, lifted_inScope functionScope]

/-- A closed function: `fun x => (fun y => y) x` is `fun y => y`, over any type. -/
example : Equivalent relEnv canonical
    (expansion (.apply "Prop" []) (.apply "Lam" [.apply "Prop" [], .lambda none (.bvar 0)]) none)
    (.apply "Lam" [.apply "Prop" [], .lambda none (.bvar 0)]) :=
  eta_holds (ambient := 0) (function := .apply "Lam" [.apply "Prop" [], .lambda none (.bvar 0)]) none (by decide)
    (by decide)

/-- A variable of the surrounding context: `fun x => y x` is `y`. -/
example : Equivalent relEnv canonical (expansion (.apply "Prop" []) (.bvar 1) none) (.bvar 0) :=
  eta_holds (ambient := 1) (function := .bvar 0) none (by decide) (by decide)

/-- **`fun x => x x` is not a variable**, whatever the type of `x`, in either presentation. -/
theorem self_application_apart (states : States language) (domain : Pattern) (binder : Option String) (index : ℕ) :
    ¬ Equivalent relEnv language (expansion domain (.bvar 0) binder) (.bvar index) := by
  intro same
  have := equivalent_keeps states same (List.replicate (index + 1) true)
  rw [valueAt_selfApplication] at this
  simp [valueAt, eval, List.getD_eq_getElem?_getD] at this

/-- **`Fun a => a [a]` is not a variable.** -/
theorem type_self_application_apart (states : States language) (binder : Option String) (index : ℕ) :
    ¬ Equivalent relEnv language (typeExpansion (.bvar 0) binder) (.bvar index) := by
  intro same
  have := equivalent_keeps states same (List.replicate (index + 1) true)
  rw [valueAt_typeSelfApplication] at this
  simp [valueAt, eval, List.getD_eq_getElem?_getD] at this

/-- **`fun y => fun x => x x` is not `fun y => y`**: below a binder too, the new variable is not taken for the old one. -/
theorem closed_self_application_apart (states : States language) (outer domain : Pattern) (first second : Option String) :
    ¬ Equivalent relEnv language (.apply "Lam" [outer, .lambda first (expansion domain (.bvar 0) second)])
      (.apply "Lam" [outer, .lambda first (.bvar 0)]) := by
  intro same
  have := equivalent_keeps states same []
  simp [valueAt_lam, valueAt_selfApplication, valueAt_newest] at this

/-! ## Both readings of a language's equations agree on this one -/

theorem canonical_profile : ReferenceProfile canonical := by unfold ReferenceProfile; decide +kernel

theorem canonical_readAlike : EquationsReadAlike canonical := by unfold EquationsReadAlike; decide +kernel

/-- **The equations mean the same in both relations**, with no equation set aside. -/
theorem relations_agree {first second : Pattern} :
    Mettapedia.GSLT.LanguageDef.EquationSemantics.EquationEquiv
        (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv) canonical first second ↔
      Equivalent relEnv canonical first second :=
  equivalent_iff_readAlike canonical_profile canonical_readAlike

end Mettapedia.Languages.Megalodon.EtaEquations
