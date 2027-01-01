module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead

/-!
# Choosing variable contexts of an authored presentation

An entry may admit more than one assignment of sorts. Each choice fills
only the undeclared variables, in order of first use. Binding declarations
are then read at those very sorts. No unique sort inference is required.
The result is a presentation with its contexts and binder declarations.
Term formation and the validity of particular steps remain separate.

Every successful choice leaves the same ordered equations and rewrites,
including their premise lists and binder names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open SchemaSortInference (Schema)
open ScopedEquationExecution (orientedRule)

abbrev Context := List (String × TypeExpr)

structure Contexts where
  equations : List Context
  rewrites : List Context

abbrev Body := String × List Premise × Pattern × Pattern

def equationBody (e : Equation) : Body := (e.name,e.premises,e.left,e.right)
def ruleBody (r : RewriteRule) : Body := (r.name,r.premises,r.left,r.right)

def missing (s : Schema) : List String :=
  s.variables.filter (fun x => !(s.typeContext.map Prod.fst).contains x)

def accepts (l : LanguageDef.Source) (s : Schema) (extra : Context) : Bool :=
  decide (s.typeContext.map Prod.fst).Nodup &&
  extra.map Prod.fst == missing s &&
  (s.typeContext ++ extra).all (fun p => p.2.baseNames.all (l.typeNames.contains ·))

theorem accepts_iff (l : LanguageDef.Source) (s : Schema) (extra : Context) :
    accepts l s extra ↔ ((s.typeContext.map Prod.fst).Nodup ∧ extra.map Prod.fst = missing s) ∧
      ∀ p ∈ s.typeContext ++ extra, ∀ b ∈ p.2.baseNames, b ∈ l.typeNames := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem]

/-- At fixed types the core reads the actual binding occurrences.
Its canonical capture form is allowed only after the same structural
checks used for an explicit declaration. -/
def declaration (dir : CoreReduction.Direction) (g : LanguageDef.Source) (r : RewriteRule) : Except String (Option RuleBindingSpec) := do
  if CheckedBindingRead.alreadySpecified r then
    unless CheckedBindingRead.valid g r r.bindings do
      throw s!"invalid binding declaration in {r.name}"
    return r.bindings
  let core ← (CoreReduction.coreAt g
    ⟨r.name,r.typeContext,r.premises,r.left,r.right,dir⟩ r.typeContext).mapError reprStr
  let checked := RewriteRule.mk r.name core.typeContext core.premises core.left core.right
    (some core.bindings)
  unless CheckedBindingRead.valid g checked checked.bindings do
    throw s!"invalid binding occurrences in {r.name}"
  unless r.bindings.all (fun spec => spec == core.bindings) do
    throw s!"inconsistent binding occurrences in {r.name}"
  let d := CoreReduction.sourceDeclaration r checked
  unless CheckedBindingRead.valid g r d do throw s!"unavailable binding argument in {r.name}"
  return d

def select (dir : CoreReduction.Direction) (g : LanguageDef.Source) (r : RewriteRule) (extra : Context) :
    Except String (Context × Option RuleBindingSpec) := do
  unless accepts g (.ofRule r) extra do throw s!"incorrect variable assignment in {r.name}"
  let ctx := r.typeContext ++ extra
  return (ctx,← declaration dir g {r with typeContext := ctx})

/-- The contexts and schemas must have equal length. -/
def annotate {A : Type} (choose : A → Context → Except String (Context × Option RuleBindingSpec))
    (update : A → Context → Option RuleBindingSpec → A) : List A → List Context → Except String (List A)
  | [], [] => return []
  | a :: xs, extra :: rest => do
    let (ctx,bs) ← choose a extra
    return update a ctx bs :: (← annotate choose update xs rest)
  | _, _ => throw "different numbers of schemas and variable assignments"

theorem annotate_ordered {A : Type} {choose : A → Context → Except String (Context × Option RuleBindingSpec)}
    {update : A → Context → Option RuleBindingSpec → A} (observe : A → Body)
    (keep : ∀ a ctx b, observe (update a ctx b) = observe a)
    {xs ys cs} (ok : annotate choose update xs cs = .ok ys) :
    ys.map observe = xs.map observe := by
  induction xs generalizing cs ys with
  | nil => cases cs <;> cases ok; rfl
  | cons a xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [annotate] at ok
      cases h : choose a c with
      | error msg => rw [h] at ok; contradiction
      | ok pair =>
        obtain ⟨ctx,b⟩ := pair
        rw [h] at ok
        cases q : annotate choose update xs cs with
        | error msg => rw [q] at ok; contradiction
        | ok rest =>
          rw [q] at ok
          obtain rfl := Except.ok.inj ok
          simp [keep,ih q]

def checkWithContexts (l : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (c : Contexts) : Except String LanguageDef.Source := do
  let g := CoreReduction.canonicalGrammar l
  let es ← annotate (fun e => select .equation g (orientedRule e .forward))
    (fun e ctx b => {e with typeContext := ctx, bindings := b}) l.equations c.equations
  let rs ← annotate (select .rewrite g)
    (fun r ctx b => {r with typeContext := ctx, bindings := b}) l.rewrites c.rewrites
  let result := {l with equations := es, rewrites := rs}
  unless LogicExtension.LogicProgram.AdmissibleFor (signatures.map .relation) result do
    throw "the relation environment does not match this presentation"
  return result

theorem checkWithContexts_ordered {l signatures c result}
    (checked : checkWithContexts l signatures c = .ok result) :
    result.name = l.name ∧ result.types = l.types ∧ result.terms = l.terms ∧
    result.equations.map equationBody = l.equations.map equationBody ∧
    result.rewrites.map ruleBody = l.rewrites.map ruleBody := by
  unfold checkWithContexts at checked
  let g := CoreReduction.canonicalGrammar l
  cases h : annotate (fun e => select .equation g (orientedRule e .forward))
      (fun e ctx b => {e with typeContext := ctx, bindings := b}) l.equations c.equations with
  | error msg => simp [g] at h; simp [h,bind,Except.bind] at checked
  | ok es =>
    cases q : annotate (select .rewrite g) (fun r ctx b => {r with typeContext := ctx, bindings := b})
        l.rewrites c.rewrites with
    | error msg => simp [g] at h q; simp [h,q,bind,Except.bind] at checked
    | ok rs =>
      have a := annotate_ordered equationBody (by intros; rfl) h
      have b := annotate_ordered ruleBody (by intros; rfl) q
      simp only [g] at h q
      simp only [h,q,bind,Except.bind,pure,Except.pure] at checked
      split at checked
      · obtain rfl := Except.ok.inj checked
        exact ⟨rfl,rfl,rfl,a,b⟩
      · contradiction

end Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts
