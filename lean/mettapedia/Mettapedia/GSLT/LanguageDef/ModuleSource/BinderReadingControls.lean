module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

/-!
# Controls: binder names and abstraction slots, read as the core reads them

Elaboration reads the binders of a module's rows as the core does (`ModuleSource.represent`): a binder's name used in its
body is the binder, its de Bruijn index (`CoreReduction.bindNamesLanguage`), and an abstraction slot is eta-long, a
metavariable filling it whole the body metavariable under the slot's binders (`CoreReduction.etaLongLanguage`). Read
without them (`unboundReading`), the same rows denote other step relations.

* **A binder's name is the binder.** In `Drop : (PiNu ^x0.(PiOut x0 z)) ~> (PiNil)` the first argument of `PiOut` is
  `#0`, and `z` is the rule's only metavariable (`drop_left`, `boundNames_contexts`), as the core reads the written row
  (`drop_core`). The reference step drops a restriction that outputs on its own name (`drop_bound_step`) and no other
  (`drop_free_step`). Read without bound names, `x0` is a metavariable of sort `Name` (`unbound_contexts`), which
  matches any name: that reading also drops the output on a quoted process (`unbound_drop_free_step`).
* **Lexical scoping.** A metavariable declared with the name of an enclosing binder is shadowed in the binder's body:
  in `Shadow . x0:Name |- (PiNu ^x0.(PiOut x0 z)) ~> (PiNil)` the declaration of `x0` is kept, with no occurrence, and
  the rule steps as `Drop` (`shadow_left`, `shadow_bound_step`, `shadow_free_step`). In
  `Outer : (PiOut x0 (NQuote (PiNu ^x0.(PiOut x0 z)))) ~> (PiOut x0 x0)` the outer `x0` is a metavariable and the inner
  one the binder (`outer_left`): the rule fires on a redex whose restricted process outputs on its own name
  (`outer_step`). Read without bound names, the two are one metavariable, which the binder's index cannot equal
  (`unbound_outer_step`).
* **A metavariable standing for an abstraction.** In `Beta : (App (Lam fn) arg) ~> (subst fn arg)`, `fn` fills the
  abstraction slot of `Lam`; read eta-long it is `(Lam ^.fn)`, `fn` of sort `Term` under the slot's binder, and the
  application is the substitution `[arg/#0]fn` (`beta_sides`, `etaSlots_contexts`), as the core reads the written row
  (`beta_core`). The reference step beta-reduces (`beta_step`). Read as written, `fn` stands for the abstraction itself,
  at `Term → Term` (`unbound_beta_context`), and the reduct is an application node `$eval` the language has no
  constructor for (`unbound_beta_step`).
-/


@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module BoundNames {
  Theory Restriction() {
    Types { Proc; Name; }
    Terms {
      PiNil . |- "0" : Proc;
      PiOut . x:Name, z:Name |- x "!" z : Proc;
      PiNu . ^body:[Name -> Proc] |- "nu" body : Proc;
      NQuote . p:Proc |- "@" p : Name;
    }
    Rewrites {
      Drop : (PiNu ^x0.(PiOut x0 z)) ~> (PiNil);
      Shadow . x0:Name |- (PiNu ^x0.(PiOut x0 z)) ~> (PiNil);
      Outer : (PiOut x0 (NQuote (PiNu ^x0.(PiOut x0 z)))) ~> (PiOut x0 x0);
    }
  }
  theory Restriction()
}

Module EtaSlots {
  Theory Lambda() {
    Types { Term; }
    Terms {
      Unit . |- "u" : Term;
      Lam . ^body:[Term -> Term] |- "lam" body : Term;
      App . f:Term, a:Term |- "app" f a : Term;
    }
    Rewrites {
      Beta : (App (Lam fn) arg) ~> (subst (fn) arg);
    }
  }
  theory Lambda()
}

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.BinderReadingControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CoreReduction (reduceRewrite canonicalGrammar explicitSubstLanguage)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (reducts)
open Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds (rekindLanguage)
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (writtenLanguage)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- **A module's entry theory read without its binders' reading**: its rows with explicit substitutions and literal
kinds only, their sorts inferred, as elaboration read them before reading binder names and abstraction slots. -/
def unboundReading (library : List (String × ModuleData)) (module : ModuleData) : Option LanguageDef :=
  match module.entry with
  | some (path, arguments) =>
      (applyTheory library module path arguments).toOption.bind fun applied =>
        (inferSorts (rekindLanguage (explicitSubstLanguage (flatten applied.1 applied.2)))).toOption.map Sigma.fst
  | none => none

/-- A language with one of its rules. -/
def only (language : LanguageDef) (rule : RewriteRule) : LanguageDef := { language with «rewrites» := [rule] }

/-- The core context and dependencies of a rule, or why it has none. -/
def coreOf (language : LanguageDef) (rule : RewriteRule) :
    Except Mettapedia.OSLF.MeTTaIL.CoreReduction.Failure
      (List (String × TypeExpr) × Option (List (String × List TypeExpr))) :=
  (reduceRewrite (canonicalGrammar language) rule).map fun core =>
    (core.typeContext, core.bindings.map (·.dependencies))

def procSort : TypeExpr := .base "Proc"
def nameSort : TypeExpr := .base "Name"
def termSort : TypeExpr := .base "Term"

/-! ## A binder's name is the binder -/

/-- `BoundNames`, elaborated. -/
def boundNames : LanguageDef := module_language_view% BoundNames.language.toOption

theorem boundNames_loaded : BoundNames.language.toOption = some boundNames := by decide +kernel

theorem boundNames_elaborated : elaborate BoundNames.library BoundNames.module = .ok boundNames := by
  have loaded : (elaborate BoundNames.library BoundNames.module).toOption = some boundNames := boundNames_loaded
  revert loaded
  cases elaborate BoundNames.library BoundNames.module with
  | error _ => intro loaded; cases loaded
  | ok language => intro loaded; cases loaded; rfl

/-- `BoundNames` as written. -/
def boundNamesWritten : LanguageDef :=
  module_language_view% (writtenLanguage BoundNames.library BoundNames.module)

theorem boundNamesWritten_loaded :
    writtenLanguage BoundNames.library BoundNames.module = some boundNamesWritten := by decide +kernel

/-- `BoundNames` read without bound names. -/
def boundNamesUnbound : LanguageDef := module_language_view% (unboundReading BoundNames.library BoundNames.module)

theorem boundNamesUnbound_loaded :
    unboundReading BoundNames.library BoundNames.module = some boundNamesUnbound := by decide +kernel

def drop : RewriteRule := boundNames.rewrites[0]'(by decide +kernel)
def shadow : RewriteRule := boundNames.rewrites[1]'(by decide +kernel)
def outer : RewriteRule := boundNames.rewrites[2]'(by decide +kernel)

theorem rule_names : [drop.name, shadow.name, outer.name] = ["Drop", "Shadow", "Outer"] := by decide +kernel

/-- **The binder's name in its body is the binder's index**, `#0`; the binder keeps its name. -/
theorem drop_left :
    drop.left = .apply "PiNu" [.lambda (some "x0") (.apply "PiOut" [.bvar 0, .fvar "z"])] := by decide +kernel

/-- **Positive: the elaborated contexts.** `Drop` has one metavariable, `z`; `Shadow` keeps its declaration of `x0`,
which has no occurrence; in `Outer`, `x0` is the outer metavariable. -/
theorem boundNames_contexts :
    boundNames.rewrites.map (·.typeContext) =
      [[("z", nameSort)], [("x0", nameSort), ("z", nameSort)], [("x0", nameSort), ("z", nameSort)]] := by
  decide +kernel

/-- **The core reads the written row so**: `z` its only metavariable, depending on the binder. -/
theorem drop_core :
    coreOf boundNamesWritten (boundNamesWritten.rewrites[0]'(by decide +kernel)) =
      .ok ([("z", nameSort)], some [("z", [nameSort])]) := by
  decide_cbv

/-- **Instance: the core reads the elaborated `Drop` as it stands**, at the grammar it reads, its binder names erased
(`ElaboratedRows.coreRow_elaborate`). -/
theorem drop_core_reading :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (canonicalGrammar boundNames)
        ⟨drop.name, drop.typeContext, drop.premises, drop.left, drop.right⟩).left = drop.left.eraseBinderMetadata ∧
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (canonicalGrammar boundNames)
        ⟨drop.name, drop.typeContext, drop.premises, drop.left, drop.right⟩).right = drop.right.eraseBinderMetadata :=
  ElaboratedRows.coreRow_elaborate boundNames_elaborated (List.getElem_mem _)

/-- A restriction outputting on its own name. -/
def boundRedex : Pattern :=
  .apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 0, .apply "NQuote" [.apply "PiNil" []]])]

/-- A restriction outputting on a quoted process. -/
def freeRedex : Pattern :=
  .apply "PiNu" [.lambda none (.apply "PiOut" [.apply "NQuote" [.apply "PiNil" []],
    .apply "NQuote" [.apply "PiNil" []]])]

/-- **Positive: the step drops a restriction outputting on its own name.** -/
theorem drop_bound_step : reducts (only boundNames drop) 3 boundRedex = [.apply "PiNil" []] := by decide_cbv

/-- **Positive: and no other.** -/
theorem drop_free_step : reducts (only boundNames drop) 3 freeRedex = [] := by decide_cbv

/-- **Shadowing: the binder binds its name in its body**, whatever the context declares. -/
theorem shadow_left : shadow.left = drop.left := by decide +kernel

theorem shadow_bound_step : reducts (only boundNames shadow) 3 boundRedex = [.apply "PiNil" []] := by decide_cbv

theorem shadow_free_step : reducts (only boundNames shadow) 3 freeRedex = [] := by decide_cbv

/-- **Lexical scoping**: the outer `x0` is a metavariable, the inner one the binder. -/
theorem outer_left :
    outer.left = .apply "PiOut" [.fvar "x0", .apply "NQuote" [.apply "PiNu"
      [.lambda (some "x0") (.apply "PiOut" [.bvar 0, .fvar "z"])]]] := by decide +kernel

/-- A name outputting a restriction that outputs on its own name. -/
def outerRedex : Pattern :=
  .apply "PiOut" [.apply "NQuote" [.apply "PiNil" []], .apply "NQuote" [boundRedex]]

theorem outer_step :
    reducts (only boundNames outer) 3 outerRedex =
      [.apply "PiOut" [.apply "NQuote" [.apply "PiNil" []], .apply "NQuote" [.apply "PiNil" []]]] := by
  decide_cbv

/-! ### Read without bound names -/

/-- **Negative: read without bound names, `x0` is a metavariable of sort `Name`** in every rule. -/
theorem unbound_contexts :
    boundNamesUnbound.rewrites.map (·.typeContext) =
      [[("x0", nameSort), ("z", nameSort)], [("x0", nameSort), ("z", nameSort)], [("x0", nameSort), ("z", nameSort)]] := by
  decide +kernel

/-- **Negative: that reading drops the output on a quoted process too**: its `x0` matches any name. -/
theorem unbound_drop_free_step :
    reducts (only boundNamesUnbound (boundNamesUnbound.rewrites[0]'(by decide +kernel))) 3 freeRedex =
      [.apply "PiNil" []] := by
  decide_cbv

/-- **Negative: that reading makes the outer and inner `x0` one metavariable**, which the binder's index cannot equal:
`Outer` does not fire. -/
theorem unbound_outer_step :
    reducts (only boundNamesUnbound (boundNamesUnbound.rewrites[2]'(by decide +kernel))) 3 outerRedex = [] := by
  decide_cbv

/-! ## A metavariable standing for an abstraction -/

/-- `EtaSlots`, elaborated. -/
def etaSlots : LanguageDef := module_language_view% EtaSlots.language.toOption

theorem etaSlots_loaded : EtaSlots.language.toOption = some etaSlots := by decide +kernel

theorem etaSlots_elaborated : elaborate EtaSlots.library EtaSlots.module = .ok etaSlots := by
  have loaded : (elaborate EtaSlots.library EtaSlots.module).toOption = some etaSlots := etaSlots_loaded
  revert loaded
  cases elaborate EtaSlots.library EtaSlots.module with
  | error _ => intro loaded; cases loaded
  | ok language => intro loaded; cases loaded; rfl

/-- `EtaSlots` as written. -/
def etaSlotsWritten : LanguageDef := module_language_view% (writtenLanguage EtaSlots.library EtaSlots.module)

theorem etaSlotsWritten_loaded : writtenLanguage EtaSlots.library EtaSlots.module = some etaSlotsWritten := by
  decide +kernel

/-- `EtaSlots` read without its abstraction slots. -/
def etaSlotsUnbound : LanguageDef := module_language_view% (unboundReading EtaSlots.library EtaSlots.module)

theorem etaSlotsUnbound_loaded : unboundReading EtaSlots.library EtaSlots.module = some etaSlotsUnbound := by
  decide +kernel

def beta : RewriteRule := etaSlots.rewrites[0]'(by decide +kernel)

/-- **`fn` is the body under the slot's binder, and its application the substitution `[arg/#0]fn`.** -/
theorem beta_sides :
    beta.left = .apply "App" [.apply "Lam" [.lambda none (.fvar "fn")], .fvar "arg"] ∧
      beta.right = .subst (.fvar "fn") (.fvar "arg") := by
  decide +kernel

/-- **Positive: `fn` at `Term`.** -/
theorem etaSlots_contexts : etaSlots.rewrites.map (·.typeContext) = [[("fn", termSort), ("arg", termSort)]] := by
  decide +kernel

/-- **The core reads the written row so**: `fn` at `Term`, depending on one `Term`. -/
theorem beta_core :
    coreOf etaSlotsWritten (etaSlotsWritten.rewrites[0]'(by decide +kernel)) =
      .ok ([("fn", termSort), ("arg", termSort)], some [("fn", [termSort]), ("arg", [])]) := by
  decide_cbv

/-- **Instance: the core reads the elaborated `Beta` as it stands**, at the grammar it reads, its binder names erased
(`ElaboratedRows.coreRow_elaborate`): no application of an abstraction is left for it to normalize. -/
theorem beta_core_reading :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (canonicalGrammar etaSlots)
        ⟨beta.name, beta.typeContext, beta.premises, beta.left, beta.right⟩).left = beta.left.eraseBinderMetadata ∧
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow (canonicalGrammar etaSlots)
        ⟨beta.name, beta.typeContext, beta.premises, beta.left, beta.right⟩).right = beta.right.eraseBinderMetadata :=
  ElaboratedRows.coreRow_elaborate etaSlots_elaborated (List.getElem_mem _)

/-- `(App (Lam ^.(App #0 #0)) Unit)`. -/
def betaRedex : Pattern :=
  .apply "App" [.apply "Lam" [.lambda none (.apply "App" [.bvar 0, .bvar 0])], .apply "Unit" []]

/-- **Positive: the step beta-reduces.** -/
theorem beta_step : reducts etaSlots 3 betaRedex = [.apply "App" [.apply "Unit" [], .apply "Unit" []]] := by
  decide_cbv

/-- **Negative: read as written, `fn` stands for the abstraction itself**, at `Term → Term`. -/
theorem unbound_beta_context :
    etaSlotsUnbound.rewrites.map (·.typeContext) = [[("fn", .arrow termSort termSort), ("arg", termSort)]] := by
  decide +kernel

/-- **Negative: and its reduct is an application node, not a term of the language.** -/
theorem unbound_beta_step :
    reducts etaSlotsUnbound 3 betaRedex =
      [.apply Pattern.evalHead [.lambda none (.apply "App" [.bvar 0, .bvar 0]), .apply "Unit" []]] := by
  decide_cbv

#print axioms boundNames_loaded
#print axioms drop_left
#print axioms boundNames_contexts
#print axioms drop_core
#print axioms drop_bound_step
#print axioms drop_free_step
#print axioms shadow_left
#print axioms shadow_bound_step
#print axioms shadow_free_step
#print axioms outer_left
#print axioms outer_step
#print axioms unbound_contexts
#print axioms unbound_drop_free_step
#print axioms unbound_outer_step
#print axioms etaSlots_loaded
#print axioms beta_sides
#print axioms etaSlots_contexts
#print axioms beta_core
#print axioms beta_core_reading
#print axioms drop_core_reading
#print axioms boundNames_elaborated
#print axioms etaSlots_elaborated
#print axioms beta_step
#print axioms unbound_beta_context
#print axioms unbound_beta_step

end Mettapedia.GSLT.LanguageDef.ModuleSource.BinderReadingControls
