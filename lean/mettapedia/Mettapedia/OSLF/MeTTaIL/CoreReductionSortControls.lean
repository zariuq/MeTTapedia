module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.MeTTaIL.Upstream.Lambda
public meta import Mettapedia.OSLF.MeTTaIL.Upstream.Lambda
import Mettapedia.OSLF.MeTTaIL.ReferenceMatching
import all Batteries.Data.Except

/-!
# Controls: the core reads the principal sort inference

The core reduction takes the sorts of a rule's variables from the principal sort inference of the core's reading of
the rule (`CoreReduction.reduceRule`, `CoreReduction.coreRow`), and binds each metavariable at the binders the
inference's descent reads around its binding site (`CoreReduction.bindingAt`).

* **Every position counts.** `Reveal`, `Show(s) ~> s` with `s : Side`, rewrites a coin into a side: the sort
  inference reads `s` at `Side` on the left and at `Coin` on the right and refuses it (`reveal_inferred`), and the
  core refuses it for that reason. `Execute` binds `t` only at a query, and the right side `At(t)` gives its sort: the
  core binds the query output there.
* **A metavariable standing for an abstraction.** In `(App (Lam fn) arg) ~> (eval fn arg)` the core reads `fn` in
  eta-long form, `(Lam ^x.fn)`: a metavariable of sort `Term` that depends on one `Term`. Read in the authored
  notation, the position of `fn` is the abstraction slot, of sort `Term → Term` (`beta_authored`); read eta-long, as
  module elaboration reads it (`CoreReduction.etaLongLanguage`), `fn` is at `Term` (`beta_etaLong`). With the authored
  sort declared, the core refuses the rule: its reading puts `fn` at `Term`.
* **A reference to a binder by its name.** In `PiNu(^x0.PiOut(x0, z)) ~> PiNil`, `x0` names the binder. The core
  reads it as the binder, so `z` is the only metavariable; the authored notation gives the sort inference a variable
  `x0` (`drop_authored`), and its names bound, as module elaboration binds them (`CoreReduction.bindNamesLanguage`),
  it gives `z` alone (`drop_bound`). Declared, `x0` stays a declaration of the core's context, with no occurrence.
* **A quantified parameter.** The sort inference keeps the parameter `x` of `forAll L x (next(x, w))` local to the
  premise (`witnessed_inferred`); the core binds it at the element sort of `L`, with no dependencies. Bound under a
  binder `y`, `L`'s elements depend on `y`, and so does `x`: a step of `x` is a step under `y`, and a query that
  reads `x` outside `y` is refused as out of scope.
* **A site the descent does not read.** Below an undeclared constructor `Out` the sort inference reads nothing, and a
  declared `z` keeps its declaration (`fire_inferred`); the core finds no binders around the only site of `z` and
  refuses it.

The statements about the core are checked by evaluation (`#guard`), the core reduction recursing on the size of
patterns.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReductionSortControls

open Syntax CoreReduction
open Mettapedia.GSLT.LanguageDef.EquationSortInference (SortInferenceError)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext)

/-- A constructor printed as its label followed by its parameters. -/
def constructor (label category : String) (params : List TermParam) : GrammarRule :=
  { label, category, params,
    syntaxPattern := .terminal label :: params.map fun
      | .simple name _ | .abstractionNamed _ name _ | .multiAbstractionNamed _ name _ => .nonTerminal name }

/-- A language of sorts, constructors and rewrites. -/
def language (name : String) (sorts : List String) (terms : List GrammarRule) (rewrites : List RewriteRule) :
    LanguageDef.Source :=
  { name, types := sorts.map fun sort => { name := sort }, terms, equations := [], rewrites }

/-- The core context and dependencies of a rule, or why it has none. -/
def coreOf (language : LanguageDef.Source) (rule : RewriteRule) :
    Except Failure (List (String × TypeExpr) × Option (List (String × List TypeExpr))) :=
  (reduceRewrite (canonicalGrammar language) rule).map fun core =>
    (core.typeContext, core.bindings.map (·.dependencies))

/-! ## Every position counts -/

def side : TypeExpr := .base "Side"
def coin : TypeExpr := .base "Coin"

/-- `Show(s) ~> s`, a coin rewritten into a side. -/
def reveal : RewriteRule :=
  { name := "Reveal", typeContext := [("s", side)], premises := [], left := .apply "Show" [.fvar "s"],
    right := .fvar "s" }

def coins : LanguageDef.Source :=
  language "Coins" ["Side", "Coin"]
    [constructor "H" "Side" [], constructor "T" "Side" [], constructor "Toss" "Coin" [],
      constructor "Show" "Coin" [.simple "s" side]] [reveal]

/-- **`s` stands at two sorts**: `Side` on the left, `Coin` on the right. -/
theorem reveal_inferred : inferRuleTypeContext coins [] reveal = .error (.illSorted "s" side coin) := by
  decide +kernel

-- The core refuses `Reveal` for the inference's reason.
#guard coreOf coins reveal matches .error (.unsorted "Reveal" (.illSorted "s" (.base "Side") (.base "Coin")))

def state : TypeExpr := .base "State"
def firing : TypeExpr := .base "Firing"

/-- `if prepared(s, f, t), permitted(s, f) then (Request s f) ~> (At t)`. -/
def execute : RewriteRule :=
  { name := "Execute", typeContext := [],
    premises := [.relationQuery "prepared" [.fvar "s", .fvar "f", .fvar "t"],
      .relationQuery "permitted" [.fvar "s", .fvar "f"]],
    left := .apply "Request" [.fvar "s", .fvar "f"], right := .apply "At" [.fvar "t"] }

def transitions : LanguageDef.Source :=
  language "Transitions" ["State", "Firing", "Proc"]
    [constructor "Request" "Proc" [.simple "state" state, .simple "firing" firing],
      constructor "At" "Proc" [.simple "state" state]] [execute]

-- `t`, bound by the query, has the sort its right-side position gives.
#guard coreOf transitions execute matches
  .ok ([("s", .base "State"), ("f", .base "Firing"), ("t", .base "State")], some [("s", []), ("f", []), ("t", [])])

/-! ## A metavariable standing for an abstraction -/

def term : TypeExpr := .base "Term"

/-- Upstream's `Beta`, `(App (Lam fn) arg) ~> (eval fn arg)`. -/
def beta : RewriteRule := (Upstream.Lambda.language.rewrites[0]?).getD reveal

#guard beta.name == "Beta"

/-- **The authored notation puts `fn` in the abstraction slot**, at `Term → Term`. -/
theorem beta_authored :
    inferRuleTypeContext Upstream.Lambda.language [] beta = .ok [("fn", .arrow term term), ("arg", term)] := by
  decide +kernel

/-- **Read eta-long, the inference reads `fn` as the core does**, at `Term`: `(Lam ^.fn)`, and the application the
substitution `[arg/#0]fn`. -/
theorem beta_etaLong :
    inferRuleTypeContext Upstream.Lambda.language []
        (explicitSubstRule (etaLongRule Upstream.Lambda.language beta)) = .ok [("fn", term), ("arg", term)] := by
  decide +kernel

-- The core reads `fn` under the slot's binder, at `Term`, depending on one `Term`.
#guard coreOf Upstream.Lambda.language beta matches
  .ok ([("fn", .base "Term"), ("arg", .base "Term")], some [("fn", [.base "Term"]), ("arg", [])])

-- Declared at the authored sort, `fn` stands in the core's reading at another one.
#guard coreOf Upstream.Lambda.language { beta with typeContext := [("fn", .arrow term term), ("arg", term)] } matches
  .error (.unsorted "Beta" (.illSorted "fn" (.arrow (.base "Term") (.base "Term")) (.base "Term")))

/-! ## A reference to a binder by its name -/

def proc : TypeExpr := .base "Proc"
def nameSort : TypeExpr := .base "Name"

/-- `PiNu(^x0.PiOut(x0, z)) ~> PiNil`: the output on the bound name. -/
def drop : RewriteRule :=
  { name := "Drop", typeContext := [], premises := [],
    left := .apply "PiNu" [.lambda (some "x0") (.apply "PiOut" [.fvar "x0", .fvar "z"])],
    right := .apply "PiNil" [] }

def restriction : LanguageDef.Source :=
  language "Restriction" ["Proc", "Name"]
    [constructor "PiNil" "Proc" [], constructor "PiOut" "Proc" [.simple "x" nameSort, .simple "z" nameSort],
      constructor "PiNu" "Proc" [.abstractionNamed none "body" (.arrow nameSort proc)]] [drop]

/-- **The authored notation reads the bound name as a variable.** -/
theorem drop_authored : inferRuleTypeContext restriction [] drop = .ok [("x0", nameSort), ("z", nameSort)] := by
  decide +kernel

/-- **Its names bound, the inference reads the binder as the core does**: `z` is the only variable. -/
theorem drop_bound : inferRuleTypeContext restriction [] (bindNamesRule drop) = .ok [("z", nameSort)] := by
  decide +kernel

-- The core reads `x0` as the binder: `z` is the only metavariable, under one `Name`.
#guard coreOf restriction drop matches .ok ([("z", .base "Name")], some [("z", [.base "Name"])])

-- Declared, `x0` stays in the core's context, a declaration with no occurrence.
#guard coreOf restriction { drop with typeContext := [("x0", nameSort), ("z", nameSort)] } matches
  .ok ([("x0", .base "Name"), ("z", .base "Name")], some [("x0", []), ("z", [.base "Name"])])

/-! ## A quantified parameter -/

def pSort : TypeExpr := .base "P"
def bagSort : TypeExpr := .collection .hashBag pSort

/-- `Check(h, L) ~> Done(h)` when `next(x, w)` for every element `x` of `L`, its witness `w` declared. -/
def witnessed : RewriteRule :=
  { name := "Witnessed", typeContext := [("w", pSort)],
    premises := [.forAll "L" "x" (.relationQuery "next" [.fvar "x", .fvar "w"])],
    left := .apply "Check" [.fvar "h", .fvar "L"], right := .apply "Done" [.fvar "h"] }

def witnessing : LanguageDef.Source :=
  language "Witnessing" ["P"]
    [constructor "Check" "P" [.simple "head" pSort, .simple "items" bagSort],
      constructor "Done" "P" [.simple "head" pSort]] [witnessed]

/-- **The sort inference keeps the parameter `x` local to its premise.** -/
theorem witnessed_inferred :
    inferRuleTypeContext witnessing [] witnessed = .ok [("w", pSort), ("h", pSort), ("L", bagSort)] := by
  decide +kernel

-- The core binds `x` at the element sort of `L`, with no dependencies.
#guard coreOf witnessing witnessed matches
  .ok ([("w", .base "P"), ("h", .base "P"), ("L", .collection .hashBag (.base "P")), ("x", .base "P")],
    some [("w", []), ("h", []), ("L", []), ("x", [])])

/-- `Scope(^y.Check(h, L)) ~> Scope(^y.Done(h))` when every element `x` of `L` steps to some `x'`: `L` stands under
the binder `y`. -/
def steppedUnder : RewriteRule :=
  { name := "SteppedUnder", typeContext := [],
    premises := [.forAll "L" "x" (.congruence (.fvar "x") (.fvar "x'"))],
    left := .apply "Scope" [.lambda (some "y") (.apply "Check" [.fvar "h", .fvar "L"])],
    right := .apply "Scope" [.lambda (some "y") (.apply "Done" [.fvar "h"])] }

/-- The same, the elements read by a query instead. -/
def witnessedUnder : RewriteRule :=
  { steppedUnder with
    name := "WitnessedUnder", typeContext := [("w", pSort)],
    premises := [.forAll "L" "x" (.relationQuery "next" [.fvar "x", .fvar "w"])] }

def scoping : LanguageDef.Source :=
  language "Scoping" ["P", "Name"]
    [constructor "Check" "P" [.simple "head" pSort, .simple "items" bagSort],
      constructor "Done" "P" [.simple "head" pSort],
      constructor "Scope" "P" [.abstractionNamed none "body" (.arrow nameSort pSort)]] [steppedUnder, witnessedUnder]

-- The core binds `x` at the element sort of `L` under `L`'s binder: its step is a step under `y`.
#guard (reduceRewrite (canonicalGrammar scoping) steppedUnder).toOption.map (·.premises) ==
  some [.forAll "L" "x" (.scopedStep ⟨[.base "Name"], .base "P", .fvar "x", .fvar "x'"⟩)]

#guard coreOf scoping steppedUnder matches
  .ok ([("h", .base "P"), ("L", .collection .hashBag (.base "P")), ("x'", .base "P"), ("x", .base "P")],
    some [("h", [.base "Name"]), ("L", [.base "Name"]), ("x'", [.base "Name"]), ("x", [.base "Name"])])

-- A query reads `x` outside `y`: refused as out of scope.
#guard coreOf scoping witnessedUnder matches .error (.outOfScope "WitnessedUnder" "x" "y")

/-! ## Written telescope and capture strengthening -/

private def scopeBoth (body : Pattern) : Pattern :=
  .apply "Outer" [.lambda (some "keep") (.apply "Inner" [.lambda (some "drop") body])]

private def ignoreInner : Premise := .freshness ⟨"drop",.fvar "before"⟩

private def scopedAlias : Premise :=
  .scopedStep ⟨[nameSort],proc,.fvar "before",.fvar "after"⟩

private def strengthened (premise : Premise) : RewriteRule :=
  { name := "Strengthened", typeContext := [], premises := [ignoreInner,premise]
    left := scopeBoth (.fvar "before"), right := scopeBoth (.fvar "after") }

private def scopedCompound (argument : Nat) : RewriteRule :=
  { name := "Compound", typeContext := []
    premises := [.scopedStep ⟨[nameSort],proc,.apply "Touch" [.bvar argument],.fvar "after"⟩]
    left := .apply "Outer" [.lambda (some "keep") (.apply "Touch" [.fvar "keep"])]
    right := .apply "Outer" [.lambda (some "keep") (.fvar "after")] }

private def telescopes : LanguageDef.Source :=
  language "Telescopes" ["Proc","Name","Term"]
    [constructor "Outer" "Proc" [.abstractionNamed none "body" (.arrow nameSort proc)],
      constructor "Inner" "Proc" [.abstractionNamed none "body" (.arrow term proc)],
      constructor "Touch" "Proc" [.simple "name" nameSort],
      constructor "Render" "Proc" [.simple "name" term]] []

private def written (rule : RewriteRule) := reduceRewrite (canonicalGrammar telescopes) rule

private def inferred := strengthened (.congruence (.fvar "before") (.fvar "after"))
private def explicit := strengthened scopedAlias

#guard (written explicit).toOption.map (·.premises) == some [scopedAlias]
#guard (written explicit).toOption.map (·.bindings) == (written inferred).toOption.map (·.bindings)

-- Removing freshness keeps both dependencies. A written telescope cannot erase the inner one.
#guard written { explicit with premises := [scopedAlias] } matches
  .error (.premiseContext "Strengthened" 0 [.base "Term",.base "Name"] [.base "Name"] (.base "Proc") (.base "Proc"))

private def fullCapture : Premise := .scopedStep ⟨[term,nameSort],proc,.fvar "before",.fvar "after"⟩

#guard (written { explicit with premises := [fullCapture] }).toOption.map (·.premises) == some [fullCapture]

#guard written { explicit with
    premises := [.scopedStep ⟨[nameSort,term],proc,.fvar "before",.fvar "after"⟩] } matches
  .error (.premiseContext "Strengthened" 0 [.base "Term",.base "Name"] [.base "Name",.base "Term"]
    (.base "Proc") (.base "Proc"))

private def matchesStrengthened (subject : Pattern) : Bool :=
  (written explicit).toOption.any fun rule => !(ReferenceStep.matchRule rule subject.eraseBinderMetadata).isEmpty

-- The admitted capture keeps the outer use and rejects a use of the omitted inner binder.
#guard matchesStrengthened (scopeBoth (.apply "Touch" [.bvar 1]))
#guard !matchesStrengthened (scopeBoth (.apply "Render" [.bvar 0]))

-- A compound endpoint uses the declared binder sort and gives the output its lexical dependency.
#guard coreOf telescopes (scopedCompound 0) matches
  .ok ([("after",.base "Proc")],some [("after",[.base "Name"])])
#guard coreOf telescopes (scopedCompound 1) matches .error (.illTypedPremise "Compound" 0)

-- A common enclosing name survives. Two distinct names for the inner slot do not pick a binder.
private def disagreeingScopes : Pattern :=
  .lambda (some "keep") (.apply "Pair"
    [.lambda (some "left") (.apply "Touch" [.fvar "left"]),
      .lambda (some "right") (.apply "Touch" [.fvar "right"])])

#guard premiseSourceNames (.apply "Touch" [.bvar 0]) 2 disagreeingScopes == [none,some "keep"]

/-! ## A site the descent does not read -/

/-- `Wrap(Out(z)) ~> Wrap(Out(z))`, with `Out` undeclared. -/
def fire : RewriteRule :=
  { name := "Fire", typeContext := [("z", nameSort)], premises := [],
    left := .apply "Wrap" [.apply "Out" [.fvar "z"]], right := .apply "Wrap" [.apply "Out" [.fvar "z"]] }

def wrapping : LanguageDef.Source :=
  language "Wrapping" ["Proc", "Name"] [constructor "Wrap" "Proc" [.simple "p" proc]] [fire]

/-- **Below an undeclared constructor the sort inference reads nothing**, and `z` keeps its declaration. -/
theorem fire_inferred : inferRuleTypeContext wrapping [] fire = .ok [("z", nameSort)] := by
  decide +kernel

-- The core finds no binders around the only site of `z`.
#guard coreOf wrapping fire matches .error (.untyped "Fire" "z")

end Mettapedia.OSLF.MeTTaIL.CoreReductionSortControls
