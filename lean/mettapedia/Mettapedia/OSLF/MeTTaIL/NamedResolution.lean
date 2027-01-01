module

public import Mettapedia.OSLF.MeTTaIL.RuleBinding
public import Mettapedia.OSLF.MeTTaIL.BinderPositions
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference
public import Mettapedia.GSLT.LanguageDef.TypedScopedStepPremise
public import Mettapedia.Data.List.MapFixed

/-!
# Resolving authored binders

A `LanguageDef.Source` is written the way people read rules, in our `languageDef!` notation and in
upstream MeTTaIL's `language!` notation:

- a constructor whose only parameter is a collection is applied to it, `(PPar {S, ...rest})`;
- binders carry names, `^x.P`, and bodies may mention them;
- `x # M` for a binder `x` says that `M` does not use `x`;
- a premise `S ~> T` whose `S` sits under binders is a step under those binders;
- a metavariable may stand for a whole abstraction, `(Lam fn)`, and `(eval fn a)` applies it.

`present` reads the named presentation with bare collections for bare declarations,
retained applications for wrapped declarations, eta-long abstractions
(`(Lam fn)` is `(Lam ^x.fn)` with `fn` depending on `x`, to the depth of the slot's whole curried
type, and `(eval fn a)` is `(eval ^x.fn a)`), simultaneous binder spellings `^[x, y].p` in curried
slots as `^x.^y.p`, application chains one binder at a time (`(eval (eval ^x.^y.B a) b)` is
`(eval ^x.(eval ^y.B b) a)`, two substitutions), bound-name references as indices, binding declarations
whose dependencies and occurrence arguments are computed from the names, and scoped premises. Freshness of a bound name
becomes a dependency exclusion; freshness of a free name stays a premise. The result is
checked by the core predicate; anything else is reported, never guessed.

Binder names decide occurrence arguments: swapping two binders around a body, as in
`(PNew ^x.(PNew ^y.P)) = (PNew ^y.(PNew ^x.P))`, gives the body the swapped arguments, not
the identity. A binder without a name, as an explicit substitution opens, binds by position.

An application of an abstraction is the substitution it denotes, in the locally nameless
representation (`applicationSubst?`, `applicationOf`): name resolution reads applications through
it, and `explicitSubst` writes every application of a language so (`explicitSubstLanguage`), as
module elaboration does. So does it read binders: a binder's name used in its body is the binder's index (`bindNames`,
lexical: the innermost binder of the name, whatever the context declares), and an abstraction slot is eta-long
(`etaLong`); name resolution is these, then explicit substitution (`resolve`), and module
elaboration writes its rows with bound names and eta-long slots (`bindNamesLanguage`, `etaLongLanguage`).

**Sorts.** The reduction infers no sort of its own. The sorts of a rule's variables are those the
principal sort inference (`SchemaSortInference.inferRuleTypeContext`, and for an equation
`inferEquationTypeContext`) gives the core's reading of the rule (`coreRow`): its sides and premises
eta-long, beta-normal, unwrapped and with bound names resolved. A metavariable's dependencies are the
binders the inference's descent reads around its binding site (`bindingAt`,
`EquationSortInference.occurrenceAt?`). So:

- `reduceRule_typeContext`: a core's context is the inferred context of the core's reading, followed
  by entries for names the inference does not sort: it keeps a quantified parameter local to its
  premise, and the core binds the parameter at the element sort of its collection;
- `reduceRule_unsorted_iff`: the core refuses a rule for its sorts exactly when the inference refuses
  its reading, and every other refusal is one of scope (`coreAt_error`);
- `reduceRule_principal`: the context of a core rewrite is principal for the core's reading.

**Declarations.** A declaration already written entirely by indices can
be admitted on its explicit occurrence arguments. Where the source names
binders, the reader computes the arguments from their lexical scopes before
checking any supplied declaration. Local freshness restricts those
dependencies. A conflicting declaration is refused (`misdeclared`).
`present` checks the named declarations before projection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Syntax

/-- A premise with the binder display names of its patterns erased. -/
def Premise.eraseBinderMetadata : Premise → Premise
  | .freshness condition => .freshness { condition with term := condition.term.eraseBinderMetadata }
  | .congruence source target => .congruence source.eraseBinderMetadata target.eraseBinderMetadata
  | .scopedStep step =>
      .scopedStep { step with source := step.source.eraseBinderMetadata, target := step.target.eraseBinderMetadata }
  | .relationQuery relation arguments => .relationQuery relation (arguments.map Pattern.eraseBinderMetadata)
  | .forAll collection parameter body => .forAll collection parameter body.eraseBinderMetadata

/-- A rule with the binder display names of its patterns erased. -/
def RewriteRule.eraseBinderMetadata (rule : RewriteRule) : RewriteRule :=
  { rule with
    premises := rule.premises.map Premise.eraseBinderMetadata
    left := rule.left.eraseBinderMetadata
    right := rule.right.eraseBinderMetadata }

end Mettapedia.OSLF.MeTTaIL.Syntax

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax RuleBinding
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (SortInferenceError rootSorts occurrenceAt?)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (inferRuleTypeContext inferEquationTypeContext)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)

/-! ## Patterns -/

/-- Bare declarations whose only parameter is a collection. -/
def bareLabels (language : LanguageDef.Source) : List (String × CollType) :=
  language.terms.filterMap fun rule =>
    match rule.bareParams with
    | [.simple _ (.collection kind _)] => some (rule.label, kind)
    | _ => none

mutual
  /-- Bare collections for bare-collection constructors, everywhere in a pattern. A collection
  written as the constructor's argument takes the collection kind the constructor declares: a
  literal `{…}` is read at the kind of the parameter it fills. It recurses structurally, so it
  evaluates by `decide` and `rfl` on concrete patterns. -/
  def unwrap (bare : List (String × CollType)) : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label arguments =>
        let inner := unwrapList bare arguments
        match bare.lookup label with
        | some declared =>
          match inner with
          | [.collection _ elements rest] => .collection declared elements rest
          | _ => .apply label inner
        | none => .apply label inner
    | .lambda binder body => .lambda binder (unwrap bare body)
    | .multiLambda arity binders body => .multiLambda arity binders (unwrap bare body)
    | .subst body replacement => .subst (unwrap bare body) (unwrap bare replacement)
    | .collection kind elements rest => .collection kind (unwrapList bare elements) rest

  /-- `unwrap` at each pattern of a list (`unwrapList_eq_map`). -/
  def unwrapList (bare : List (String × CollType)) : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => unwrap bare pattern :: unwrapList bare patterns
end

@[simp] theorem unwrapList_eq_map (bare : List (String × CollType)) :
    ∀ patterns : List Pattern, unwrapList bare patterns = patterns.map (unwrap bare)
  | [] => rfl
  | pattern :: patterns => by rw [unwrapList, unwrapList_eq_map bare patterns, List.map_cons]

/-- The binder names a binder node opens, innermost first. -/
def opened : Pattern → List (Option String)
  | .lambda binder _ => [binder]
  | .multiLambda arity binders _ =>
      if binders.length = arity then (binders.map some).reverse else List.replicate arity none
  | .subst _ _ => [none]
  | _ => []

/-- **The substitution an application denotes**, in the locally nameless representation. An explicit
abstraction `^x.b` applied to `a` is the substitution node `[a/#0]b` (`Pattern.subst`). A simultaneous abstraction
`^[x₁, …, xₙ].b` binds as `^x₁.…^xₙ.b`: applied to `a` it is the substitution of `a` for its outermost binder,
`[a/#0](^[x₂, …, xₙ].b)`, and `[a/#0]b` for a single binder. A substitution `[q/#0]f` applied to `a` is `[q/#0]s`
when `f` applied to `a`, lifted over the substitution's binder, is the substitution `s`:
`(eval (eval ^x.^y.b q) a)` is `[q/#0]([a/#0]b)`. An application of anything else denotes none. -/
def applicationSubst? : Pattern → Pattern → Option Pattern
  | .lambda _ body, argument => some (.subst body argument)
  | .multiLambda 1 _ body, argument => some (.subst body argument)
  | .multiLambda (arity + 2) binders body, argument =>
      some (.subst (.multiLambda (arity + 1) (binders.drop 1) body) argument)
  | .subst function replacement, argument =>
      (applicationSubst? function (Substitution.liftBVars 0 1 argument)).map (.subst · replacement)
  | _, _ => none

/-- **The node of an application** of `label` to `arguments`: an application `(eval f a)` that denotes a
substitution is that substitution (`applicationSubst?`); every other application is its node. -/
def applicationOf (label : String) (arguments : List Pattern) : Pattern :=
  if label == Pattern.evalHead then
    match arguments with
    | [function, argument] => (applicationSubst? function argument).getD (.apply label arguments)
    | _ => .apply label arguments
  else .apply label arguments

mutual
  /-- **A binder's name used in its body is the binder**, in the locally nameless representation: each reference to the
  name of an enclosing binder becomes that binder's de Bruijn index, the innermost binder of the name binding it, and
  every binder keeps its name. `names` are the binder names already open around the pattern, innermost first
  (`opened`); the body of a substitution sits under its unnamed binder. Scoping is lexical and reads no context: a
  metavariable declared with the name of an enclosing binder is shadowed by the binder in the binder's body. It recurses
  structurally, so it evaluates by `decide` and `rfl` on concrete patterns. -/
  def bindNames (names : List (Option String)) : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name =>
        match names.findIdx? (· == some name) with
        | some index => .bvar index
        | none => .fvar name
    | .apply label arguments => .apply label (bindNamesList names arguments)
    | .lambda binder body => .lambda binder (bindNames (binder :: names) body)
    | .multiLambda arity binders body =>
        .multiLambda arity binders (bindNames (opened (.multiLambda arity binders body) ++ names) body)
    | .subst body replacement => .subst (bindNames (none :: names) body) (bindNames names replacement)
    | .collection kind elements rest => .collection kind (bindNamesList names elements) rest
  termination_by structural pattern => pattern

  /-- `bindNames` at each pattern of a list (`bindNamesList_eq_map`). -/
  def bindNamesList (names : List (Option String)) : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => bindNames names pattern :: bindNamesList names patterns
  termination_by structural patterns => patterns
end

@[simp] theorem bindNamesList_eq_map (names : List (Option String)) :
    ∀ patterns : List Pattern, bindNamesList names patterns = patterns.map (bindNames names)
  | [] => rfl
  | pattern :: patterns => by rw [bindNamesList, bindNamesList_eq_map names patterns, List.map_cons]

/-- A metavariable occurrence with the binder names around it, innermost first. -/
structure Site where
  name : String
  site : RulePatternSite
  path : List Nat
  names : List (Option String)
  deriving Repr, DecidableEq

mutual
  /-- Every metavariable occurrence, in path order. Bound-name references are not
  metavariables. It recurses structurally, so it evaluates by `decide` and `rfl` on concrete patterns. -/
  def sites (site : RulePatternSite) (names : List (Option String)) (path : List Nat) :
      Pattern → List Site
    | .bvar _ => []
    | .fvar name => if names.contains (some name) then [] else [⟨name, site, path, names⟩]
    | .apply label [.lambda binder body, replacement] =>
        if label == Pattern.evalHead then
          sites site (binder :: names) (path ++ [0]) body ++ sites site names (path ++ [1]) replacement
        else
          sites site (binder :: names) (path ++ [0, 0]) body ++ sites site names (path ++ [1]) replacement
    | .apply _ arguments => siteList site names path 0 arguments
    | .lambda binder body => sites site (binder :: names) (path ++ [0]) body
    | .multiLambda arity binders body =>
        let inner := if binders.length = arity then (binders.map some).reverse else List.replicate arity none
        sites site (inner ++ names) (path ++ [0]) body
    | .subst body replacement =>
        sites site (none :: names) (path ++ [0]) body ++ sites site names (path ++ [1]) replacement
    | .collection _ elements rest =>
        siteList site names path 0 elements ++
          rest.toList.map fun name => ⟨name, site, path ++ [elements.length], names⟩
  termination_by structural pattern => pattern

  /-- `sites` of each pattern of a list, the `index`-th at child address `index`. -/
  def siteList (site : RulePatternSite) (names : List (Option String)) (path : List Nat) (index : Nat) :
      List Pattern → List Site
    | [] => []
    | pattern :: patterns => sites site names (path ++ [index]) pattern ++
        siteList site names path (index + 1) patterns
  termination_by structural patterns => patterns
end

/-! ## Eta-long, beta-normal abstractions -/

/-- A constructor's parameters. -/
def paramsOf (language : LanguageDef.Source) (label : String) : List TermParam :=
  ((language.terms.find? (·.label == label)).map (·.params)).getD []

/-- Two languages with one grammar declare their constructors' parameters alike. -/
theorem paramsOf_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    paramsOf first = paramsOf second := by
  funext label
  simp [paramsOf, same]

/-- The fixed telescope a binder type declares: the domains of a curried arrow. A variable-arity
binder declares none. -/
def telescopeDepth : TypeExpr → Nat
  | .arrow (.multiBinder _) _ => 0
  | .arrow _ codomain => telescopeDepth codomain + 1
  | _ => 0

/-- The binders an argument at a parameter opens in the core: the parameter's fixed telescope. -/
def slotDepth : TermParam → Nat
  | .abstractionNamed _ _ (.base _) => 1
  | .abstractionNamed _ _ type => telescopeDepth type
  | _ => 0

/-- Named binders `^b₁.…^bₙ.body`, one at a time. -/
def nestBinders (names : List String) (body : Pattern) : Pattern :=
  names.foldr (fun name inner => .lambda (some name) inner) body

/-- Unnamed binders around a pattern. -/
def wrapBinders : Nat → Pattern → Pattern
  | 0, body => body
  | count + 1, body => .lambda none (wrapBinders count body)

mutual
  /-- **The metavariables filling abstraction slots**, each with the binders still missing above it, read in a
  position with `depth` binders of its slot still to open: the depth of the abstraction the metavariable stands for.
  Authored binders count, a simultaneous spelling `^[x, y].m` as single binders; constructor arguments are read at
  the depths of their parameters' slots (`slotDepth`), and the arguments of an application `(eval f a)` at none, as
  `etaLong` reads them. It recurses structurally, so it evaluates by `decide` and `rfl` on concrete patterns. -/
  def slotDepths (language : LanguageDef.Source) : Nat → Pattern → List (String × Nat)
    | _, .bvar _ => []
    | 0, .fvar _ => []
    | depth + 1, .fvar name => [(name, depth + 1)]
    | _, .apply label arguments =>
        if label == Pattern.evalHead then slotList language arguments
        else slotArguments language (paramsOf language label) arguments
    | depth, .lambda _ body => slotDepths language (depth - 1) body
    | depth, .multiLambda arity binders body =>
        if binders.length = arity ∧ 0 < arity ∧ arity ≤ depth then slotDepths language (depth - arity) body
        else slotDepths language 0 body
    | _, .subst body replacement => slotDepths language 0 body ++ slotDepths language 0 replacement
    | _, .collection _ elements _ => slotList language elements
  termination_by structural _ pattern => pattern

  /-- `slotDepths` at constructor arguments, each at its parameter's slot; arguments beyond the parameters at no
  slot. -/
  def slotArguments (language : LanguageDef.Source) : List TermParam → List Pattern → List (String × Nat)
    | _, [] => []
    | parameter :: parameters, argument :: arguments =>
        slotDepths language (slotDepth parameter) argument ++ slotArguments language parameters arguments
    | [], argument :: arguments => slotDepths language 0 argument ++ slotArguments language [] arguments
  termination_by structural _ arguments => arguments

  /-- `slotDepths` at each pattern of a list, at no slot. -/
  def slotList (language : LanguageDef.Source) : List Pattern → List (String × Nat)
    | [] => []
    | pattern :: patterns => slotDepths language 0 pattern ++ slotList language patterns
  termination_by structural patterns => patterns
end

mutual
  /-- **Eta-long abstractions**, read in a position with `depth` binders of its slot still to open: an argument in an
  abstraction slot opens the slot's whole telescope, so a metavariable there becomes `^x.^y.m` with `m` depending on
  the binders, authored binders count, and a simultaneous spelling `^[x, y].m` becomes `^x.^y.m`. Constructor
  arguments are read at the depths of their parameters' slots (`slotDepth`), a collection literal filling a
  collection parameter at the parameter's kind. An application `(eval m a)` of a metavariable `m` that stands for an
  abstraction of depth `n` (`expanded`, from `slotDepths`) applies `m` under `n` binders. It recurses structurally,
  so it evaluates by `decide` and `rfl` on concrete patterns. -/
  def etaLong (language : LanguageDef.Source) (expanded : List (String × Nat)) : Nat → Pattern → Pattern
    | _, .bvar index => .bvar index
    | depth, .fvar name => wrapBinders depth (.fvar name)
    | _, .apply label arguments =>
        if label == Pattern.evalHead then .apply label (etaScope language expanded arguments)
        else .apply label (etaArguments language expanded (paramsOf language label) arguments)
    | depth, .lambda binder body => .lambda binder (etaLong language expanded (depth - 1) body)
    | depth, .multiLambda arity binders body =>
        if binders.length = arity ∧ 0 < arity ∧ arity ≤ depth then
          nestBinders binders (etaLong language expanded (depth - arity) body)
        else .multiLambda arity binders (etaLong language expanded 0 body)
    | _, .subst body replacement =>
        .subst (etaLong language expanded 0 body) (etaLong language expanded 0 replacement)
    | _, .collection kind elements rest => .collection kind (etaList language expanded elements) rest
  termination_by structural _ pattern => pattern

  /-- `etaLong` at constructor arguments, each at its parameter's slot, a collection literal filling a collection
  parameter at the parameter's kind; arguments beyond the parameters at no slot. -/
  def etaArguments (language : LanguageDef.Source) (expanded : List (String × Nat)) :
      List TermParam → List Pattern → List Pattern
    | _, [] => []
    | .simple _ (.collection kind _) :: parameters, .collection _ elements tail :: arguments =>
        .collection kind (etaList language expanded elements) tail :: etaArguments language expanded parameters arguments
    | parameter :: parameters, argument :: arguments =>
        etaLong language expanded (slotDepth parameter) argument :: etaArguments language expanded parameters arguments
    | [], argument :: arguments => etaLong language expanded 0 argument :: etaArguments language expanded [] arguments
  termination_by structural _ arguments => arguments

  /-- The arguments of an application: its head, a metavariable that stands for an abstraction, gets its binders. -/
  def etaScope (language : LanguageDef.Source) (expanded : List (String × Nat)) : List Pattern → List Pattern
    | [] => []
    | .fvar name :: arguments => wrapBinders ((expanded.lookup name).getD 0) (.fvar name) :: etaList language expanded arguments
    | argument :: arguments => etaLong language expanded 0 argument :: etaList language expanded arguments
  termination_by structural arguments => arguments

  /-- `etaLong` at each pattern of a list, at no slot. -/
  def etaList (language : LanguageDef.Source) (expanded : List (String × Nat)) : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => etaLong language expanded 0 pattern :: etaList language expanded patterns
  termination_by structural patterns => patterns
end

mutual
  /-- The names a pattern mentions without binding them. It recurses structurally, so it evaluates by `decide` and
  `rfl` on concrete patterns. -/
  def freeNames : Pattern → List String
    | .bvar _ => []
    | .fvar name => [name]
    | .apply _ arguments => freeNamesList arguments
    | .lambda binder body => (freeNames body).filter fun name => some name != binder
    | .multiLambda _ binders body => (freeNames body).filter fun name => !binders.contains name
    | .subst body replacement => freeNames body ++ freeNames replacement
    | .collection _ elements _ => freeNamesList elements
  termination_by structural pattern => pattern

  /-- `freeNames` of each pattern of a list, in order (`freeNamesList_eq_flatMap`). -/
  def freeNamesList : List Pattern → List String
    | [] => []
    | pattern :: patterns => freeNames pattern ++ freeNamesList patterns
  termination_by structural patterns => patterns
end

@[simp] theorem freeNamesList_eq_flatMap :
    ∀ patterns : List Pattern, freeNamesList patterns = patterns.flatMap freeNames
  | [] => rfl
  | pattern :: patterns => congrArg (freeNames pattern ++ ·) (freeNamesList_eq_flatMap patterns)

mutual
  /-- Rename the free occurrences of a name. It recurses structurally, so it evaluates by `decide` and `rfl` on
  concrete patterns. -/
  def renameFree (old new : String) : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar (if name == old then new else name)
    | .apply label arguments => .apply label (renameFreeList old new arguments)
    | .lambda binder body =>
        if binder == some old then .lambda binder body else .lambda binder (renameFree old new body)
    | .multiLambda arity binders body =>
        if binders.contains old then .multiLambda arity binders body
        else .multiLambda arity binders (renameFree old new body)
    | .subst body replacement => .subst (renameFree old new body) (renameFree old new replacement)
    | .collection kind elements rest => .collection kind (renameFreeList old new elements) rest
  termination_by structural pattern => pattern

  /-- `renameFree` at each pattern of a list (`renameFreeList_eq_map`). -/
  def renameFreeList (old new : String) : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => renameFree old new pattern :: renameFreeList old new patterns
  termination_by structural patterns => patterns
end

@[simp] theorem renameFreeList_eq_map (old new : String) :
    ∀ patterns : List Pattern, renameFreeList old new patterns = patterns.map (renameFree old new)
  | [] => rfl
  | pattern :: patterns =>
      congrArg (renameFree old new pattern :: ·) (renameFreeList_eq_map old new patterns)

/-- A primed variant of a name that avoids the given names. -/
def freshName (avoid : List String) (base : String) : String :=
  (((List.range (avoid.length + 1)).map fun count =>
    base ++ String.ofList (List.replicate (count + 1) '\'')).find? (· ∉ avoid)).getD base

mutual
  /-- The number of nodes of a pattern. It recurses structurally, so it evaluates by `decide` and `rfl` on concrete
  patterns. -/
  def nodeCount : Pattern → Nat
    | .bvar _ | .fvar _ => 1
    | .apply _ arguments => nodeCountList arguments + 1
    | .lambda _ body => nodeCount body + 1
    | .multiLambda _ _ body => nodeCount body + 1
    | .subst body replacement => nodeCount body + nodeCount replacement + 1
    | .collection _ elements _ => nodeCountList elements + 1
  termination_by structural pattern => pattern

  /-- The number of nodes of the patterns of a list (`nodeCountList_eq_sum`). -/
  def nodeCountList : List Pattern → Nat
    | [] => 0
    | pattern :: patterns => nodeCount pattern + nodeCountList patterns
  termination_by structural patterns => patterns
end

@[simp] theorem nodeCountList_eq_sum :
    ∀ patterns : List Pattern, nodeCountList patterns = (patterns.map nodeCount).sum
  | [] => rfl
  | pattern :: patterns => by rw [nodeCountList, nodeCountList_eq_sum patterns, List.map_cons, List.sum_cons]

/-- **Apply an abstraction to one more argument**, one binder at a time. Applied to `a₂`,
`(eval ^b₁.^b₂.B a₁)` becomes `(eval ^b₁.(eval ^b₂.B a₂) a₁)`: the argument moves inside the
applications already made, to the binder it fills. A binder whose name the argument mentions is
renamed before the argument moves under it. Arguments beyond the binders stay applications. -/
def applyInside : Nat → Pattern → Pattern → Pattern
  | fuel + 1, .apply label [.lambda binder body, earlier], argument =>
      if label == Pattern.evalHead then
        match binder with
        | some name =>
            if (freeNames argument).contains name then
              let fresh :=
                freshName (name :: LanguageDef.Source.patternBinderNames body ++ freeNames body ++ freeNames argument) name
              .apply label [.lambda (some fresh) (applyInside fuel (renameFree name fresh body) argument), earlier]
            else .apply label [.lambda binder (applyInside fuel body argument), earlier]
        | none => .apply label [.lambda none (applyInside fuel body argument), earlier]
      else .apply Pattern.evalHead [.apply label [.lambda binder body, earlier], argument]
  | fuel + 1, .multiLambda arity binders body, argument =>
      if binders.length = arity ∧ 0 < arity then applyInside fuel (nestBinders binders body) argument
      else .apply Pattern.evalHead [.multiLambda arity binders body, argument]
  | _, function, argument => .apply Pattern.evalHead [function, argument]

mutual
  /-- **Beta-normal applications**: every application chain applies one binder at a time, so that
  each becomes one substitution. It recurses structurally, so it evaluates by `decide` and `rfl` on concrete
  patterns. -/
  def betaNormal : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label arguments =>
        if label == Pattern.evalHead then
          match betaNormalList arguments with
          | [function, argument] => applyInside (nodeCount function) function argument
          | normalized => .apply label normalized
        else .apply label (betaNormalList arguments)
    | .lambda binder body => .lambda binder (betaNormal body)
    | .multiLambda arity binders body => .multiLambda arity binders (betaNormal body)
    | .subst body replacement => .subst (betaNormal body) (betaNormal replacement)
    | .collection kind elements rest => .collection kind (betaNormalList elements) rest
  termination_by structural pattern => pattern

  /-- `betaNormal` at each pattern of a list (`betaNormalList_eq_map`). -/
  def betaNormalList : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => betaNormal pattern :: betaNormalList patterns
  termination_by structural patterns => patterns
end

@[simp] theorem betaNormalList_eq_map :
    ∀ patterns : List Pattern, betaNormalList patterns = patterns.map betaNormal
  | [] => rfl
  | pattern :: patterns => congrArg (betaNormal pattern :: ·) (betaNormalList_eq_map patterns)

/-! ## Binder declarations -/

/-- **One declaration per binder type in the core**: a binder over a curried type is a single-name
abstraction, whichever spelling the author used. Returns the names of its further binders, which
stay with the authored language. -/
def canonicalParam : TermParam → TermParam × List String
  | .multiAbstractionNamed names body type =>
      if 0 < telescopeDepth type then (.abstractionNamed names.head? body type, names.drop 1)
      else (.multiAbstractionNamed names body type, [])
  | param => (param, [])

/-- An item that prints no parameter. -/
def punctuation : SyntaxItem → Bool
  | .terminal _ | .separator _ | .delimiter _ _ => true
  | _ => false

mutual
  /-- Whether syntax mentions one of the given names. It recurses structurally, so it evaluates by `decide` and
  `rfl` on concrete syntax. -/
  def mentionsAny (names : List String) : List SyntaxItem → Bool
    | [] => false
    | item :: rest => mentionsAnyItem names item || mentionsAny names rest
  termination_by structural items => items

  /-- Whether a syntax item mentions one of the given names: a nonterminal or variable of one, or an optional
  segment that does. -/
  def mentionsAnyItem (names : List String) : SyntaxItem → Bool
    | .nonTerminal name => names.contains name
    | .op operator => mentionsAnyOp names operator
    | _ => false
  termination_by structural item => item

  /-- Whether a syntax operator mentions one of the given names. -/
  def mentionsAnyOp (names : List String) : SyntaxPatternOp → Bool
    | .var name => names.contains name
    | .opt inner => mentionsAny names inner
    | _ => false
  termination_by structural operator => operator
end

mutual
  /-- Syntax without the items that print the given binder names; an optional segment that printed
  one of them and has only punctuation left goes too. It recurses structurally, so it evaluates by `decide` and `rfl`
  on concrete syntax. -/
  def pruneItems (names : List String) : List SyntaxItem → List SyntaxItem
    | [] => []
    | item :: rest => pruneItem names item ++ pruneItems names rest
  termination_by structural items => items

  /-- A syntax item without the given binder names: none if it prints one of them. -/
  def pruneItem (names : List String) : SyntaxItem → List SyntaxItem
    | .nonTerminal name => if names.contains name then [] else [.nonTerminal name]
    | .op operator => pruneOp names operator
    | item => [item]
  termination_by structural item => item

  /-- A syntax operator without the given binder names. -/
  def pruneOp (names : List String) : SyntaxPatternOp → List SyntaxItem
    | .var name => if names.contains name then [] else [.op (.var name)]
    | .opt inner =>
        let kept := pruneItems names inner
        if mentionsAny names inner && kept.all punctuation then [] else [.op (.opt kept)]
    | operator => [.op operator]
  termination_by structural operator => operator
end

mutual
  theorem mentionsAny_nil : ∀ items : List SyntaxItem, mentionsAny [] items = false
    | [] => rfl
    | item :: rest => by simp only [mentionsAny, mentionsAnyItem_nil item, mentionsAny_nil rest, Bool.or_self]

  theorem mentionsAnyItem_nil : ∀ item : SyntaxItem, mentionsAnyItem [] item = false
    | .nonTerminal _ => rfl
    | .op operator => by simp only [mentionsAnyItem, mentionsAnyOp_nil operator]
    | .terminal _ => rfl
    | .separator _ => rfl
    | .delimiter _ _ => rfl

  theorem mentionsAnyOp_nil : ∀ operator : SyntaxPatternOp, mentionsAnyOp [] operator = false
    | .var _ => rfl
    | .opt inner => by simp only [mentionsAnyOp, mentionsAny_nil inner]
    | .sep _ _ _ => rfl
    | .zip _ _ => rfl
    | .map _ _ _ => rfl
end

mutual
  /-- Syntax prunes nothing when no binder name is dropped. -/
  theorem pruneItems_nil : ∀ items : List SyntaxItem, pruneItems [] items = items
    | [] => rfl
    | item :: rest => by simp only [pruneItems, pruneItem_nil item, pruneItems_nil rest, List.singleton_append]

  theorem pruneItem_nil : ∀ item : SyntaxItem, pruneItem [] item = [item]
    | .nonTerminal _ => rfl
    | .op operator => by simp only [pruneItem, pruneOp_nil operator]
    | .terminal _ => rfl
    | .separator _ => rfl
    | .delimiter _ _ => rfl

  theorem pruneOp_nil : ∀ operator : SyntaxPatternOp, pruneOp [] operator = [.op operator]
    | .var _ => rfl
    | .opt inner => by
        simp only [pruneOp, mentionsAny_nil inner, Bool.false_and, Bool.false_eq_true, ite_false, pruneItems_nil inner]
    | .sep _ _ _ => rfl
    | .zip _ _ => rfl
    | .map _ _ _ => rfl
end

/-- A constructor in the grammar used by the sorted comparison. A fixed
curried slot projects to one parameter. The named presentation retains
all the original binder labels and their syntax. -/
def canonicalGrammarRule (rule : GrammarRule) : GrammarRule :=
  let canonical := rule.params.map canonicalParam
  match canonical.flatMap (·.2) with
  | [] => { rule with params := canonical.map (·.1) }
  | dropped => { rule with params := canonical.map (·.1), syntaxPattern := pruneItems dropped rule.syntaxPattern }

/-- **A constructor's core declaration**, its syntax pruned of every dropped binder name. -/
theorem canonicalGrammarRule_eq (rule : GrammarRule) :
    canonicalGrammarRule rule =
      { rule with
        params := (rule.params.map canonicalParam).map (·.1)
        syntaxPattern := pruneItems ((rule.params.map canonicalParam).flatMap (·.2)) rule.syntaxPattern } := by
  unfold canonicalGrammarRule
  dsimp only
  split
  · rename_i empty
    rw [empty, pruneItems_nil]
  · rfl

/-- The core's constructor declarations. -/
def canonicalGrammar (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with terms := language.terms.map canonicalGrammarRule }

/-! ## Rules -/

/-- A rewrite obtains a value at its input. Either endpoint of an
equation may obtain it. -/
inductive Direction where
  | rewrite
  | equation
  deriving Repr, DecidableEq

/-- An authored rule: name, left, right, premises and any authored type context. -/
structure AuthoredRule where
  name : String
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
  direction : Direction
  deriving Repr

/-- Why an authored rule has no core. -/
inductive Failure where
  /-- The principal sort inference refuses the core's reading of the rule (`reduceRule`). -/
  | unsorted (rule : String) (reason : SortInferenceError)
  | untyped (rule metavariable : String)
  | outOfScope (rule metavariable binder : String)
  | premiseContext (rule : String) (index : Nat)
      (expected actual : List TypeExpr) (expectedSort actualSort : TypeExpr)
  | illTypedPremise (rule : String) (index : Nat)
  | unsupportedPremise (rule : String) (index : Nat)
  | notAdmitted (rule : String)
  | freshnessConflict (rule name : String)
  /-- The rule carries a declaration that is not the canonical form of the one its binder names give
  (`reduceRewrite`). -/
  | misdeclared (rule : String)
  | notCore (language : String)
  deriving Repr, DecidableEq

/-- A metavariable's binding: the names and sorts it may use, and its result sort. -/
structure Binding where
  name : String
  names : List (Option String)
  sorts : List TypeExpr
  result : TypeExpr
  deriving Repr, DecidableEq

/-- A complete naming supplies the argument order. An entire unaltered
telescope also allows alpha-renaming by position. If a freshness guard
removed any slot, the remaining arguments retain their names. -/
def arguments (binding : Binding) (names : List (Option String)) (anchored := false) :
    Option (List Pattern) :=
  (BinderPositions.arguments anchored binding.names names).map (List.map Pattern.bvar)

/-- Unwrap the patterns of a premise. -/
def unwrapPremise (bare : List (String × CollType)) : Premise → Premise
  | .freshness condition => .freshness ⟨condition.varName, unwrap bare condition.term⟩
  | .congruence source target => .congruence (unwrap bare source) (unwrap bare target)
  | .scopedStep step => .scopedStep {step with source := unwrap bare step.source, target := unwrap bare step.target}
  | .relationQuery relation arguments => .relationQuery relation (arguments.map (unwrap bare))
  | .forAll collection element body => .forAll collection element (unwrapPremise bare body)

/-- A rule with the patterns of its sides and premises unwrapped. -/
def unwrapRule (bare : List (String × CollType)) (rule : RewriteRule) : RewriteRule :=
  { rule with
    premises := rule.premises.map (unwrapPremise bare)
    left := unwrap bare rule.left
    right := unwrap bare rule.right }

/-- An equation with the patterns of its sides and premises unwrapped. -/
def unwrapEquation (bare : List (String × CollType)) (equation : Equation) : Equation :=
  { equation with
    premises := equation.premises.map (unwrapPremise bare)
    left := unwrap bare equation.left
    right := unwrap bare equation.right }

/-- **A language in the representation of its terms**: every rule and equation with each application of a
bare-collection constructor to its collection written as the bare collection it denotes (`unwrap`), by the
representations the language declares (`bareLabels`). The grammar is kept. A binding declaration is kept as it is:
its occurrence paths address the unwrapped patterns when they were computed on them, as `reduce` computes them. -/
def unwrapLanguage (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map (unwrapRule (bareLabels language))
    «equations» := language.equations.map (unwrapEquation (bareLabels language)) }


/-- The core's grammar declares the same bare collections. -/
theorem bareLabels_canonicalGrammar (language : LanguageDef.Source) :
    bareLabels (canonicalGrammar language) = bareLabels language := by
  simp only [bareLabels, canonicalGrammar, List.filterMap_map]
  refine List.filterMap_congr fun rule _ => ?_
  simp only [Function.comp_apply, canonicalGrammarRule_eq, GrammarRule.bareParams]
  cases rule.collectionRepresentation with
  | wrapped => rfl
  | bare =>
      dsimp only
      rcases rule.params with _ | ⟨parameter, _ | ⟨_, _⟩⟩
      · rfl
      · cases parameter with
        | multiAbstractionNamed names body type =>
            by_cases curried : 0 < telescopeDepth type <;> simp [canonicalParam, curried]
        | _ => rfl
      · simp only [List.map_cons]
        split
        · rename_i shape
          simp at shape
        · rfl

/-- The core's grammar keeps a language in the representation of its terms. -/
theorem unwrapLanguage_canonicalGrammar {language : LanguageDef.Source} (fixed : unwrapLanguage language = language) :
    unwrapLanguage (canonicalGrammar language) = canonicalGrammar language := by
  have rules := congrArg LanguageDef.Source.rewrites fixed
  have equations := congrArg LanguageDef.Source.equations fixed
  simp only [unwrapLanguage] at rules equations
  simp only [unwrapLanguage, bareLabels_canonicalGrammar]
  change { canonicalGrammar language with
      «rewrites» := language.rewrites.map (unwrapRule (bareLabels language))
      «equations» := language.equations.map (unwrapEquation (bareLabels language)) } = _
  rw [rules, equations]
  rfl

/-! ## Explicit substitutions -/

mutual
  /-- **Every application of an abstraction as the substitution it denotes**, in the locally nameless
  representation: each application node is `applicationOf` its arguments, innermost first, so a chain
  `(eval (eval ^x.^y.b q) a)` becomes nested substitutions. The binders of the applied abstractions become
  those of the substitution nodes; every other binder keeps its name. It recurses structurally, so it
  evaluates by `decide` and `rfl` on concrete patterns. -/
  def explicitSubst : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label arguments => applicationOf label (explicitSubstList arguments)
    | .lambda binder body => .lambda binder (explicitSubst body)
    | .multiLambda arity binders body => .multiLambda arity binders (explicitSubst body)
    | .subst body replacement => .subst (explicitSubst body) (explicitSubst replacement)
    | .collection kind elements rest => .collection kind (explicitSubstList elements) rest

  /-- `explicitSubst` at each pattern of a list (`explicitSubstList_eq_map`). -/
  def explicitSubstList : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => explicitSubst pattern :: explicitSubstList patterns
end

@[simp] theorem explicitSubstList_eq_map :
    ∀ patterns : List Pattern, explicitSubstList patterns = patterns.map explicitSubst
  | [] => rfl
  | pattern :: patterns => by rw [explicitSubstList, explicitSubstList_eq_map patterns, List.map_cons]

/-- The explicit substitutions of the patterns of a premise. -/
def explicitSubstPremise : Premise → Premise
  | .freshness condition => .freshness ⟨condition.varName, explicitSubst condition.term⟩
  | .congruence source target => .congruence (explicitSubst source) (explicitSubst target)
  | .scopedStep step =>
      .scopedStep { step with source := explicitSubst step.source, target := explicitSubst step.target }
  | .relationQuery relation arguments => .relationQuery relation (arguments.map explicitSubst)
  | .forAll collection element body => .forAll collection element (explicitSubstPremise body)

/-- A rule with the explicit substitutions of its sides and premises. -/
def explicitSubstRule (rule : RewriteRule) : RewriteRule :=
  { rule with
    premises := rule.premises.map explicitSubstPremise
    left := explicitSubst rule.left
    right := explicitSubst rule.right }

/-- An equation with the explicit substitutions of its sides and premises. -/
def explicitSubstEquation (equation : Equation) : Equation :=
  { equation with
    premises := equation.premises.map explicitSubstPremise
    left := explicitSubst equation.left
    right := explicitSubst equation.right }

/-- **A language with every application of an abstraction as the substitution it denotes**
(`explicitSubst`), in every rule and equation. The grammar is kept. -/
def explicitSubstLanguage (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map explicitSubstRule
    «equations» := language.equations.map explicitSubstEquation }

/-- Resolve names to their lexical indices while keeping the labels
of surviving binders. An application of a lambda becomes the explicit
substitution for that binder. -/
def resolve (names : List (Option String)) (pattern : Pattern) : Pattern :=
  explicitSubst (bindNames names pattern)

theorem resolve_fvar (names : List (Option String)) (name : String) :
    resolve names (.fvar name) =
      match names.findIdx? (· == some name) with
      | some index => .bvar index
      | none => .fvar name := by
  simp only [resolve,bindNames]
  split <;> rfl

theorem resolve_lambda (names : List (Option String)) (label : Option String) (p : Pattern) :
    resolve names (.lambda label p) = .lambda label (resolve (label :: names) p) := rfl

theorem resolve_group (names : List (Option String)) (n : Nat) (labels : List String) (p : Pattern) :
    resolve names (.multiLambda n labels p) =
      .multiLambda n labels (resolve (opened (.multiLambda n labels p) ++ names) p) := rfl

theorem resolve_substitution (names : List (Option String)) (p t : Pattern) :
    resolve names (.subst p t) = .subst (resolve (none :: names) p) (resolve names t) := rfl

/-! ## The binder reading of rows

The core reads a row's binders in two ways that need no sorts, and module elaboration writes its rows so
(`ModuleSource.represent`): a binder's name used in its body is the binder (`bindNamesLanguage`), and an abstraction
slot is eta-long, a metavariable filling it whole the body metavariable under the slot's binders
(`etaLongLanguage`). Each reads a row's sides and premises as `corePremise` reads them: freshness tests have their
names bound and are not eta-expanded, and scoped steps, already in the core's form, are kept. -/

/-- The bound names of the patterns of a premise. -/
def bindNamesPremise : Premise → Premise
  | .freshness condition => .freshness ⟨condition.varName, bindNames [] condition.term⟩
  | .congruence source target => .congruence (bindNames [] source) (bindNames [] target)
  | .scopedStep step => .scopedStep step
  | .relationQuery relation arguments => .relationQuery relation (arguments.map (bindNames []))
  | .forAll collection element body => .forAll collection element (bindNamesPremise body)

/-- A rule with the bound names of its sides and premises. -/
def bindNamesRule (rule : RewriteRule) : RewriteRule :=
  { rule with
    premises := rule.premises.map bindNamesPremise
    left := bindNames [] rule.left
    right := bindNames [] rule.right }

/-- An equation with the bound names of its sides and premises. -/
def bindNamesEquation (equation : Equation) : Equation :=
  { equation with
    premises := equation.premises.map bindNamesPremise
    left := bindNames [] equation.left
    right := bindNames [] equation.right }

/-- **A language whose every binder name used in its body is the binder** (`bindNames`), in every rule and equation.
The grammar is kept. -/
def bindNamesLanguage (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map bindNamesRule
    «equations» := language.equations.map bindNamesEquation }

/-- The eta-long patterns of a premise, for the metavariables `expanded` that stand for abstractions. -/
def etaLongPremise (language : LanguageDef.Source) (expanded : List (String × Nat)) : Premise → Premise
  | .freshness condition => .freshness condition
  | .congruence source target =>
      .congruence (etaLong language expanded 0 source) (etaLong language expanded 0 target)
  | .scopedStep step => .scopedStep step
  | .relationQuery relation arguments => .relationQuery relation (arguments.map (etaLong language expanded 0))
  | .forAll collection element body => .forAll collection element (etaLongPremise language expanded body)

/-- A rule with eta-long sides and premises, its metavariables that stand for abstractions those filling the slots of
its left side (`slotDepths`), as the core reads it (`coreRow`). -/
def etaLongRule (language : LanguageDef.Source) (rule : RewriteRule) : RewriteRule :=
  let expanded := slotDepths language 0 rule.left
  { rule with
    premises := rule.premises.map (etaLongPremise language expanded)
    left := etaLong language expanded 0 rule.left
    right := etaLong language expanded 0 rule.right }

/-- An equation with eta-long sides and premises, as `etaLongRule`. -/
def etaLongEquation (language : LanguageDef.Source) (equation : Equation) : Equation :=
  let expanded := slotDepths language 0 equation.left
  { equation with
    premises := equation.premises.map (etaLongPremise language expanded)
    left := etaLong language expanded 0 equation.left
    right := etaLong language expanded 0 equation.right }

/-- **A language with eta-long abstraction slots** (`etaLong`) in every rule and equation, read at its grammar. The
grammar is kept. -/
def etaLongLanguage (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map (etaLongRule language)
    «equations» := language.equations.map (etaLongEquation language) }

/-- The core parts of one rule. -/
structure Core where
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
  bindings : RuleBindingSpec

mutual
/-- Lexical names at the sites matching a premise source at its
declared depth. The endpoint carries de Bruijn indices. -/
def premiseSourceScopes (source : Pattern) (depth : Nat) (names : List (Option String))
    (pattern : Pattern) : List (List (Option String)) :=
  let here := if names.length == depth && (resolve names pattern).eraseBinderMetadata == source then [names] else []
  here ++ (match pattern with
    | .apply _ args | .collection _ args _ => premiseSourceScopesList source depth names args
    | .lambda name body => premiseSourceScopes source depth (name :: names) body
    | .multiLambda count labels body =>
      let inner := if labels.length = count then (labels.map some).reverse else List.replicate count none
      premiseSourceScopes source depth (inner ++ names) body
    | .subst body replacement =>
      premiseSourceScopes source depth (none :: names) body ++
        premiseSourceScopes source depth names replacement
    | .bvar _ | .fvar _ => [])
termination_by structural pattern

def premiseSourceScopesList (source : Pattern) (depth : Nat) (names : List (Option String)) :
    List Pattern → List (List (Option String))
  | [] => []
  | first :: rest =>
    premiseSourceScopes source depth names first ++ premiseSourceScopesList source depth names rest
end

/-- A written telescope inherits a name only where its possible source
sites agree. Other positions remain anonymous. -/
def premiseSourceNames (source : Pattern) (depth : Nat) (matched : Pattern) : List (Option String) :=
  match premiseSourceScopes source.eraseBinderMetadata depth [] matched with
  | [] => List.replicate depth none
  | first :: rest =>
    rest.foldl (fun known scope => List.zipWith (fun a b => if a == b then a else none) known scope) first

/-- A written application supplies its formal arguments at the site.
Only the arguments themselves can contain implicit captures. -/
def applicationAt : Pattern → List Nat → Bool
  | .apply op (.fvar _ :: _ :: _), [0] => op == Pattern.evalHead
  | .apply _ args, i :: is | .collection _ args _, i :: is =>
      args[i]?.any fun p => applicationAt p is
  | .lambda _ p, 0 :: is | .multiLambda _ _ p, 0 :: is => applicationAt p is
  | .subst p _, 0 :: is | .subst _ p, 1 :: is => applicationAt p is
  | _, _ => false
termination_by structural _ path => path

def bindingSites (side : RulePatternSite) (names : List (Option String)) (p : Pattern) :=
  (sites side names [] p).map fun s =>
    if applicationAt p s.path then {s with names := []} else s

/-- First binding places, retaining an empty telescope when an input
is already known at the root. Later occurrences are uses. -/
abbrev Homes := List (String × List (Option String))

def enterSites (known : Homes) (places : List Site) : Homes :=
  places.foldl (fun acc p => if acc.any (·.1 == p.name) then acc
    else (p.name, p.names) :: acc) known

/-- A request supplies names from the root. A reply is read at its
actual site. A previously captured body passed as a whole donates its
telescope to the result. Quantified names are private to each body. -/
def enterCall (matched : Pattern) (known : Homes) (premise : Premise) : Homes :=
  let step (names : List (Option String)) (source target : Pattern) :=
    let requests := (sites .left names [] source).map (fun p => {p with names := []})
    let reply := match source, target with
      | .fvar x, .fvar _ => (known.lookup x).getD names
      | _, _ => names
    enterSites (enterSites known requests) (bindingSites .right reply target)
  match premise with
  | .congruence s t => step [] s t
  | .scopedStep p => step (premiseSourceNames p.source p.binders.length matched) p.source p.target
  | .relationQuery _ args => enterSites known (args.flatMap (bindingSites .left []))
  | .freshness _ | .forAll .. => known

/-- A name designates a local binder only at the binding site of a
variable in the subject. An explicit clause parameter is always free.
The two possible directions of an equation share the union of their
binding sites. -/
abbrev Anchors := List (String × String × Nat)

def guardAnchors (dir : Direction) (context : List (String × TypeExpr)) (premises : List Premise)
    (left right : Pattern) : Anchors :=
  let fromSide (p : Pattern) :=
    premises.foldl (enterCall p) (enterSites [] (bindingSites .left [] p))
  let homes := match dir with
    | .rewrite => fromSide left
    | .equation => fromSide left ++ fromSide right
  (homes.flatMap fun (m,scope) => scope.reverse.zipIdx.filterMap fun (label,i) =>
    label.map fun x => (m,x,i)).filter fun entry => !(context.any (·.1 == entry.2.1))

/-- The first local binder in a freshness subject supplies the first
formal argument, the second binder supplies the next, and so on. In
particular, changing a local display name cannot expose an argument. -/
def exposed (anchors : Anchors) (c : FreshnessCondition) (m : String) : Bool :=
  (sites .left [] [] c.term).any fun site =>
    site.name == m && !applicationAt c.term site.path && anchors.any fun (owner,label,i) =>
      owner == m && label == c.varName && decide (site.names.length ≤ i)

def localGuard (anchors : Anchors) (c : FreshnessCondition) : Bool :=
  (bindNames [] c.term).freeFvarNames.any (exposed anchors c)

/-- A guarded binder cannot itself occur free in its subject. -/
def conflict (bound : Anchors) : Premise → Option String
  | .freshness c =>
    if localGuard bound c && (bindNames [] c.term).freeFvarNames.contains c.varName
    then some c.varName else none
  | _ => none

def freshnessConflict (dir : Direction) (r : RewriteRule) : Option String :=
  r.premises.findSome? (conflict (guardAnchors dir r.typeContext r.premises r.left r.right))

/-- Only exposed uses of an actual binding place supply local exclusions. -/
def boundFreshness (bound : Anchors) : Premise → Bool
  | .freshness condition => localGuard bound condition
  | _ => false

/-- The binder names excluded from a metavariable's dependencies by absorbed
freshness premises. -/
def excluded (bound : Anchors) (premises : List Premise) (metavariable : String) : List String :=
  premises.filterMap fun premise =>
    match premise with
    | .freshness condition =>
        if exposed bound condition metavariable then
          some condition.varName
        else none
    | _ => none

/-- **The binding of a metavariable at a site**, under the sorts the principal inference gives the rule's variables: the
binder names around the site, less those absorbed freshness premises exclude, at the binder sorts the inference's
descent reads at the site (`EquationSortInference.occurrenceAt?`, from the sort the pattern's root determines), and
the metavariable's inferred sort. A site the descent does not read has no binding. -/
def bindingAtSort (language : LanguageDef.Source) (sorts : List (String × TypeExpr)) (bound : Anchors)
    (premises : List Premise) (binders : List TypeExpr) (expected : TypeExpr)
    (pattern : Pattern) (site : Site) : Option Binding := do
  let occurrence ← occurrenceAt? language binders expected pattern site.path
  let result ← FreeTypeContext.ofList sorts site.name
  guard (occurrence.binders.length = site.names.length)
  let drop := excluded bound premises site.name
  let kept := (site.names.zip occurrence.binders).filter fun (name, _) =>
    match name with
    | some binder => !drop.contains binder
    | none => true
  return ⟨site.name, kept.map Prod.fst, kept.map Prod.snd, result⟩

def bindingAt (language : LanguageDef.Source) (sorts : List (String × TypeExpr)) (bound : Anchors)
    (premises : List Premise) (pattern : Pattern) (site : Site) : Option Binding := do
  let expected ← ((rootSorts language sorts pattern).getD []).head?
  bindingAtSort language sorts bound premises [] expected pattern site

/-- Inferred and written captures share the same binding and occurrence
construction. A written telescope can omit a binder that freshness has
already removed from the capture's dependencies. -/
def capturedStep (rule : String) (index depth : Nat) (source target : String) (binding : Binding)
    (declared : Option (List TypeExpr × TypeExpr)) :
    Except Failure (Premise × List Site × List (String × Binding)) := do
  if let some (binders,result) := declared then
    unless binders == binding.sorts && result == binding.result do
      throw (.premiseContext rule index binding.sorts binders binding.result result)
  let endpoints : Pattern × Pattern := (.fvar source,.fvar target)
  let premise := if binding.sorts.isEmpty then Premise.congruence endpoints.1 endpoints.2
    else .scopedStep ⟨binding.sorts,binding.result,endpoints.1,endpoints.2⟩
  let names := if binding.sorts.isEmpty then [] else binding.names
  return (premise,
    [⟨source,.premise index depth 0,[],names⟩,⟨target,.premise index depth 1,[],names⟩],
    [(target,{binding with name := target})])

/-- The explicit annotation of the retained capture gives exactly the
same premise, occurrence addresses and output binding as inference. -/
theorem capturedStep_agrees (rule : String) (index depth : Nat) (source target : String) (binding : Binding) :
    capturedStep rule index depth source target binding (some (binding.sorts,binding.result)) =
      capturedStep rule index depth source target binding none := by
  simp [capturedStep]

private theorem capturedStep_ne_unsorted (rule name : String) (index depth : Nat) (source target : String)
    (binding : Binding) (declared : Option (List TypeExpr × TypeExpr)) (reason : SortInferenceError) :
    capturedStep rule index depth source target binding declared ≠ .error (.unsorted name reason) := by
  cases declared with
  | none => simp [capturedStep,pure,Except.pure]
  | some signature =>
    obtain ⟨binders,result⟩ := signature
    by_cases valid : (binders == binding.sorts && result == binding.result) = true <;>
      simp [capturedStep,valid,pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

/-- **The core's spelling of an authored pattern**: eta-long abstractions, beta-normal applications and bare
collections, its binders still named. -/
def coreSpelling (language : LanguageDef.Source) (expanded : List (String × Nat)) (pattern : Pattern) : Pattern :=
  unwrap (bareLabels language) (betaNormal (etaLong language expanded 0 pattern))

/-- **A premise as the core reads it**, for its sorts: the patterns of its steps and queries normalized
(`coreSpelling`) with their names resolved, the term of its freshness test resolved, and the body of a universal premise
read so. -/
def corePremise (language : LanguageDef.Source) (expanded : List (String × Nat)) : Premise → Premise
  | .freshness condition => .freshness ⟨condition.varName, resolve [] condition.term⟩
  | .congruence source target =>
      .congruence (resolve [] (coreSpelling language expanded source)) (resolve [] (coreSpelling language expanded target))
  | .scopedStep step => .scopedStep step
  | .relationQuery relation patterns =>
      .relationQuery relation (patterns.map fun pattern => resolve [] (coreSpelling language expanded pattern))
  | .forAll collection parameter body => .forAll collection parameter (corePremise language expanded body)

/-- **The core's reading of a rule, for its sorts**: its declared sorts, its premises other than the absorbed freshness
tests, and its sides, each as the core reads it (`coreSpelling`, `corePremise`), with bound names resolved. -/
def coreRow (language : LanguageDef.Source) (rule : AuthoredRule) : RewriteRule :=
  let bare := bareLabels language
  let expanded := slotDepths language 0 rule.left
  let left := coreSpelling language expanded rule.left
  let right := coreSpelling language expanded rule.right
  let authoredPremises := rule.premises.map (unwrapPremise bare)
  let bound := if authoredPremises.isEmpty then []
    else guardAnchors rule.direction rule.typeContext authoredPremises left right
  ⟨rule.name, rule.typeContext,
    (authoredPremises.filter fun premise => !boundFreshness bound premise).map (corePremise language expanded),
    resolve [] left, resolve [] right, none⟩

/-- Only a previously captured subject can donate its telescope to
the result of a step. An unsolved subject is an ordinary request. -/
def capturedRequest (known : List Binding) : Pattern → Pattern → Option (String × String × Binding)
  | .fvar x, .fvar y => (known.find? (·.name == x)).map fun binding => (x, y, binding)
  | _, _ => none

/-- A parameter first queried in a premise belongs to the rule before
the premise opens any local binders. Its sort comes from the same
occurrence check as a matched output. It has no dependency on those
local binders, even if its first occurrence is under an abstraction. -/
def requestBindings (known : List Binding) (source : List Site)
    (atSite : Site → Option Binding) : List (String × Binding) :=
  (source.filterMap fun site =>
    if known.any (·.name == site.name) then none
    else (atSite site).map fun b => (site.name, {b with names := [], sorts := []})).eraseDups

theorem requestBindings_at_root {known : List Binding} {source : List Site}
    {atSite : Site → Option Binding} {x : String} {b : Binding}
    (found : (x, b) ∈ requestBindings known source atSite) :
    b.names = [] ∧ b.sorts = [] ∧ ∀ d ∈ known, d.name ≠ x := by
  obtain ⟨site, _, eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp found)
  split at eq
  · cases eq
  · rename_i fresh
    obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.mp eq
    cases h
    simp only [Bool.not_eq_true, List.any_eq_false, beq_eq_false_iff_ne] at fresh
    exact ⟨rfl, rfl, fresh⟩

/-- A bare variable in a retained freshness subject denotes support
of the closure. It has no occurrence argument supplied by this site. -/
def supportTest (premises : List Premise) : RulePatternSite → Bool
  | .premise i depth 0 =>
      ((premises[i]?).bind (RuleBinding.quantifiedBody? depth)).any
        fun p => match p with | .freshness _ => true | _ => false
  | _ => false

/-- **The core parts of a rule at given sorts of its variables**: each metavariable bound at the binders around its
first site on the left side, or at the premise that produces it, at its sort; the context is the given one, with each
quantified parameter at the element sort of its collection, under the binders its collection depends on. It reads no sort of its own: a metavariable the sorts do
not give, or whose binding site their descent does not read, is refused. -/
def coreAt (language : LanguageDef.Source) (rule : AuthoredRule) (sorts : List (String × TypeExpr)) :
    Except Failure Core := do
  let bare := bareLabels language
  let expanded := slotDepths language 0 rule.left
  let left := coreSpelling language expanded rule.left
  let right := coreSpelling language expanded rule.right
  let authoredPremises := rule.premises.map (unwrapPremise bare)
  let bound := if authoredPremises.isEmpty then []
    else guardAnchors rule.direction rule.typeContext authoredPremises left right
  let kept := authoredPremises.filter fun premise => !boundFreshness bound premise
  let leftSites := sites .left [] [] left
  let rightSites := sites .right [] [] right
  -- metavariables bound by the left side
  let leftNames := (leftSites.map (·.name)).eraseDups
  let leftBindings ← leftNames.mapM fun name => do
    let some site := leftSites.find? (·.name == name) | throw (.untyped rule.name name)
    match bindingAt language sorts bound authoredPremises (resolve [] left) site with
    | some binding => pure binding
    | none => throw (.untyped rule.name name)
  let lookup (name : String) : Option Binding := leftBindings.find? (·.name == name)
  -- Premise addresses retain their enclosing quantifier depth. Body outputs
  -- acquire typing declarations here; ordered admission decides availability.
  let rec lowerPremise (index depth : Nat) (known : List Binding) (premise : Premise) :
      Except Failure (Premise × List Site × List (String × Binding)) := do
    let lookupKnown (name : String) := known.find? (·.name == name)
    match premise with
    | .congruence source target =>
        match capturedRequest known source target with
        | some (x, y, binding) => capturedStep rule.name index depth x y binding none
        | none =>
          -- Source parameters are in scope when the result is matched.
          let source := coreSpelling language expanded source
          let target := coreSpelling language expanded target
          let sourceSites := sites (.premise index depth 0) [] [] source
          let targetSites := sites (.premise index depth 1) [] [] target
          let inputs := requestBindings known sourceSites
            (bindingAt language sorts bound authoredPremises (resolve [] source))
          let hints := targetSites.filterMap fun site =>
            if (lookupKnown site.name).isSome || inputs.any (·.1 == site.name) then none
            else (bindingAt language sorts bound authoredPremises (resolve [] target) site).map
              fun binding => (site.name, binding)
          pure (.congruence (resolve [] source) (resolve [] target), sourceSites ++ targetSites, inputs ++ hints)
    | .scopedStep step =>
        match capturedRequest known step.source step.target with
        | some (x, y, binding) =>
          capturedStep rule.name index depth x y binding (some (step.binders,step.resultType))
        | none => do
          let free := FreeTypeContext.ofList (known.map (fun entry => (entry.name,entry.result)) ++ sorts)
          let signature := { language with equations := [], rewrites := [] }
          unless Mettapedia.GSLT.LanguageDef.TypedScopedStepPremise.check signature free [] step.canonicalize do
            throw (.illTypedPremise rule.name index)
          let names := premiseSourceNames step.source step.binders.length (coreSpelling language expanded rule.left)
          let sourceSites := sites (.premise index depth 0) names [] step.source
          let targetSites := sites (.premise index depth 1) names [] step.target
          let inputs := requestBindings known sourceSites
            (bindingAtSort language sorts bound authoredPremises step.binders step.resultType
              step.source)
          let hints := targetSites.filterMap fun site =>
            if (lookupKnown site.name).isSome || inputs.any (·.1 == site.name) then none
            else (bindingAtSort language sorts bound authoredPremises step.binders step.resultType
              step.target site).map
              fun binding => (site.name,binding)
          pure (premise,sourceSites ++ targetSites,inputs ++ hints)
    | .freshness condition =>
        pure (.freshness ⟨condition.varName, resolve [] condition.term⟩,
          sites (.premise index depth 0) [] [] condition.term, [])
    | .relationQuery relation patterns =>
        let patterns := patterns.map (coreSpelling language expanded)
        let hints := patterns.zipIdx.flatMap fun (pattern, argument) =>
          (sites (.premise index depth argument) [] [] pattern).filterMap fun site =>
            (bindingAt language sorts bound authoredPremises (resolve [] pattern) site).map
              fun binding => (site.name, binding)
        pure (.relationQuery relation (patterns.map (resolve [])),
          patterns.zipIdx.flatMap (fun (pattern, argument) =>
            sites (.premise index depth argument) [] [] pattern), hints)
    | .forAll collection parameter body =>
        let some collectionBinding := lookupKnown collection
          | throw (.untyped rule.name collection)
        let .collection _ elementType := collectionBinding.result
          | throw (.unsupportedPremise rule.name index)
        let parameterBinding : Binding := ⟨parameter, collectionBinding.names, collectionBinding.sorts, elementType⟩
        let (body, bodySites, hints) ← lowerPremise index (depth + 1)
          (parameterBinding :: known) body
        pure (.forAll collection parameter body, bodySites, (parameter, parameterBinding) :: hints)
  let rec lowerPremises (index : Nat) (known : List Binding) (premises : List Premise) :
      Except Failure (List (Premise × List Site × List (String × Binding))) := do
    match premises with
    | [] => pure []
    | premise :: premises =>
        let row ← lowerPremise index 0 known premise
        let remaining ← lowerPremises (index + 1) (known ++ row.2.2.map Prod.snd) premises
        pure (row :: remaining)
  let premiseRows ← lowerPremises 0 leftBindings kept
  let premises := premiseRows.map (·.1)
  let premiseSites := premiseRows.flatMap (·.2.1)
  let produced := premiseRows.flatMap (·.2.2)
  let bindingOf (name : String) : Option Binding :=
    (lookup name).orElse fun _ => (produced.find? (·.1 == name)).map (·.2)
  -- every metavariable must be bound by the left side or a premise
  let allSites := leftSites ++ premiseSites ++ rightSites
  let names := (allSites.map (·.name) ++ produced.map Prod.fst).eraseDups
  let bindings ← names.mapM fun name =>
    match bindingOf name with
    | some binding => pure binding
    | none => throw (.untyped rule.name name)
  let uses := allSites.filter fun site => !supportTest premises site.site
  let occurrences ← uses.mapM fun site => do
    let some binding := bindings.find? (·.name == site.name) | throw (.untyped rule.name site.name)
    let anchored := !(excluded bound authoredPremises site.name).isEmpty
    match arguments binding site.names anchored with
    | some values => pure (⟨site.name, site.site, site.path, values⟩ : MetavariableOccurrence)
    | none =>
        let missing := (binding.names.filterMap id).find? fun binder => !site.names.contains (some binder)
        throw (.outOfScope rule.name site.name (missing.getD "?"))
  let extra := (bindings.filter fun binding => !(sorts.any (·.1 == binding.name))).map
    fun binding => (binding.name, binding.result)
  let typeContext := sorts ++ extra
  let dependencies := typeContext.map fun (name, _) =>
    (name, ((bindings.find? (·.name == name)).map (·.sorts)).getD [])
  match authoredPremises.findSome? (conflict bound) with
  | some x => throw (.freshnessConflict rule.name x)
  | none => return ⟨typeContext, premises, resolve [] left, resolve [] right, ⟨dependencies, occurrences⟩⟩

/-- **Reduce one authored rule to its core parts**: its variables at the sorts `sortsOf`, the principal sort inference
of its kind, gives the core's reading of it (`coreRow`), and its core parts at those sorts (`coreAt`). -/
def reduceRule (language : LanguageDef.Source)
    (sortsOf : RewriteRule → Except SortInferenceError (List (String × TypeExpr)))
    (rule : AuthoredRule) : Except Failure Core := do
  let sorts ← (sortsOf (coreRow language rule)).mapError (.unsorted rule.name)
  coreAt language rule sorts

/-! ## The core reads the principal sort inference -/

/-- **The core parts at given sorts keep them**: the context is the given one, followed by entries for names it does
not sort. -/
theorem coreAt_typeContext {language : LanguageDef.Source} {rule : AuthoredRule} {sorts : List (String × TypeExpr)}
    {core : Core} (reduced : coreAt language rule sorts = .ok core) :
    ∃ extra, core.typeContext = sorts ++ extra ∧ ∀ entry ∈ extra, entry.1 ∉ sorts.map Prod.fst := by
  unfold coreAt at reduced
  simp only [bind, Except.bind] at reduced
  repeat' split at reduced
  all_goals cases reduced
  refine ⟨_, rfl, fun entry member inside => ?_⟩
  obtain ⟨binding, kept, rfl⟩ := List.mem_map.mp member
  have fresh := (List.mem_filter.mp kept).2
  obtain ⟨⟨name, sort⟩, there, named⟩ := List.mem_map.mp inside
  simp only at named
  subst named
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at fresh
  exact fresh _ there rfl

/-- **The core parts at given sorts have the core's reading of the rule's sides** (`coreRow`). -/
theorem coreAt_sides {language : LanguageDef.Source} {rule : AuthoredRule} {sorts : List (String × TypeExpr)}
    {core : Core} (reduced : coreAt language rule sorts = .ok core) :
    core.left = (coreRow language rule).left ∧ core.right = (coreRow language rule).right := by
  unfold coreAt at reduced
  simp only [bind, Except.bind] at reduced
  repeat' split at reduced
  all_goals cases reduced
  exact ⟨rfl, rfl⟩

/-- Elaborating a premise checks its scope and declared sorts. The
principal sort inference supplies the separate `unsorted` diagnostic. -/
theorem lowerPremise_error {language : LanguageDef.Source} {rule : AuthoredRule} {expanded : List (String × Nat)}
    {authoredPremises : List Premise} {bound : Anchors} {sorts : List (String × TypeExpr)} {index : Nat} :
    ∀ (premise : Premise) {depth : Nat} {known : List Binding} {failure : Failure},
      coreAt.lowerPremise language rule sorts expanded authoredPremises bound index depth known premise =
          .error failure →
        ∀ name reason, failure ≠ .unsorted name reason := by
  intro premise
  induction premise with
  | freshness condition =>
      intro depth known failure lowered
      simp [coreAt.lowerPremise, pure, Except.pure] at lowered
  | congruence source target =>
      intro depth known failure lowered name reason same
      subst same
      rw [coreAt.lowerPremise.eq_def] at lowered
      repeat' split at lowered
      all_goals simp_all [capturedStep_ne_unsorted, pure, Except.pure]
  | scopedStep step =>
      intro depth known failure lowered name reason same
      subst same
      obtain ⟨binders,result,source,target⟩ := step
      rw [coreAt.lowerPremise.eq_def] at lowered
      simp only [bind, Except.bind] at lowered
      repeat' split at lowered
      all_goals simp_all [capturedStep_ne_unsorted,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  | relationQuery relation patterns =>
      intro depth known failure lowered
      simp [coreAt.lowerPremise, pure, Except.pure] at lowered
  | forAll collection parameter body inner =>
      intro depth known failure lowered name reason same
      subst same
      simp only [coreAt.lowerPremise, bind, Except.bind] at lowered
      repeat' split at lowered
      all_goals first
        | (simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]; done)
        | (rename_i failed
           exact inner failed name reason (Except.error.inj lowered))

/-- Premise elaboration preserves the distinction from principal sort inference. -/
theorem lowerPremises_error {language : LanguageDef.Source} {rule : AuthoredRule} {expanded : List (String × Nat)}
    {authoredPremises : List Premise} {bound : Anchors} {sorts : List (String × TypeExpr)} :
    ∀ (premises : List Premise) {index : Nat} {known : List Binding} {failure : Failure},
      coreAt.lowerPremises language rule sorts expanded authoredPremises bound index known premises = .error failure →
        ∀ name reason, failure ≠ .unsorted name reason
  | [], _, _, _, lowered => by simp [coreAt.lowerPremises, pure, Except.pure] at lowered
  | premise :: premises, index, known, failure, lowered => by
      simp only [coreAt.lowerPremises, bind, Except.bind] at lowered
      split at lowered
      · rename_i first
        cases lowered
        exact lowerPremise_error premise first
      · split at lowered
        · rename_i rest
          cases lowered
          exact lowerPremises_error premises rest
        · cases lowered

/-- A core built at given sorts can refuse a scope or a declared
premise. The principal sort inference supplies `unsorted` separately. -/
theorem coreAt_error {language : LanguageDef.Source} {rule : AuthoredRule} {sorts : List (String × TypeExpr)}
    {failure : Failure} (refused : coreAt language rule sorts = .error failure) :
    ∀ name reason, failure ≠ .unsorted name reason := by
  unfold coreAt at refused
  simp only [bind, Except.bind] at refused
  repeat' split at refused
  all_goals cases refused
  all_goals try exact fun _ _ h => by contradiction
  all_goals
    rename_i failed
    first
      | exact lowerPremises_error _ failed
      | obtain ⟨_, _, failed⟩ := Mettapedia.GSLT.LanguageDef.LanguageSortInference.exists_of_mapM_error failed
        intro name reason same
        subst same
        repeat' split at failed
        all_goals simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **The core's context is the inferred one**: a core's context is the context the sort inference gives the core's
reading of the rule, followed by entries for names it does not sort, so the two agree on every name the inference
sorts. -/
theorem reduceRule_typeContext {language : LanguageDef.Source}
    {sortsOf : RewriteRule → Except SortInferenceError (List (String × TypeExpr))} {rule : AuthoredRule}
    {core : Core} (reduced : reduceRule language sortsOf rule = .ok core) :
    ∃ sorts, sortsOf (coreRow language rule) = .ok sorts ∧
      ∃ extra, core.typeContext = sorts ++ extra ∧ ∀ entry ∈ extra, entry.1 ∉ sorts.map Prod.fst := by
  unfold reduceRule at reduced
  cases sorted : sortsOf (coreRow language rule) with
  | error reason => simp [sorted, Except.mapError, bind, Except.bind] at reduced
  | ok sorts =>
      simp only [sorted, Except.mapError, bind, Except.bind] at reduced
      exact ⟨sorts, rfl, coreAt_typeContext reduced⟩

/-- **The core refuses a rule for its sorts exactly when the sort inference refuses the core's reading of it**
(`coreRow`): every other refusal of the core is one of scope (`coreAt_error`): a metavariable bound nowhere, or at a
site the inference's descent does not read (`untyped`), a dependency out of scope at a site (`outOfScope`), or a
premise the core does not lower (`unsupportedPremise`). -/
theorem reduceRule_unsorted_iff {language : LanguageDef.Source}
    {sortsOf : RewriteRule → Except SortInferenceError (List (String × TypeExpr))} {rule : AuthoredRule}
    {name : String} {reason : SortInferenceError} :
    reduceRule language sortsOf rule = .error (.unsorted name reason) ↔
      name = rule.name ∧ sortsOf (coreRow language rule) = .error reason := by
  unfold reduceRule
  cases sorted : sortsOf (coreRow language rule) with
  | error other =>
      simp only [Except.mapError, bind, Except.bind, Except.error.injEq, Failure.unsorted.injEq]
      exact ⟨fun ⟨same, reasons⟩ => ⟨same.symm, reasons ▸ rfl⟩, fun ⟨same, reasons⟩ => ⟨same.symm, by cases reasons; rfl⟩⟩
  | ok sorts =>
      simp only [Except.mapError, bind, Except.bind, reduceCtorEq, and_false, iff_false]
      intro refused
      exact coreAt_error refused name reason rfl

open Mettapedia.GSLT.LanguageDef in
/-- **The context of a core rewrite is principal for the core's reading of the rule**: a typing of that reading at
one of its candidate sorts, its premises typed in its scope, with any context that keeps the declarations, agrees
with the core's context on every variable of the reading, when its positions anchor every variable and no variable
is a quantified parameter (`SchemaSortInference.inferRuleTypeContext_principal`). -/
theorem reduceRule_principal {language : LanguageDef.Source} {rule : AuthoredRule} {core : Core}
    (reduced : reduceRule language (inferRuleTypeContext language []) rule = .ok core)
    (valid : language.validate = []) (choice : WellSorted.CollectionChoiceDeterministic language)
    (covered : ∀ name ∈ (SchemaSortInference.Schema.ofRule (coreRow language rule)).variables,
      name ∈ (SchemaSortInference.Schema.ofRule (coreRow language rule)).anchored (SchemaSortInference.signatureSorts []))
    (quantified : ∀ name ∈ (SchemaSortInference.Schema.ofRule (coreRow language rule)).variables,
      name ∉ (coreRow language rule).premises.flatMap LanguageDef.Source.premiseForAllParams)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope} {type : TypeExpr}
    (candidate : type ∈ SchemaSortInference.ruleCandidates language (coreRow language rule))
    (typed : Mettapedia.GSLT.LanguageDef.SortedRewriting.RuleTyping language
      { coreRow language rule with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ (coreRow language rule).premises, ∃ binders,
      Mettapedia.GSLT.LanguageDef.SortedRewriting.PremiseTyping language [] scope
        (Mettapedia.GSLT.LanguageDef.SortedRewriting.premiseContext { coreRow language rule with typeContext := context })
        binders premise) :
    ∀ name ∈ (SchemaSortInference.Schema.ofRule (coreRow language rule)).variables,
      FreeTypeContext.ofList context name = FreeTypeContext.ofList core.typeContext name := by
  obtain ⟨sorts, inferred, extra, shape, _⟩ := reduceRule_typeContext reduced
  have agree := SchemaSortInference.inferRuleTypeContext_principal covered quantified valid choice inferred
    (context := context) keeps candidate typed premisesTyped
  have sortsAll := (SchemaSortInference.inferRuleTypeContext_sorted inferred).2.1
  intro name member
  rw [agree name member, shape, EquationSortInference.ofList_append]
  have present := sortsAll name member
  cases found : FreeTypeContext.ofList sorts name with
  | none => rw [found] at present; cases present
  | some _ => rfl

/-! ## The core predicate -/

/-- A core pattern: erased binder names and the declared collection representation. -/
def corePattern (bare : List (String × CollType)) (pattern : Pattern) : Bool :=
  pattern.hasCanonicalBinderMetadata && unwrap bare pattern == pattern

/-- Project the labels of an already resolved equation for comparison.
Every remaining premise stays present. Freshness on a local name has
already determined its dependency slots in the reading. -/
def compareEquation (e : Equation) : Equation :=
  {e with
    left := e.left.eraseBinderMetadata
    right := e.right.eraseBinderMetadata
    premises := e.premises.map Premise.eraseBinderMetadata}

/-- A core rule has resolved sides, resolved premises and an admitted
binding declaration. A named premise must pass through the same declaration
check as a named side before any display label can be forgotten. -/
def coreRule (language : LanguageDef.Source) (rule : RewriteRule) : Bool :=
  match rule.bindings with
  | some spec =>
      corePattern (bareLabels language) rule.left && corePattern (bareLabels language) rule.right &&
        admittedFor rule spec && dependencySortsDeclared language spec &&
        decide (rule.premises.map Premise.eraseBinderMetadata = rule.premises)
  | none => false

/-- A core equation: its forward rule is core. -/
def coreEquation (language : LanguageDef.Source) (equation : Equation) : Bool :=
  coreRule language ⟨equation.name, equation.typeContext, equation.premises, equation.left, equation.right,
    equation.bindings⟩

/-! ## The core of a row

A row in core form is its own core: a declaration it carries cannot be read from its binders, which have no names. Any
other row is read by `coreAt` at its inferred sorts, and the declaration read is its core's. A declaration such a row
carries must be the one read; a row whose declaration is another is refused (`misdeclared`). A presentation carries
the declaration read in canonical form (`CaptureBindingSpec.canonicalDeclaration`): none when it is the capture
convention, the declaration itself otherwise. -/

/-- **A rewrite rule as the core reads it from its binder names**: its core parts at its inferred sorts
(`reduceRule`), with the declaration read, whatever declaration it carries. -/
def readRewrite (language : LanguageDef.Source) (rule : RewriteRule) : Except Failure RewriteRule := do
  let core ← reduceRule language (inferRuleTypeContext language [])
    ⟨rule.name, rule.typeContext, rule.premises, rule.left, rule.right, .rewrite⟩
  pure ⟨rule.name, core.typeContext, core.premises, core.left, core.right, some core.bindings⟩

/-- **An equation as the core reads it from its binder names**, as `readRewrite`. -/
def readEquation (language : LanguageDef.Source) (equation : Equation) : Except Failure Equation := do
  let core ← reduceRule language
    (fun row => inferEquationTypeContext language [] ⟨row.name, row.typeContext, row.premises, row.left, row.right,
      row.bindings⟩)
    ⟨equation.name, equation.typeContext, equation.premises, equation.left, equation.right, .equation⟩
  pure ⟨equation.name, core.typeContext, core.premises, core.left, core.right, some core.bindings⟩

/-- Check the occurrence arguments against the original labels. An
already closed declaration contains no label that could give different
scope information on a second reading. -/
def presentRewrite (language : LanguageDef.Source) (rule : RewriteRule) : Except Failure RewriteRule := do
  if coreRule language rule then pure rule
  else
    let read ← readRewrite language rule
    if rule.bindings.all fun declared => read.bindings == some declared then
      if coreRule language read.eraseBinderMetadata then pure read else throw (.notAdmitted rule.name)
    else throw (.misdeclared rule.name)

/-- Check the declared dependencies of a named equation before projection. -/
def presentEquation (language : LanguageDef.Source) (equation : Equation) : Except Failure Equation := do
  if coreEquation language equation then pure equation
  else
    let read ← readEquation language equation
    if equation.bindings.all fun declared => read.bindings == some declared then
      if coreEquation language (compareEquation read) then pure read else throw (.notAdmitted equation.name)
    else throw (.misdeclared equation.name)

/-- The authored grammar and its normalized declarations. The typing
grammar supplies the shape of curried slots without changing the displayed
parameter groups or their syntax. -/
def present (authored : LanguageDef.Source) : Except Failure LanguageDef.Source := do
  let grammar := canonicalGrammar authored
  let rewrites ← authored.rewrites.mapM (presentRewrite grammar)
  let equations ← authored.equations.mapM (presentEquation grammar)
  return { authored with «rewrites» := rewrites, «equations» := equations }

/-- The comparison view for the sorted judgments. -/
def comparison (presented : LanguageDef.Source) : LanguageDef.Source :=
  {canonicalGrammar presented with
    «rewrites» := presented.rewrites.map RewriteRule.eraseBinderMetadata
    «equations» := presented.equations.map compareEquation}

/-! ## The scope of a declaration at its source -/

/-- A member of `forAll` is part of the typing context inside its
body. At the enclosing scope the member is supplied by iteration.
An occurrence outside that precise body must still be accounted for. -/
def quantified (row : RewriteRule) (o : MetavariableOccurrence) : Bool :=
  match o.site with
  | .premise i depth _ =>
    row.premises[i]?.any fun p => ((LanguageDef.Source.premiseForAllParams p).take depth).contains o.name
  | _ => false

def outer (row : RewriteRule) (d : RuleBindingSpec) : RuleBindingSpec :=
  if row.typeContext.length == d.dependencies.length then d else
  let members := row.premises.flatMap LanguageDef.Source.premiseForAllParams
  let localOnly := fun x => members.contains x && !row.typeContext.any (·.1 == x)
  { dependencies := d.dependencies.filter fun e => !localOnly e.1
    occurrences := d.occurrences.filter fun o => !(localOnly o.name && quantified row o) }

theorem outer_visible {r : RewriteRule} {d : RuleBindingSpec} {o : MetavariableOccurrence}
    (seen : o ∈ d.occurrences) (free : quantified r o = false) : o ∈ (outer r d).occurrences := by
  unfold outer
  split
  · exact seen
  · simp [seen,free]

/-- A premise call may take place inside a captured body even when no
binder is written at its address. Collection iteration can similarly
inherit the context of its carrier. Aliases identify local parameters
with the carrier whose telescope they inherit. -/
structure Call where
  frame : ReferenceStep.Frame
  body : Premise
  ambient : Option String := none
  aliases : List (String × String) := []

namespace Call

open ReferenceStep (Inputs)

def original (p : Call) (x : String) := (p.aliases.lookup x).getD x

def descend (p : Call) : Nat → Option Call
  | 0 => some p
  | n+1 => do
    let .forAll carrier member body := p.body | none
    let owner := p.original carrier
    let f := Inputs.schematic.localSites p.frame carrier member body
    let site := if f.depth > p.frame.depth then some owner else p.ambient
    descend ⟨f,body,site,(member,owner) :: p.aliases⟩ n

def read (r : RewriteRule) : RulePatternSite → Option Call
  | .premise i q _ => do
      let p ← r.premises[i]?
      let f := (r.premises.take i).foldl (fun f _ => Inputs.schematic.next f)
        (Inputs.schematic.start r)
      descend ⟨f,p,none,[]⟩ q
  | _ => none

/-- Only the additional binders are counted. The explicit telescope
already occurs in the lexical and typed source positions. -/
def inherited (p : Call) : Nat :=
  match p.body with
  | .congruence .. => Inputs.schematic.level p.frame p.body
  | .scopedStep s => Inputs.schematic.level p.frame p.body - s.binders.length
  | _ => p.frame.depth

def owner (p : Call) : Option String := do
  if p.inherited ≤ p.frame.depth then p.ambient else
    let some (.fvar x,_) := ReferenceStep.stepEndpoints p.body | none
    return p.original x

def depth (r : RewriteRule) (site : RulePatternSite) : Nat :=
  ((read r site).map inherited).getD 0

/-- A quantified premise introduces its replies inside its own frame.
Their first binding site need not be visible in the surrounding rule. -/
def sites (r : RewriteRule) (site : RulePatternSite) : Pattern :=
  match read r site with
  | some p => p.frame.sites
  | none => (Inputs.schematic.start r).sites

end Call

/-- The implicit capture of a variable already instantiates it by
its outer projections. Compare at every use, including premises and
collection tails. Explicit arguments remain exactly as written. -/
def ordinaryAt (r : RewriteRule) (use : MetavariableOccurrence) : Bool :=
  let count := (Match.captureDepth use.name 0 (Call.sites r use.site)).getD 0
  match RuleBinding.occurrenceDepthAtSite? r use.site use.path with
  | none => false
  | some written =>
      let depth := written + Call.depth r use.site
      decide (count ≤ depth) && use.arguments == CaptureBindingSpec.captureSpine count depth

/-- A generated argument may refer to a binder inherited from the
captured source, absent from the bare premise's written telescope. -/
def inheritedArgument (r : RewriteRule) (o : MetavariableOccurrence) : Bool :=
  (RuleBinding.occurrenceDepthAtSite? r o.site o.path).any
    fun d => !(o.arguments.all (·.isGroundAt d))

theorem written_arguments {r : RewriteRule} {s : RuleBindingSpec} (ok : admittedFor r s = true) :
    s.occurrences.any (inheritedArgument r) = false := by
  simp only [admittedFor,Bool.and_eq_true] at ok
  rw [List.any_eq_false]
  intro o member
  have found := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 o member)).2
  simp only [inheritedArgument]
  cases dep : RuleBinding.dependencies? s o.name <;>
    cases state : RuleBinding.occurrenceDepthAtSite? r o.site o.path <;>
      simp [dep,state] at found ⊢
  exact found.2

/-- A clause using no binders has no implicit arguments to state. -/
def closedClause (r : RewriteRule) : Bool :=
  decide (r.eraseBinderMetadata = r) &&
    Match.binderFree r.left && Match.binderFree r.right &&
    r.premises.all (fun premise => (LanguageDef.Source.premisePatterns premise).all Match.binderFree)

/-- A written dependency is never removed. When the source writes a
bare in-place call, its inferred arguments can stay implicit exactly
when every use is the ordinary capture spine at that position. -/
def fromCore (r : RewriteRule) (d : Option RuleBindingSpec) : Option RuleBindingSpec :=
  if r.bindings.isSome then d else
  let projected := d.map (outer r)
  if projected.any fun s =>
    (closedClause r || s.occurrences.any (inheritedArgument r)) && s.occurrences.all (ordinaryAt r)
  then none else projected

theorem fromCore_implicit {r : RewriteRule} {d : RuleBindingSpec}
    (removed : fromCore r (some d) = none) :
    r.bindings = none ∧ (closedClause r ∨ (outer r d).occurrences.any (inheritedArgument r)) ∧
      ∀ o ∈ (outer r d).occurrences,
        ∃ n, RuleBinding.occurrenceDepthAtSite? r o.site o.path = some n ∧
          let depth := n + Call.depth r o.site
          let count := (Match.captureDepth o.name 0 (Call.sites r o.site)).getD 0
          count ≤ depth ∧ o.arguments = CaptureBindingSpec.captureSpine count depth := by
  cases empty : r.bindings with
  | some written => simp [fromCore,empty] at removed
  | none =>
    simp only [fromCore,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      Option.map_some,Option.any_some] at removed
    split at removed
    · rename_i h
      obtain ⟨reason,all⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨rfl,Bool.or_eq_true_iff.mp reason,?_⟩
      intro o member
      have h := List.all_eq_true.mp all o member
      unfold ordinaryAt at h
      split at h
      · contradiction
      · rename_i n found
        exact ⟨n,found,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
          eq_of_beq (Bool.and_eq_true_iff.mp h).2⟩
    · contradiction


def sourceDeclaration (row read : RewriteRule) :=
  fromCore row (canonicalDeclaration read)

theorem keep_written {r s : RewriteRule} {d : RuleBindingSpec}
    (present : r.bindings = some d) (checked : s.bindings = some d)
    {o : MetavariableOccurrence} (member : o ∈ d.occurrences)
    {i depth port : Nat} (atCall : o.site = .premise i depth port) :
    sourceDeclaration r s = some d := by
  simp [sourceDeclaration,fromCore,present,CaptureBindingSpec.retain_premise checked member atCall]

/-! ## Rows carrying the declarations of their cores -/

/-- **A presentation whose rows carry the declarations of their core rows**, in canonical form
(`CaptureBindingSpec.canonicalDeclaration`): each rule and equation keeps its sides and takes the canonical declaration
of the core row at its place, an equation that of its core row's forward rule. -/
def withCoreDeclarations (language core : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := List.zipWith (fun rule reduced => { rule with bindings := sourceDeclaration rule reduced })
      language.rewrites core.rewrites
    «equations» := List.zipWith
      (fun equation reduced => { equation with
        bindings := sourceDeclaration (orientedRule equation .forward) (orientedRule reduced .forward) })
      language.equations core.equations }

theorem withCoreDeclarations_terms (language core : LanguageDef.Source) :
    (withCoreDeclarations language core).terms = language.terms := rfl

/-- **Once each row carries the canonical declaration of its core row, the presentation is its own.** -/
theorem withCoreDeclarations_self {language core : LanguageDef.Source}
    (rewritesCarried : List.Forall₂ (fun rule reduced => rule.bindings = sourceDeclaration rule reduced)
      language.rewrites core.rewrites)
    (equationsCarried : List.Forall₂
      (fun equation reduced => equation.bindings = sourceDeclaration (orientedRule equation .forward) (orientedRule reduced .forward))
      language.equations core.equations) :
    withCoreDeclarations language core = language := by
  unfold withCoreDeclarations
  rw [List.zipWith_eq_self (rewritesCarried.imp fun _ _ carried => by rw [← carried]),
    List.zipWith_eq_self (equationsCarried.imp fun _ _ carried => by rw [← carried])]

/-- **A language whose rows carry the declarations their binder names give**, in canonical form: each rule and
equation keeps its sides and carries the canonical form of the declaration the core reads for it at the core's grammar
(`readRewrite`, `readEquation`), none when it reads none. -/
def withReadDeclarations (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map fun rule =>
      { rule with bindings := (readRewrite (canonicalGrammar language) rule).toOption.bind (sourceDeclaration rule) }
    «equations» := language.equations.map fun equation =>
      { equation with
        bindings := (readEquation (canonicalGrammar language) equation).toOption.bind
          fun read => sourceDeclaration (orientedRule equation .forward) (orientedRule read .forward) } }

/-- **Carrying the declarations binder names give keeps every row normalization that reads no declaration**: the
rules and equations a normalization fixes stay fixed with their declarations. -/
theorem withReadDeclarations_rows {normalizeRule : RewriteRule → RewriteRule}
    {normalizeEquation : Equation → Equation}
    (readsRule : ∀ (rule : RewriteRule) (bindings : Option RuleBindingSpec),
      normalizeRule { rule with bindings := bindings } = { normalizeRule rule with bindings := bindings })
    (readsEquation : ∀ (equation : Equation) (bindings : Option RuleBindingSpec),
      normalizeEquation { equation with bindings := bindings } =
        { normalizeEquation equation with bindings := bindings })
    {language : LanguageDef.Source} (rules : language.rewrites.map normalizeRule = language.rewrites)
    (equations : language.equations.map normalizeEquation = language.equations) :
    (withReadDeclarations language).rewrites.map normalizeRule = (withReadDeclarations language).rewrites ∧
      (withReadDeclarations language).equations.map normalizeEquation =
        (withReadDeclarations language).equations := by
  constructor
  · simp only [withReadDeclarations, List.map_map]
    apply List.map_congr_left
    intro rule member
    rw [Function.comp_apply, readsRule, List.map_eq_self_iff.mp rules rule member]
  · simp only [withReadDeclarations, List.map_map]
    apply List.map_congr_left
    intro equation member
    rw [Function.comp_apply, readsEquation, List.map_eq_self_iff.mp equations equation member]

end Mettapedia.OSLF.MeTTaIL.CoreReduction
