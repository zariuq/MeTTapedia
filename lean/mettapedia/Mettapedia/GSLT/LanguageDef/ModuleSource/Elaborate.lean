module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
public import Mettapedia.GSLT.LanguageDef.PositiveInterface
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LexicalNames
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AppliedDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortVocabulary
public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
public import Mettapedia.OSLF.MeTTaIL.Substitution
public import Mettapedia.OSLF.MeTTaIL.CollectionLaws
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.LanguageSortInference
public import Mettapedia.GSLT.LanguageDef.LogicExtension
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

/-!
# Elaborating `.module` into `LanguageDef.Source`

A theory value is an ordered fragment of `ModuleAlgebra.Presentation` entries. Each declaration
carries its origin: the instance that introduced it and its name there. Applying a theory makes
a fresh instance, so two applications are two independent structures, while one `let`-bound
value used twice is one structure. A join is `Presentation.orderedJoin?`: entries with one origin
are identified when they agree, and a join is refused exactly when one origin is declared two
ways or one label names two origins.

A name written `(One)` in an equation or a rewrite is the nullary constructor `One` when the
theory declares one at that point, its own or its base's; otherwise it is a variable. Names are
resolved where they are written, so a later replacement of `One` reaches them.

Equations are anonymous in the format: each instance's equations are its own declarations, so
an equation's label and name carry its instance.

The variables of equations and rewrite rules are sorted as many-sorted logic sorts them: by their
positions. So are the arguments of the relations their premises query: a module declares no relation
signatures, and a relation's argument sorts are those its arguments' positions give, across every
premise that queries it (`LanguageSortInference.inferLanguageSignatures`); an argument at two sorts, at
no position that determines a sort, or read two ways is refused (`Error.relationSort`). Once the grammar
is final and the rows are in the representation of its terms, each equation's and each rule's context
is inferred from the positions of its variables, on its sides and in its premises, its queries read at
the inferred signatures (`SchemaSortInference.inferEquationTypeContext`,
`SchemaSortInference.inferRuleTypeContext`): a declared sort is kept and checked against the positions,
an undeclared variable gets the sort its positions give it, and a row with a variable at positions of
two sorts, at no position that determines a sort, or read two ways is refused (`Error.equationSort`,
`Error.ruleSort`). The elaborated language carries the inferred contexts, and its logic layer
(`LogicExtension.layer`) the inferred signatures as its relation declarations (`inferSorts`,
`elaborateWithLogic`).

`Replacements` replace a constructor and `Exports` may rename a sort; both keep the origin, so a
replaced constructor stays the same declaration for every later join. References follow: a
replaced constructor is rewritten in every equation and rewrite, with its arguments matched by
parameter name, and a binary operation replaced by a bag constructor of its sort collects its
arguments into the bag.

A replacement re-spells an operation and never adds laws: a binary operation becomes a bag only
when it commutes, and a set only when it is also idempotent (`checkFaithful`). The equations that
state a collection constructor's algebra, those of the operation it replaced or its own, become its
declaration, flattening with a unit when one holds (`declareAlgebras`).

A bare collection constructor, `PPar . ps:HashBag(Proc)`, has no application node in the terms of the
language: its terms are bare collections. Rows may spell one as an application to its collection,
`(PPar {P, ...rest})`, as a replacement of a binary operation by a collection constructor does. Once the
representation of every constructor is decided, the rules and equations denote terms in that
representation: each such application is the bare collection (`CoreReduction.unwrapLanguage`), so the
reference step, the sorted theory and the compiler read one representation. An application of a bare
constructor matches no term of the language (`BareCollectionSpelling`).

The rows denote what the core reading of a language reads them as (`represent`). An abstraction slot is eta-long:
`(Lam fn)` at a parameter `^body:[Term -> Term]` is `(Lam ^.fn)`, `fn` a metavariable of sort `Term` under the
slot's binder, and an application `(subst fn arg)` of it applies `^.fn` (`CoreReduction.etaLongLanguage`). A
binder's name used in its body is the binder, its de Bruijn index: in `(PiNu ^x0.(PiOut x0 z))` the first argument
of `PiOut` is `#0`, and `z` is the only metavariable (`CoreReduction.bindNamesLanguage`). Both module readers
retain the names until this lexical read. The innermost binder of a name binds it. A metavariable declared with
the name of an enclosing binder is shadowed in the binder's body and keeps its declaration. An application
of an abstraction, `(subst ^x.p (NQuote q))`, is the substitution it denotes, `[(NQuote q)/#0]p`, and a chain
`(subst (subst ^X.^d.P Q) D)` is nested substitutions (`CoreReduction.explicitSubstLanguage`). A collection
literal is read at the kind of the position it fills: `{(A), (B)}` at a parameter `nodes:HashSet(Node)` is the
set `#{A, B}` (`CollectionLiteralKinds.rekindLanguage`). Sort inference reads the rows so.

Each rule and equation then carries the binding declaration its binder names give, as the core reads it at the inferred
sorts, in checked canonical form (`CheckedBindingRead.install`, `elaborateValue`): none when it is the capture
convention, which a row without a declaration is read by, the declaration itself otherwise. π's restriction exchange
`(PiNu ^x0.(PiNu ^x1.P)) == (PiNu ^x1.(PiNu ^x0.P))` carries the swap of its two binders, and every row of a language
stores a positively checked reading at the actual relation signatures (`ElaboratedRows.elaborate_spec`).
When the source declarations are stored in canonical form, they agree with the standalone core
(`ElaboratedRows.elaborate_declarations`).

`Operations` blocks declare operations over a theory's inductive families, outside its language: a theory value
carries them in order, a join keeps each operation of either side once, and a module's operations are those of its
entry theory (`elaborateOperations`).

A line `priorities left Mul > left Add;` orders the operators of the notation (`PriorityOrder`). It names constructors
of the theory at that point, its own or its base's, and the value carries it by their origins, so it follows a
constructor through replacements and joins. A join has the lines of both sides. Lines which contradict each other are
refused where they come together. The order is outside the language (`elaboratePriorities`).

Facts:
- `joinValues_isSome_iff`: a join succeeds exactly when the two fragments are compatible and the lines of both sides
  give one order;
- `joinEntries_presentation`: a computed join is `Presentation.join`, a pushout over the shared
  entries; `evalExpr_join`: elaborating a join joins the elaborations;
- `joinEntries_self`: a fragment joined with itself is itself, so sharing never duplicates;
- `elaborateReplacement`, `elaborateExport`: replacing a constructor or renaming a sort elaborates through `SignatureInterpretation.SourceInterpretation` (`DerivedSigMor`), keeping every origin;
- `fresh_lt`: every application gets an instance id larger than every earlier one;
- `inferEquationSorts_spec`, `inferRuleSorts_spec`: an elaborated equation or rule carries the
  context inferred for it, over the same grammar and signatures;
- `inferSorts_spec`: an elaborated language's logic layer declares the signatures inferred for it;
- `ElaboratedRows`: an elaborated language's abstraction slots are eta-long, its binder names used in their bodies
  are the binders, its applications are explicit substitutions, its literals are at the kinds of their positions, and
  its rows carry their cores' declarations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleAlgebra (Entry)

/-! ## Builders, for the readers -/

def mkExport (sort : String) (renamed : Option String) : Export := ⟨sort, renamed⟩
def mkReplacement (old : String) (rule : GrammarRule) : Replacement := ⟨old, rule⟩
def mkParam (param : String) (target : Path) : Param := ⟨param, target⟩
def mkTheory (theoryName : String) (params : List Param) (body : Expr) : Theory := ⟨theoryName, params, body⟩
def mkImport (file qualifier : String) : Import := ⟨file, qualifier⟩
def mkModule (imports : List Import) (moduleName : String) (theories : List Theory)
    (entry : Option (Path × List Expr)) : Module := ⟨imports, moduleName, theories, entry⟩
abbrev ModuleData := Module

/-- The one rule of a single-row fragment. -/
def singleRule : List GrammarRule → GrammarRule
  | [rule] => rule
  | _ => { label := "", category := "", params := [], syntaxPattern := [] }

/-! ## Declarations and values -/

/-- Sorts, constructors, equations and rewrites have separate name spaces. -/
inductive Kind where
  | sort | term | equation | rewrite
  deriving DecidableEq, Repr

/-- The instance that introduced a declaration, and the declaration's kind and name there. A sort and a
constructor of one name are two declarations, as in `FoundLayout . FoundLayout ::= …`. -/
structure Origin where
  inst : Nat
  kind : Kind
  name : String
  deriving DecidableEq, Repr

/-- Sorts and constructors share one namespace per kind across a join.
An equation or rewrite belongs to the instance that declared it. Distinct
instances may each have a rule called `Pick`. A diamond sees a declaration
of the common instance just once. -/
inductive LabelKind where
  | sort | term
  | equation (inst : Nat)
  | rewrite (inst : Nat)
  deriving DecidableEq, Repr

def Kind.atInstance (inst : Nat) : Kind → LabelKind
  | .sort => .sort
  | .term => .term
  | .equation => .equation inst
  | .rewrite => .rewrite inst

abbrev Label := LabelKind × String

inductive Decl where
  | sort (declaration : TypeDecl)
  | term (rule : GrammarRule)
  | equation (row : Equation)
  | rewrite (row : RewriteRule)
  deriving DecidableEq

abbrev Item := Entry Origin Label Decl

/-- The instance and ordinal distinguish a repeated directive from one
shared by both arms of a module join. -/
structure LexicalEntry where
  inst : Nat
  ordinal : Nat
  row : PresentationRows.Directive
  deriving DecidableEq, Repr

/-- A theory value: its declarations in order, its exported sorts, and the theories it is an
instance of. -/
structure Value where
  entries : List Item
  exports : List String := []
  instanceOf : List String := []
  /-- Origins that were introduced as binary operations and subsequently
  presented by a collection constructor. Variadic declarations do not acquire
  this authority merely by satisfying their binary associativity instance. -/
  binaryCollections : List Origin := []
  /-- The constructors declared bare (`![bare]`). -/
  declaredBare : List String := []
  /-- The operations its `Operations` blocks declare, which are not part of its language. -/
  operations : List ContextualOperationDeclarations.Operation := []
  lexical : List LexicalEntry := []
  /-- The collection operations in scope for the implicit notation
  of each rule or equation. Both entries use introduction origins. -/
  literalScopes : List (Origin × List Origin) := []
  /-- The lines which order the operators of the notation, by the introduction origins of the
  constructors. They are not part of the language. -/
  priorities : PriorityOrder.Declaration Origin := []

/-- Why a module does not elaborate. -/
inductive Error where
  | unknownName (name : String)
  | unknownTheory (path : Path)
  | arity (theory : String) (expected «given» : Nat)
  | notInstance (theory param : String) (expected : String)
  | collision (witness : Option (Item × Item))
  | replaceMissing (label : String)
  | replaceShape (old new : String)
  | replaceTyping (old new : String)
  | renameMissing (sort : String)
  | importMissing (file : String)
  | noEntry
  | replaceAddsLaws (old new law : String)
  | replaceCollectionBasis (old new : String)
  | replaceAlgebra (old new : String)
  | requiresIndexedAdmission
  | equationSort (equation : String) (reason : EquationSortInference.SortInferenceError)
  | ruleSort (rule : String) (reason : EquationSortInference.SortInferenceError)
  | relationSort (reason : EquationSortInference.SortInferenceError)
  | relationsNotAdmitted
  | binding (reason : Mettapedia.OSLF.MeTTaIL.CoreReduction.Failure)
  | binderArity (fault : BinderArity.Fault)
  | application (reason : String)
  | priorityUnknown (label : String)
  | priorityFault (reason : PriorityOrder.Fault String)

/-- What a refusal of the sorts of variables or relation arguments says. -/
def sortRefusalText : EquationSortInference.SortInferenceError → String
  | .relationIllSorted argument first second =>
      s!"argument {argument.index} of {argument.relation} at arity {argument.arity} stands at positions of two " ++
        s!"sorts, {repr first} and {repr second}"
  | .relationUndetermined argument =>
      s!"no query determines the sort of argument {argument.index} of {argument.relation} at arity {argument.arity}"
  | .relationAmbiguous argument first second =>
      s!"two readings give argument {argument.index} of {argument.relation} at arity {argument.arity} the sorts " ++
        s!"{repr first} and {repr second}"
  | .illSorted name first second => s!"{name} stands at positions of two sorts, {repr first} and {repr second}"
  | .undetermined name => s!"no position of {name} determines its sort"
  | .ambiguous first second => s!"its positions read two ways give its variables {repr first} and {repr second}"

instance : Repr Error where
  reprPrec
    | .unknownName name, _ => s!"unknown name {name}"
    | .unknownTheory path, _ => s!"unknown theory {".".intercalate path}"
    | .arity theory expected «given», _ => s!"{theory} takes {expected} arguments, given {«given»}"
    | .notInstance theory param expected, _ => s!"{theory}: argument {param} is not an instance of {expected}"
    | .collision (some (left, right)), _ =>
        s!"join collision: {repr left.label} from instance {left.origin.inst} ({left.origin.name}) " ++
          s!"against {repr right.label} from instance {right.origin.inst} ({right.origin.name})"
    | .collision none, _ => "join collision"
    | .replaceMissing label, _ => s!"no constructor {label} to replace"
    | .replaceShape old new, _ => s!"cannot map the arguments of {old} onto {new}"
    | .replaceTyping old new, _ =>
        s!"replacing {old} by {new} changes its result sort or argument typing profile"
    | .renameMissing sort, _ => s!"no sort {sort} to export"
    | .importMissing file, _ => s!"import {file} is not available"
    | .noEntry, _ => "the module has no entry theory"
    | .replaceAddsLaws old new law, _ => s!"replacing {old} by {new} would add {law}, which {old} does not have"
    | .replaceAlgebra old new, _ =>
        s!"replacing {old} by {new} changes its declared collection algebra"
    | .replaceCollectionBasis old new, _ =>
        s!"replacing {old} by {new} requires a binary associative operation and a declared unit"
    | .binderArity fault, _ => s!"{fault.row}: declared binder arity {fault.expected}, supplied name count {fault.supplied}"
    | .binding reason, _ => "invalid binding declaration: " ++ repr reason
    | .application reason, _ => "invalid contextual application: " ++ reason
    | .priorityUnknown label, _ => s!"priorities name a constructor {label} that the theory does not have"
    | .priorityFault (.cycle labels), _ =>
        s!"the priorities contradict each other: {", ".intercalate labels} would be tighter than themselves"
    | .priorityFault (.twoSides labels), _ =>
        s!"operators of one level repeat from the left and from the right: {", ".intercalate labels}"
    | .requiresIndexedAdmission, _ => "inductive declarations require the indexed admission route"
    | .equationSort equation (.illSorted name first second), _ =>
        s!"equation {equation}: {name} stands at positions of two sorts, {repr first} and {repr second}"
    | .equationSort equation (.undetermined name), _ =>
        s!"equation {equation}: no position of {name} determines its sort"
    | .equationSort equation (.ambiguous first second), _ =>
        s!"equation {equation}: its sides read at two sorts give its variables {repr first} and {repr second}"
    | .ruleSort rule (.illSorted name first second), _ =>
        s!"rule {rule}: {name} stands at positions of two sorts, {repr first} and {repr second}"
    | .ruleSort rule (.undetermined name), _ =>
        s!"rule {rule}: no position of {name} determines its sort"
    | .ruleSort rule (.ambiguous first second), _ =>
        s!"rule {rule}: its positions read two ways give its variables {repr first} and {repr second}"
    | .equationSort equation reason, _ => s!"equation {equation}: {sortRefusalText reason}"
    | .ruleSort rule reason, _ => s!"rule {rule}: {sortRefusalText reason}"
    | .relationSort reason, _ => sortRefusalText reason
    | .relationsNotAdmitted, _ =>
        "the inferred relation signatures are not an admissible logic program of the language"

/-- Elaboration threads the next instance id. -/
abbrev M := StateT Nat (Except Error)

def fresh : M Nat := modifyGet fun next => (next, next + 1)

theorem fresh_lt (next : Nat) : ∀ result, fresh.run next = .ok result → result.1 = next ∧ result.2 = next + 1 := by
  intro result ran
  simp only [fresh, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq] at ran
  subst ran
  exact ⟨rfl, rfl⟩

/-! ## Joins -/

/-- The first incompatible pair, for the diagnostic. -/
def firstCollision (items : List Item) : Option (Item × Item) :=
  items.findSome? fun first =>
    (items.find? fun second => !ModuleAlgebra.entryCompatible first second).map (first, ·)

/-- Add entries to a fragment, refusing collisions. -/
def joinEntries (first second : List Item) : Except Error (List Item) :=
  match ModuleAlgebra.orderedJoin? first second with
  | some joined => .ok joined
  | none => .error (.collision (firstCollision (first ++ second)))

/-- The present label of a constructor, given by its introduction origin. -/
def presentLabel (entries : List Item) (origin : Origin) : String :=
  ((entries.find? (·.origin == origin)).map (·.label.2)).getD origin.name

/-- Accept lines which give an order. The refusal names the constructors at fault by their present labels. -/
def checkPriorities (entries : List Item) (lines : PriorityOrder.Declaration Origin) : Except Error Unit :=
  match PriorityOrder.fault? lines with
  | none => .ok ()
  | some fault => .error (.priorityFault (fault.map (presentLabel entries)))

theorem checkPriorities_iff (entries : List Item) (lines : PriorityOrder.Declaration Origin) :
    checkPriorities entries lines = .ok () ↔ PriorityOrder.Consistent lines := by
  rw [← PriorityOrder.fault?_eq_none_iff, checkPriorities]
  cases PriorityOrder.fault? lines <;> simp

def joinValues (left right : Value) : Except Error Value := do
  let entries ← joinEntries left.entries right.entries
  let priorities := (left.priorities ++ right.priorities).eraseDups
  checkPriorities entries priorities
  pure { entries, exports := (left.exports ++ right.exports).eraseDups,
         instanceOf := (left.instanceOf ++ right.instanceOf).eraseDups,
         binaryCollections := (left.binaryCollections ++ right.binaryCollections).eraseDups,
         declaredBare := (left.declaredBare ++ right.declaredBare).eraseDups,
         operations := (left.operations ++ right.operations).eraseDups,
         literalScopes := (left.literalScopes ++ right.literalScopes).eraseDups,
         lexical := (left.lexical ++ right.lexical).eraseDups,
         priorities }

/-- A join preserves the notation of every original declaration.
Sharing the declaration along two paths adds no new assignment. -/
theorem literalScopes_join {first second joined : Value}
    (h : joinValues first second = .ok joined) (key : Origin) (owners : List Origin) :
    (key, owners) ∈ joined.literalScopes ↔
      (key, owners) ∈ first.literalScopes ∨ (key, owners) ∈ second.literalScopes := by
  unfold joinValues at h
  cases result : joinEntries first.entries second.entries with
  | error msg => simp [result,bind,Except.bind] at h
  | ok rows =>
    simp only [result, bind, Except.bind, pure, Except.pure] at h
    split at h
    · contradiction
    · cases h
      simp

theorem joinEntries_isSome_iff (first second : List Item) :
    (∃ joined, joinEntries first second = .ok joined) ↔
      ModuleAlgebra.Valid (first.toFinset ∪ second.toFinset) := by
  rw [← ModuleAlgebra.orderedJoin_isSome_iff]
  unfold joinEntries
  cases joined : ModuleAlgebra.orderedJoin? first second with
  | some result => simp
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists]
      intro result refused
      cases refused

/-- **A join succeeds exactly when the two fragments are compatible and the lines of both sides give
one order.** -/
theorem joinValues_isSome_iff (left right : Value) :
    (∃ joined, joinValues left right = .ok joined) ↔
      ModuleAlgebra.Valid (left.entries.toFinset ∪ right.entries.toFinset) ∧
        PriorityOrder.Consistent (left.priorities ++ right.priorities) := by
  have lines : PriorityOrder.Consistent (left.priorities ++ right.priorities) ↔
      PriorityOrder.Consistent (left.priorities ++ right.priorities).eraseDups :=
    PriorityOrder.consistent_congr fun _ => List.mem_eraseDups.symm
  rw [← joinEntries_isSome_iff, lines]
  unfold joinValues
  cases joined : joinEntries left.entries right.entries with
  | ok entries =>
    rw [← checkPriorities_iff entries]
    simp only [bind, Except.bind, pure, Except.pure]
    cases checkPriorities entries (left.priorities ++ right.priorities).eraseDups <;> simp
  | error failure => simp [bind, Except.bind]

/-- **A computed join is the presentation join**, whose square is a pushout over the shared
entries (`ModuleAlgebra.join_isPushout`). -/
theorem joinEntries_presentation (first second joined : List Item)
    (validFirst : ModuleAlgebra.Valid first.toFinset) (validSecond : ModuleAlgebra.Valid second.toFinset)
    (computed : joinEntries first second = .ok joined) :
    ∃ result, ModuleAlgebra.join ⟨first.toFinset, validFirst⟩ ⟨second.toFinset, validSecond⟩ = some result ∧
      result.val = joined.toFinset := by
  have ordered : ModuleAlgebra.orderedJoin? first second = some joined := by
    unfold joinEntries at computed
    cases found : ModuleAlgebra.orderedJoin? first second with
    | some result => rw [found] at computed; cases computed; rfl
    | none => rw [found] at computed; cases computed
  have agrees := ModuleAlgebra.orderedJoin_agrees first second
  rw [ordered, Option.bind_some] at agrees
  have union : joined.toFinset = first.toFinset ∪ second.toFinset := by
    simpa only [ModuleAlgebra.orderedJoin?, List.toFinset_append] using
      ModuleAlgebra.orderedCheck_toFinset (first ++ second) joined ordered
  have valid : ModuleAlgebra.Valid joined.toFinset := by
    have isSome := (ModuleAlgebra.orderedJoin_isSome_iff first second).mp (by simp [ordered])
    rwa [union]
  refine ⟨⟨joined.toFinset, valid⟩, ?_, rfl⟩
  show ModuleAlgebra.check (first.toFinset ∪ second.toFinset) = _
  rw [← union]
  simp [ModuleAlgebra.check, valid]

/-- Inserting an entry already present in a compatible fragment changes nothing. -/
theorem insert_member (kept : List Item) (accepted : List.AllCompatible ModuleAlgebra.entryCompatible kept)
    (entry : Item) (member : entry ∈ kept) :
    List.insertCompatible? ModuleAlgebra.entryCompatible entry kept = some kept := by
  induction kept with
  | nil => cases member
  | cons first rest ih =>
    by_cases same : entry = first
    · simp [List.insertCompatible?, same]
    · have inRest : entry ∈ rest := by
        rcases List.mem_cons.mp member with equal | inside
        · exact absurd equal same
        · exact inside
      have compatible : ModuleAlgebra.entryCompatible first entry = true :=
        accepted first (by simp) entry (by simp [inRest])
      have later := ih (accepted.mono (fun item inside => by simp [inside])) inRest
      simp [List.insertCompatible?, same, compatible, later]

/-- Adding entries that are all present changes nothing. -/
theorem union_members (kept : List Item) (accepted : List.AllCompatible ModuleAlgebra.entryCompatible kept) :
    ∀ incoming : List Item, (∀ entry ∈ incoming, entry ∈ kept) →
      List.unionCompatible? ModuleAlgebra.entryCompatible kept incoming = some kept
  | [], _ => rfl
  | entry :: rest, inside => by
    simp only [List.unionCompatible?, insert_member kept accepted entry (inside entry (by simp)),
      Option.bind_eq_bind, Option.bind_some]
    exact union_members kept accepted rest (fun other member => inside other (by simp [member]))

/-- A checked fragment is compatible. -/
theorem checked_allCompatible (items : List Item) (checked : ModuleAlgebra.orderedCheck? items = some items) :
    List.AllCompatible ModuleAlgebra.entryCompatible items :=
  List.unionCompatible?_allCompatible _ ModuleAlgebra.entryCompatible_self ModuleAlgebra.entryCompatible_symm
    [] items items (by simp) checked

/-- **Sharing never duplicates**: a checked fragment joined with itself is itself. -/
theorem joinEntries_self (items : List Item) (checked : ModuleAlgebra.orderedCheck? items = some items) :
    joinEntries items items = .ok items := by
  have joined : ModuleAlgebra.orderedJoin? items items = some items := by
    unfold ModuleAlgebra.orderedJoin? ModuleAlgebra.orderedCheck? at *
    rw [List.unionCompatible?_append, checked, Option.bind_some]
    exact union_members items (checked_allCompatible items checked) items (fun _ member => member)
  simp [joinEntries, joined]

/-! ## Renaming a sort and replacing a constructor (via `SignatureInterpretation`) -/

export SignatureInterpretation (renameName renameType renameParam paramName namedArguments?)

/-- The declaration-derived parameter type and its required term form.
Binder display names do not alter either component. -/
def compatibleParameter? (old new : TermParam) : Bool :=
  let sameForm := match old, new with
    | .simple _ _, .simple _ _ => true
    | .abstractionNamed _ _ _, .abstractionNamed _ _ _ => true
    | .multiAbstractionNamed _ _ _, .multiAbstractionNamed _ _ _ => true
    | _, _ => false
  sameForm && (WellSorted.parameterType? old).isSome &&
    WellSorted.parameterType? old == WellSorted.parameterType? new

/-- Constructor replacement keeps its result sort. Named arguments keep
their types and binding forms; binary collection packing has a homogeneous
carrier. Sort renaming is the separate `Exports` operation. -/
def checkReplacementTyping (old new : GrammarRule) : Bool :=
  (SignatureInterpretation.buildReplacementPlan old new).isSome

/-- `(op x y) == (op y x)`: the binary constructor `op` commutes. -/
def statesCommutative (op : String) (left right : Pattern) : Bool :=
  match left, right with
  | .apply first [.fvar x, .fvar y], .apply second [.fvar y', .fvar x'] =>
      first == op && second == op && x != y && x == x' && y == y'
  | _, _ => false

/-- `(op x x) == x`: the binary constructor `op` is idempotent. -/
def statesIdempotent (op : String) (left right : Pattern) : Bool :=
  match left, right with
  | .apply head [.fvar x, .fvar x'], .fvar x'' => head == op && x == x' && x == x''
  | _, _ => false

/-- Whether some premise-free equation of a value states `law` of `op`, either way round. -/
def holdsOf (value : Value) (law : String → Pattern → Pattern → Bool) (op : String) : Bool :=
  value.entries.any fun item => match item.body with
    | .equation row => row.premises.isEmpty && (law op row.left row.right || law op row.right row.left)
    | _ => false

/-- Binary associativity in the source operation, before collection lowering. -/
def statesBinaryAssociative (op : String) (left right : Pattern) : Bool :=
  match left, right with
  | .apply a [.apply b [.fvar x, .fvar y], .fvar z],
      .apply c [.fvar x', .apply d [.fvar y', .fvar z']] =>
      a == op && b == op && c == op && d == op &&
        x == x' && y == y' && z == z' && decide [x, y, z].Nodup
  | _, _ => false

/-- A named left or right unit of the source binary operation. -/
def binaryUnit (op : String) (left right : Pattern) : Option (String × Bool) :=
  match left, right with
  | .apply head [.fvar x, .apply unit []], .fvar x' =>
      if head == op && x == x' then some (unit, false) else none
  | .apply head [.apply unit [], .fvar x], .fvar x' =>
      if head == op && x == x' then some (unit, true) else none
  | _, _ => none

def binaryUnits (value : Value) (op : String) : List (String × Bool) :=
  value.entries.flatMap fun item => match item.body with
    | .equation row =>
        if row.premises.isEmpty then
          (binaryUnit op row.left row.right).toList ++
            (binaryUnit op row.right row.left).toList
        else []
    | _ => []

/-- An unrestricted finite collection needs an empty value as well as a
binary operation. A source semigroup alone cannot authorize that extension. -/
def binaryFoldReady (value : Value) (op : String) : Bool :=
  let units := binaryUnits value op
  holdsOf value statesBinaryAssociative op && units.any fun candidate =>
    units.any fun other => candidate.1 == other.1 && candidate.2 != other.2 ||
      holdsOf value statesCommutative op

/-- Algebra units are constructor references. They follow the same symbol
action as term occurrences, while the declaration's other fields remain. -/
abbrev renameUnitReferences := SignatureInterpretation.renameUnitInAlgebra

/-- A change of name for a collection preserves its declared algebra,
including the name of its unit in the receiving grammar. A binary operation becomes a bag
constructor only when it commutes, and a set constructor only when it is also idempotent, because
those collections quotient out exactly that. -/
def checkFaithful (value : Value) (old : GrammarRule) (new : GrammarRule) : Except Error Unit := do
  match collectionParameterKind old,
      collectionParameterKind new with
  | some first, some second =>
      unless first == second do throw (.replaceShape old.label new.label)
      unless (renameUnitReferences old.label new.label new).algebra? =
          (renameUnitReferences old.label new.label old).algebra? do
        throw (.replaceAlgebra old.label new.label)
  | _, _ => pure ()
  match new.params with
  | [.simple _ (.collection kind _)] =>
      if 2 ≤ old.params.length then
        if (kind == .hashBag || kind == .hashSet) && !holdsOf value statesCommutative old.label then
          .error (.replaceAddsLaws old.label new.label "commutativity")
        else if kind == .hashSet && !holdsOf value statesIdempotent old.label then
          .error (.replaceAddsLaws old.label new.label "idempotence")
        else .ok ()
      else .ok ()
  | _ => .ok ()
  if (collectionParameterKind new).isSome &&
      (collectionParameterKind old).isNone then
    unless old.params.length == 2 && binaryFoldReady value old.label do
      throw (.replaceCollectionBasis old.label new.label)

theorem checkFaithful_algebra {value : Value} {old new : GrammarRule} (kind : CollType)
    (source : collectionParameterKind old = some kind)
    (target : collectionParameterKind new = some kind)
    (ok : checkFaithful value old new = .ok ()) :
    (renameUnitReferences old.label new.label new).algebra? =
      (renameUnitReferences old.label new.label old).algebra? := by
  by_contra changed
  simp [checkFaithful,source,target,changed,bind,Except.bind,pure,Except.pure,throw] at ok

/-! ## Blocks -/

/-- Re-admit a fragment after renaming or replacing. -/
def recheck (items : List Item) : Except Error (List Item) :=
  match ModuleAlgebra.orderedCheck? items with
  | some checked => .ok checked
  | none => .error (.collision (firstCollision items))

def newItem (inst : Nat) (kind : Kind) (name : String) (body : Decl) : Item :=
  ⟨⟨inst, kind, name⟩, (kind.atInstance inst, name), body⟩

def Decl.occurrences : Decl → ConstructorOccurrences.Uses
  | .equation e => ConstructorOccurrences.clause e.premises e.left e.right e.bindings
  | .rewrite r => ConstructorOccurrences.clause r.premises r.left r.right r.bindings
  | .sort _ | .term _ => []

def Decl.hasBindings : Decl → Bool
  | .equation e => e.bindings.isSome
  | .rewrite r => r.bindings.isSome
  | .sort _ | .term _ => false

/-- Extract the declared `GrammarRule`s from a `Value`'s entries in order. -/
def termRules (entries : List Item) : List GrammarRule :=
  entries.filterMap fun item => match item.body with
    | .term rule => some rule
    | _ => none

/-- Lift a `SignatureInterpretation.FormationError` to `ModuleSource.Error.arity`. -/
def liftFormationError (e : SignatureInterpretation.FormationError) : Error :=
  .arity e.1 e.2.1 e.2.2

/-- Map a single `Item` through a sort-renaming `SourceInterpretation`. -/
def applyRenameItem {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SignatureInterpretation.SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (old target : String) (item : Item) : Except Error Item := do
  let label : Label := match item.label with
    | (.sort, name) => (.sort, I.sortNameMap name)
    | other => other
  match item.body with
  | .sort decl =>
      return { item with label, body := .sort { decl with name := I.sortNameMap decl.name } }
  | .term rule =>
      return { item with label, body := .term (SignatureInterpretation.renameGrammarRuleSort old target rule) }
  | .equation e =>
      match I.applyEquation e with
      | .error fe => .error (liftFormationError fe)
      | .ok (e', _) => return { item with label, body := .equation e' }
  | .rewrite r =>
      match I.applyRewriteRule r with
      | .error fe => .error (liftFormationError fe)
      | .ok (r', _) => return { item with label, body := .rewrite r' }

/-- An export row elaborated through `SignatureInterpretation.SourceInterpretation.ofRename`.
A theory's exports are the sorts of the language it exports: a sort it has not declared is declared
by its export, as the module algebra's `Exports` builder declares the exported categories.
Renaming on export requires the sort to exist and checks whole-signature arity formation. -/
def elaborateExport (inst : Nat) (value : Value) (row : Export) : Except Error Value := do
  match row.renamed with
  | none =>
      if value.entries.any (·.label == (.sort, row.sort)) then
        pure { value with exports := value.exports ++ [row.sort] }
      else
        let entries ← joinEntries value.entries [newItem inst .sort row.sort (.sort (TypeDecl.plain row.sort))]
        pure { value with entries, exports := value.exports ++ [row.sort] }
  | some target =>
      unless value.entries.any (·.label == (.sort, row.sort)) do throw (.renameMissing row.sort)
      let rules := termRules value.entries
      let interp := SignatureInterpretation.SourceInterpretation.ofRename rules row.sort target
      let mapped ← value.entries.mapM (applyRenameItem interp row.sort target)
      let entries ← recheck mapped
      pure { value with
        entries
        exports := value.exports.map (renameName row.sort target) ++ [target] }

/-- Map a single `Item` through a `SourceInterpretation` for a replacement step. -/
def applyReplacementItem {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SignatureInterpretation.SourceInterpretation srcRules tgtRules srcArities tgtArities)
    (row : Replacement) (item : Item) : Except Error (Item × Bool) :=
  if item.label = (.term, row.old) then
    .ok ({ item with
      label := (.term, row.rule.label)
      body := .term (renameUnitReferences row.old row.rule.label row.rule) }, true)
  else
    match item.body with
    | .sort _ => .ok (item, true)
    | .term rule =>
        .ok ({ item with body := .term (renameUnitReferences row.old row.rule.label rule) }, true)
    | .equation e =>
        match I.applyEquation e with
        | .error fe => .error (liftFormationError fe)
        | .ok (e', retained) => .ok ({ item with body := .equation e' }, retained)
    | .rewrite r =>
        match I.applyRewriteRule r with
        | .error fe => .error (liftFormationError fe)
        | .ok (r', retained) => .ok ({ item with body := .rewrite r' }, retained)

/-- Unified `DerivedSigMor`-backed replacement elaboration. Checks whole-signature arity
formation, parameter typing/packing via `buildReplacementPlan`, faithfulness, binding
occurrence relocation, and fragment admissibility. -/
def elaborateReplacement (value : Value) (row : Replacement) : Except Error Value :=
  match value.entries.find? (·.label == (.term, row.old)) with
  | none => .error (.replaceMissing row.old)
  | some found =>
      match found.body with
      | .term oldRule =>
          let rules := termRules value.entries
          if oldRule.label = row.old then
            if hMatch : ∀ (idx : Fin rules.length), (rules.get idx).label = oldRule.label → rules.get idx = oldRule then
              if hFresh : ∀ r ∈ rules, r.label = row.rule.label → r.label = oldRule.label then
                if hPresent : (oldRule.label, oldRule.params.length) ∈ SignatureInterpretation.declaredArities rules then
                  match SignatureInterpretation.buildReplacementPlan oldRule row.rule with
                  | none =>
                      let hasShape :=
                        namedArguments? oldRule row.rule ||
                          match row.rule.params with
                          | [.simple _ (.collection _ (.base elem))] =>
                              oldRule.params.all fun param => match param with
                                | .simple _ (.base s) => s == elem
                                | _ => false
                          | _ => false
                      if hasShape then .error (.replaceTyping row.old row.rule.label)
                      else .error (.replaceShape row.old row.rule.label)
                  | some plan =>
                      match checkFaithful value oldRule row.rule with
                      | .error err => .error err
                      | .ok () =>
                          let interp := SignatureInterpretation.SourceInterpretation.ofReplacement
                            rules oldRule row.rule plan hMatch hPresent hFresh
                          match value.entries.mapM (applyReplacementItem interp row) with
                          | .error err => .error err
                          | .ok mapped =>
                              if mapped.all Prod.snd then
                                match recheck (mapped.map Prod.fst) with
                                | .error err => .error err
                                | .ok entries =>
                                    let binaryCollections :=
                                      match plan with
                                      | .pack _ _ _ _ _ _ _ _ => found.origin :: value.binaryCollections
                                      | .permute _ _ _ _ _ _ _ _ _ _ _ => value.binaryCollections
                                    .ok { value with entries, binaryCollections }
                              else
                                .error (.replaceShape row.old row.rule.label)
                else .error (.replaceMissing row.old)
              else .error (.collision (firstCollision value.entries))
            else .error (.collision (firstCollision value.entries))
          else .error (.replaceMissing row.old)
      | _ => .error (.replaceMissing row.old)

/-- The nullary constructors a value declares. -/
def nullaries (value : Value) : List String :=
  value.entries.filterMap fun item => match item.body with
    | .term rule => if rule.params.isEmpty && Pattern.literalHead rule.label == rule.label then some rule.label else none
    | _ => none

namespace Lexical

def rewrite (v : Value) := readRule (nullaries v)

def equation (v : Value) (e : Equation) : Equation :=
  let r := readRuleAt (nullaries v) .equation (ReplacementOccurrences.asRule e)
  ⟨r.name,r.typeContext,r.premises,r.left,r.right,r.bindings⟩

namespace Collections

/-- Snapshot the carrier signature before subsequent blocks, joins
or replacements. A named argument of collection type is structural.
Only literal endpoints themselves can ask to disambiguate two
unmarked operations at the same result sort. -/
structure Carrier where
  id : Origin
  category : String
  kind : CollType
  element : TypeExpr
  marked : Bool

def carriers (v : Value) : List Carrier :=
  v.entries.filterMap fun i => do
    let .term r := i.body | none
    let [.simple _ (.collection k t)] := r.bareParams | none
    return ⟨i.origin, r.category, k, t, v.declaredBare.contains r.label⟩

def literalRoot (k : CollType) : Pattern → Bool
  | .collection j .. => k == j
  | _ => false

def endpoint (k : CollType) : Decl → Bool
  | .rewrite r => literalRoot k r.left || literalRoot k r.right
  | .equation e => literalRoot k e.left || literalRoot k e.right
  | _ => false

def visible (cs : List Carrier) (row : Decl) (c : Carrier) : Bool :=
  c.marked ||
    (!(cs.any fun d => d.marked && d.kind == c.kind && d.category == c.category) &&
      (endpoint c.kind row ||
        !(cs.any fun d => d.id != c.id && d.kind == c.kind && d.category == c.category)))

def scopes (v : Value) (rows : List Item) : List (Origin × List Origin) :=
  let cs := carriers v
  if cs.isEmpty then v.literalScopes else
    v.literalScopes ++ rows.map fun i =>
      (i.origin, (cs.filter (visible cs i.body)).map Carrier.id)

theorem marked_visible (cs : List Carrier) (row : Decl) (c : Carrier) (h : c.marked) :
    visible cs row c := by simp [visible,h]

theorem shadowed {cs : List Carrier} {c d : Carrier} (row : Decl) (plain : c.marked = false)
    (present : d ∈ cs) (explicit : d.marked) (kind : d.kind = c.kind)
    (category : d.category = c.category) : visible cs row c = false := by
  have priority : cs.any fun e => e.marked && e.kind == c.kind && e.category == c.category :=
    List.any_eq_true.mpr ⟨d,present,by simp [explicit,kind,category]⟩
  simp [visible,plain,priority]

/-- A mark at a different result sort cannot displace the only operation
of the expected type. In particular this applies under a binder. -/
theorem unique_visible {cs : List Carrier} {c : Carrier} (row : Decl)
    (only : ∀ d ∈ cs, d.kind = c.kind → d.category = c.category → d = c) :
    visible cs row c := by
  by_cases h : c.marked
  · exact marked_visible cs row c h
  have clear : ¬cs.any fun d => d.marked && d.kind == c.kind && d.category == c.category := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨d,mem,⟨mark,k⟩,s⟩
    exact h ((only d mem k s) ▸ mark)
  have single : ¬cs.any fun d => d.id != c.id && d.kind == c.kind && d.category == c.category := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rintro ⟨d,mem,⟨ne,k⟩,s⟩
    exact ne (congrArg Carrier.id (only d mem k s))
  simp [visible,clear,single]

end Collections

end Lexical

/-- The origins of the constructors which a priorities line names. -/
def resolveLine (entries : List Item) (line : PriorityOrder.Line String) :
    Except Error (PriorityOrder.Line Origin) :=
  line.mapM fun group => do
    let members ← group.members.mapM fun label =>
      match entries.find? (·.label == (.term, label)) with
      | some found => pure found.origin
      | none => throw (.priorityUnknown label)
    pure ⟨group.side, members⟩

/-- Add the lines of a block, once its constructors are declared. -/
def addPriorities (value : Value) (lines : List (PriorityOrder.Line String)) : Except Error Value := do
  let fresh ← lines.mapM (resolveLine value.entries)
  let priorities := (value.priorities ++ fresh).eraseDups
  checkPriorities value.entries priorities
  pure { value with priorities }

def applyBlock (inst : Nat) (value : Value) : Block → Except Error Value
  | .types declarations =>
    add (declarations.map fun declaration => newItem inst .sort declaration.name (.sort declaration))
  | .terms rules bare lines => do
      let value ← add (rules.map fun rule => newItem inst .term rule.label (.term rule))
      order lines { value with declaredBare := value.declaredBare ++ bare }
  | .presentation rows => do
      let fresh := rows.filterMap PresentationRows.Row.rule?
      let value ← add (fresh.map fun rule => newItem inst .term rule.label (.term rule))
      let start := value.lexical.countP (fun e => e.inst == inst)
      let declarations := (rows.filterMap PresentationRows.Row.directive?).zipIdx.map fun (d, i) =>
        LexicalEntry.mk inst (start+i) d
      order (rows.filterMap PresentationRows.Row.priorities?) { value with
        declaredBare := value.declaredBare ++ rows.filterMap PresentationRows.Row.bare?
        lexical := value.lexical ++ declarations }
  | .equations rows => declare (rows.map fun row =>
      let label := s!"{row.name}@{inst}"
      newItem inst .equation row.name (.equation (Lexical.equation value { row with name := label })))
  | .rewrites rows => declare (rows.map fun row =>
      newItem inst .rewrite row.name (.rewrite (Lexical.rewrite value row)))
  | .exports rows => rows.foldlM (elaborateExport inst) value
  | .replacements rows => rows.foldlM elaborateReplacement value
  | .inductives _ => .error .requiresIndexedAdmission
  | .operations rows => pure { value with operations := value.operations ++ rows }
where
  add (fresh : List Item) : Except Error Value := do
    let entries ← joinEntries value.entries fresh
    pure { value with entries }
  declare (fresh : List Item) : Except Error Value := do
    let entries ← joinEntries value.entries fresh
    pure { value with entries, literalScopes := Lexical.Collections.scopes value fresh }
  order : List (PriorityOrder.Line String) → Value → Except Error Value
    | [], value => pure value
    | lines, value => addPriorities value lines

/-! ## Theories and modules -/

/-- A parameter remembers the theory resolved in the declaring lexical
scope, including how to open its own formal parameters. -/
structure Formal where
  param : String
  target : String
  instantiate : M Value

/-- A theory ready to apply with its canonical name, parameters and body. -/
structure Closure where
  name : String
  formals : List Formal
  run : List Value → M Value

def Closure.params (c : Closure) : List (String × String) :=
  c.formals.map fun p => (p.param,p.target)

/-- Open the formal parameters in declaration order, then run the
ordinary closure on those values. Each formal was captured when its
theory was looked up, even if a different module now imports it. -/
def Closure.generic (c : Closure) : M Value := do
  let args ← c.formals.mapM Formal.instantiate
  c.run args

/-- What names mean while a theory body is elaborated. -/
structure Scope where
  theories : List (Path × Closure)
  values : List (String × Value) := []

def lookupTheory (scope : Scope) (path : Path) : Except Error Closure :=
  match scope.theories.find? (·.1 == path) with
  | some entry => .ok entry.2
  | none => .error (.unknownTheory path)

def liftExcept {α : Type} (result : Except Error α) : M α := StateT.lift result

mutual

def evalExpr (scope : Scope) (inst : Nat) : Expr → M Value
  | .ref name =>
      match scope.values.find? (·.1 == name) with
      | some entry => pure entry.2
      | none => throw (.unknownName name)
  | .apply path args => do
      let closure ← liftExcept (lookupTheory scope path)
      let values ← evalList scope inst args
      closure.run values
  | .join left right => do
      let first ← evalExpr scope inst left
      let second ← evalExpr scope inst right
      liftExcept (joinValues first second)
  | .extend base blocks => do
      let start ← match base with
        | some expr => evalExpr scope inst expr
        | none => pure { entries := [] }
      liftExcept (blocks.foldlM (applyBlock inst) start)
  | .letIn name value body => do
      let bound ← evalExpr scope inst value
      evalExpr { scope with values := (name, bound) :: scope.values } inst body

def evalList (scope : Scope) (inst : Nat) : List Expr → M (List Value)
  | [] => pure []
  | expr :: rest => do
      let head ← evalExpr scope inst expr
      let tail ← evalList scope inst rest
      pure (head :: tail)

end

/-- **Elaborating a join joins the elaborations**, in order, threading instance ids. -/
theorem evalExpr_join (scope : Scope) (inst : Nat) (left right : Expr) (next : Nat) :
    (evalExpr scope inst (.join left right)).run next =
      ((evalExpr scope inst left).run next).bind fun (first, afterLeft) =>
        ((evalExpr scope inst right).run afterLeft).bind fun (second, afterRight) =>
          (joinValues first second).map (·, afterRight) := by
  simp only [evalExpr, liftExcept, StateT.run, bind, StateT.bind, StateT.lift]
  cases (evalExpr scope inst left next) with
  | error failure => rfl
  | ok pair =>
    cases (evalExpr scope inst right pair.2) with
    | error failure => rfl
    | ok second =>
      simp only [Except.bind]
      cases (joinValues pair.1 second.1) <;> rfl

/-! ## Collection algebras

A constructor whose single parameter is a collection of its own sort carries its algebra as a
declaration (`GrammarRule.algebra?`): flattening, with the singleton law, and optionally a unit. A
module states that algebra as equations, those of the operation a bag replaced or those written for
the collection constructor itself. Those equations become the declaration and leave the equations;
an unordered collection's own laws already permute its elements. -/

/-- The elements of a collection written as the argument of the constructor `label`. -/
def elementsUnder (label : String) : Pattern → Option (List Pattern)
  | .apply head [.collection _ elements none] => if head == label then some elements else none
  | _ => none

/-- The names of a list of variables. -/
def variableNames : List Pattern → Option (List String)
  | [] => some []
  | .fvar name :: rest => (variableNames rest).map (name :: ·)
  | _ => none

/-- `{{x, y}, z}`, `{x, {y, z}}` or `{x, y, z}` under `label`, as the names `[x, y, z]` and which
of the three it is. -/
def threeShape (label : String) (pattern : Pattern) : Option (Nat × List String) :=
  match elementsUnder label pattern with
  | some [inner, .fvar z] =>
      match (elementsUnder label inner).bind variableNames with
      | some [x, y] => some (0, [x, y, z])
      | _ => none
  | some [.fvar x, inner] =>
      match (elementsUnder label inner).bind variableNames with
      | some [y, z] => some (1, [x, y, z])
      | _ => none
  | some elements =>
      match variableNames elements with
      | some [x, y, z] => some (2, [x, y, z])
      | _ => none
  | none => none

/-- Two different shapes of three distinct variables in one order: associativity, or flattening. -/
def statesFlatten (label : String) (left right : Pattern) : Bool :=
  match threeShape label left, threeShape label right with
  | some (first, names), some (second, names') => first != second && names == names' && names.Nodup
  | _, _ => false

/-- `{x, u} == x` (`some (u, false)`) or `{u, x} == x` (`some (u, true)`) under `label`. -/
def statesUnit (label : String) (left right : Pattern) : Option (String × Bool) :=
  match elementsUnder label left, right with
  | some [.fvar x, .apply unit []], .fvar x' => if x == x' then some (unit, false) else none
  | some [.apply unit [], .fvar x], .fvar x' => if x == x' then some (unit, true) else none
  | _, _ => none

/-- `{x} == x` under `label`. -/
def statesSingleton (label : String) (left right : Pattern) : Bool :=
  match elementsUnder label left, right with
  | some [.fvar x], .fvar x' => x == x'
  | _, _ => false

/-- `{x, y} == {y, x}` under `label`. -/
def statesCommuting (label : String) (left right : Pattern) : Bool :=
  match elementsUnder label left, elementsUnder label right with
  | some [.fvar x, .fvar y], some [.fvar y', .fvar x'] => x != y && x == x' && y == y'
  | _, _ => false

/-- A law either way round. -/
def eitherWay (law : Pattern → Pattern → Bool) (row : Equation) : Bool :=
  law row.left row.right || law row.right row.left

/-- The units an equation states, either way round. -/
def unitsOf (label : String) (row : Equation) : List (String × Bool) :=
  (statesUnit label row.left row.right).toList ++ (statesUnit label row.right row.left).toList

/-- The kind of a bare collection constructor of its own sort. -/
def ownKind (rule : GrammarRule) : Option CollType :=
  match rule.bareParams with
  | [.simple _ (.collection kind (.base element))] => if element == rule.category then some kind else none
  | _ => none

/-- A candidate fold algebra read from the translated binary equations.
This recognizer alone does not authorize interpreting an arbitrary variadic
constructor as a fold: extraction also requires its binary source origin.
Unit and singleton equations remain explicit because the standard collection
normalizer does not itself remove their outer wrappers. -/
def statedAlgebra (equations : List Equation) (rule : GrammarRule) : Option (CollectionAlgebra × (Equation → Bool)) := do
  let kind ← ownKind rule
  let free := equations.filter (·.premises.isEmpty)
  guard (free.any (eitherWay (statesFlatten rule.label)))
  let unordered := kind == .hashBag || kind == .hashSet
  let stated := free.flatMap (unitsOf rule.label)
  let unit? : Option String :=
    match stated.head? with
    | some (unit, _) =>
        if stated.all (·.1 == unit) && (unordered || (stated.any (·.2) && stated.any (!·.2))) then some unit
        else none
    | none => none
  let replaced (row : Equation) : Bool :=
    row.premises.isEmpty &&
      (eitherWay (statesFlatten rule.label) row ||
        (unordered && eitherWay (statesCommuting rule.label) row))
  return (⟨true, unit?⟩, replaced)

/-- An inferred collection algebra requires a binary replacement origin,
a unit for the empty fold, and one constructor of its kind. Other source
equations remain explicit. Existing algebra declarations are retained. -/
def extractAlgebra (language : LanguageDef.Source) (binaryLabels : List String)
    (current : LanguageDef.Source) (rule : GrammarRule) : LanguageDef.Source :=
    if rule.algebra?.isSome || !uniqueCollectionKind language rule ||
        !binaryLabels.contains rule.label then current
    else match statedAlgebra current.equations rule with
      | some (algebra, replaced) =>
          if algebra.unit.isSome then
            { current with
              terms := current.terms.map fun other =>
                if other.label == rule.label then { other with algebra? := some algebra } else other
              equations := current.equations.filter (!replaced ·) }
          else current
      | none => current

def declareAlgebras (language : LanguageDef.Source) (binaryLabels : List String := []) : LanguageDef.Source :=
  language.terms.foldl (extractAlgebra language binaryLabels) language

/-- A value's declarations in order, before nullary names are resolved. -/
def flattenRaw (name : String) (value : Value) : LanguageDef.Source where
  name := name
  types := value.entries.filterMap fun item => match item.body with
    | .sort declaration => some declaration | _ => none
  terms := value.entries.filterMap fun item => match item.body with
    | .term rule => some rule | _ => none
  equations := value.entries.filterMap fun item => match item.body with
    | .equation row => some row | _ => none
  rewrites := value.entries.filterMap fun item => match item.body with
    | .rewrite row => some row | _ => none

/-- The replaced binary origins represented by collection declarations. -/
def binaryCollectionLabels (value : Value) : List String :=
  value.entries.filterMap fun item =>
    if value.binaryCollections.contains item.origin then
      match item.body with
      | .term rule => some rule.label
      | _ => none
    else none

/-- The base sorts a type mentions. -/
def baseSorts : TypeExpr → List String
  | .base name => [name]
  | .arrow domain codomain => baseSorts domain ++ baseSorts codomain
  | .multiBinder body => baseSorts body
  | .collection _ element => baseSorts element

/-- Result categories introduce sorts in declaration order. The
labelled BNF token categories are available at their first use. -/
def implicitSorts := SortVocabulary.inferred

/-- **Declared representations are kept**: a constructor declared bare (`![bare]`) keeps its bare collections, where
the shared-carrier protection would keep its label. The protection is for constructors whose representation a module
does not state. -/
def keepDeclaredBare (declared : List String) (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with terms := language.terms.map fun rule =>
      if declared.contains rule.label then { rule with collectionRepresentation := .bare } else rule }

/-- The grammatical signature used to extract collection laws. Concrete
token declarations contribute their carriers and precedence levels project
to their declared base categories before comparing carrier representations. -/
def presentationGrammar (name : String) (value : Value) : LanguageDef.Source :=
  let raw := flattenRaw name value
  if value.lexical.isEmpty then raw else
    let ds := value.lexical.map LexicalEntry.row
    let additional := (PresentationRows.tokens ds).filter (fun n => !raw.types.any (·.name == n))
    { raw with terms := raw.terms.map (PresentationRows.projectRule ds),
               types := raw.types ++ additional.map fun n => ⟨n,.tokenRaw⟩ }

/-- Preserve each written constructor until the carrier choices have
been read. Algebra extraction and implicit sorts are shared by the
annotated and underlying presentations. -/
def presented (name : String) (value : Value) : LanguageDef.Source :=
  let binaryLabels := binaryCollectionLabels value
  let projected := presentationGrammar name value
  let language := declareAlgebras
    (keepDeclaredBare value.declaredBare (retainSharedCollectionLabels projected binaryLabels))
    binaryLabels
  { language with «types» := language.types ++ implicitSorts language }

/-- The core reading projects named collection constructors to literals. -/
def flatten (name : String) (value : Value) : LanguageDef.Source :=
  Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapLanguage (presented name value)

/-- Normalize a presentation with its constructors as the core declares them
(`CoreReduction.canonicalGrammar`: a binder over a curried type is a single-name abstraction), with every abstraction
slot eta-long, a metavariable filling one whole the body metavariable under the slot's binders
(`CoreReduction.etaLongLanguage`), then every binder's name used in its body the binder
(`CoreReduction.bindNamesLanguage`), then every application of an abstraction the substitution it denotes
(`CoreReduction.explicitSubstLanguage`), then every collection literal at the kind of the position it fills
(`CollectionLiteralKinds.rekindLanguage`). Sort inference reads this language, and the core reads its grammar as it
stands. -/
def normalizeSyntax (language : LanguageDef.Source) : LanguageDef.Source :=
  CollectionLiteralKinds.rekindLanguage
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubstLanguage
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNamesLanguage
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.etaLongLanguage
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar language))))

def represent (name : String) (value : Value) : LanguageDef.Source :=
  normalizeSyntax (flatten name value)

/-- **One equation with the sorts of its variables**, inferred from their positions, its queries read at the
relation signatures (`SchemaSortInference.inferEquationTypeContext`): a declared sort is kept and checked, an
undeclared variable gets the sort its positions give it, and an equation whose variables have no unique sort is
refused by its name. -/
def inferEquationSort (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (equation : Equation) :
    Except Error Equation :=
  match SchemaSortInference.inferEquationTypeContext language signatures equation with
  | .ok context => .ok { equation with typeContext := context }
  | .error reason => .error (.equationSort equation.name reason)

/-- **The sorts of the equations' variables**, inferred in the final grammar, each equation's by
`inferEquationSort`. -/
def inferEquationSorts (language : LanguageDef.Source) (signatures : List LogicRelationDecl) : Except Error LanguageDef.Source := do
  let equations ← language.equations.mapM (inferEquationSort language signatures)
  pure { language with equations }

theorem mapM_inferEquationSort {language : LanguageDef.Source} {signatures : List LogicRelationDecl} :
    ∀ {equations sorted : List Equation},
    equations.mapM (inferEquationSort language signatures) = .ok sorted →
      List.Forall₂ (fun equation sortedEquation => ∃ context,
        SchemaSortInference.inferEquationTypeContext language signatures equation = .ok context ∧
          sortedEquation = { equation with typeContext := context }) equations sorted
  | [], sorted, computed => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .nil
  | equation :: equations, sorted, computed => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at computed
      cases inferred : SchemaSortInference.inferEquationTypeContext language signatures equation with
      | error reason => simp [inferEquationSort, inferred] at computed
      | ok context =>
          simp only [inferEquationSort, inferred] at computed
          cases later : equations.mapM (inferEquationSort language signatures) with
          | error reason => simp [later] at computed
          | ok rest =>
              simp only [later, Except.ok.injEq] at computed
              subst computed
              exact .cons ⟨context, inferred, rfl⟩ (mapM_inferEquationSort later)

/-- **An elaborated equation carries its inferred context**: elaborating the sorts keeps the grammar and every
equation, in order, each with the context inferred for it. -/
theorem inferEquationSorts_spec {language sorted : LanguageDef.Source} {signatures : List LogicRelationDecl}
    (computed : inferEquationSorts language signatures = .ok sorted) :
    sorted = { language with equations := sorted.equations } ∧
      List.Forall₂ (fun equation sortedEquation => ∃ context,
        SchemaSortInference.inferEquationTypeContext language signatures equation = .ok context ∧
          sortedEquation = { equation with typeContext := context }) language.equations sorted.equations := by
  unfold inferEquationSorts at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  cases equations : language.equations.mapM (inferEquationSort language signatures) with
  | error reason => simp [equations] at computed
  | ok sortedEquations =>
      simp only [equations, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, mapM_inferEquationSort equations⟩

/-- **One rewrite rule with the sorts of its variables**, inferred from their positions, its queries read at the
relation signatures (`SchemaSortInference.inferRuleTypeContext`): a declared sort is kept and checked, an undeclared
variable gets the sort its positions give it, and a rule whose variables have no unique sort is refused by its
name. -/
def inferRuleSort (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (rule : RewriteRule) :
    Except Error RewriteRule :=
  match SchemaSortInference.inferRuleTypeContext language signatures rule with
  | .ok context => .ok { rule with typeContext := context }
  | .error reason => .error (.ruleSort rule.name reason)

/-- **The sorts of the rules' variables**, inferred in the final grammar, each rule's by
`inferRuleSort`. -/
def inferRuleSorts (language : LanguageDef.Source) (signatures : List LogicRelationDecl) : Except Error LanguageDef.Source := do
  let rewrites ← language.rewrites.mapM (inferRuleSort language signatures)
  pure { language with «rewrites» := rewrites }

/-- **The sorts of a language**: the signatures of the relations its premises query, inferred with the sorts of
its variables (`LanguageSortInference.inferLanguageSignatures`), then the sorts of the variables of every equation
and rule, read with those signatures. The language carries the inferred contexts, and its logic layer the
signatures, as an admissible logic program of it (`LogicExtension.layer`). -/
def inferSorts (language : LanguageDef.Source) : Except Error LogicExtension.layer.Total :=
  match LanguageSortInference.inferLanguageSignatures language [] with
  | .error reason => .error (.relationSort reason)
  | .ok signatures =>
      match inferEquationSorts language signatures with
      | .error reason => .error reason
      | .ok equationsSorted =>
          match inferRuleSorts equationsSorted signatures with
          | .error reason => .error reason
          | .ok sorted =>
              if admitted : LogicExtension.LogicProgram.AdmissibleFor (signatures.map .relation) sorted = true then
                .ok ⟨sorted, ⟨signatures.map .relation, admitted⟩⟩
              else .error .relationsNotAdmitted

theorem mapM_inferRuleSort {language : LanguageDef.Source} {signatures : List LogicRelationDecl} :
    ∀ {rules sorted : List RewriteRule},
    rules.mapM (inferRuleSort language signatures) = .ok sorted →
      List.Forall₂ (fun rule sortedRule => ∃ context,
        SchemaSortInference.inferRuleTypeContext language signatures rule = .ok context ∧
          sortedRule = { rule with typeContext := context }) rules sorted
  | [], sorted, computed => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .nil
  | rule :: rules, sorted, computed => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at computed
      cases inferred : SchemaSortInference.inferRuleTypeContext language signatures rule with
      | error reason => simp [inferRuleSort, inferred] at computed
      | ok context =>
          simp only [inferRuleSort, inferred] at computed
          cases later : rules.mapM (inferRuleSort language signatures) with
          | error reason => simp [later] at computed
          | ok rest =>
              simp only [later, Except.ok.injEq] at computed
              subst computed
              exact .cons ⟨context, inferred, rfl⟩ (mapM_inferRuleSort later)

/-- **An elaborated rule carries its inferred context**: elaborating the sorts keeps the grammar, the equations and
every rule, in order, each with the context inferred for it. -/
theorem inferRuleSorts_spec {language sorted : LanguageDef.Source} {signatures : List LogicRelationDecl}
    (computed : inferRuleSorts language signatures = .ok sorted) :
    sorted = { language with «rewrites» := sorted.rewrites } ∧
      List.Forall₂ (fun rule sortedRule => ∃ context,
        SchemaSortInference.inferRuleTypeContext language signatures rule = .ok context ∧
          sortedRule = { rule with typeContext := context }) language.rewrites sorted.rewrites := by
  unfold inferRuleSorts at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  cases rules : language.rewrites.mapM (inferRuleSort language signatures) with
  | error reason => simp [rules] at computed
  | ok sortedRules =>
      simp only [rules, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, mapM_inferRuleSort rules⟩

/-- **Inferring the sorts** infers the relation signatures, then the sorts of the equations' variables, then those
of the rules', all read with the signatures, which the logic layer declares. -/
theorem inferSorts_spec {language : LanguageDef.Source} {total : LogicExtension.layer.Total}
    (computed : inferSorts language = .ok total) :
    ∃ signatures equationsSorted,
      LanguageSortInference.inferLanguageSignatures language [] = .ok signatures ∧
      inferEquationSorts language signatures = .ok equationsSorted ∧
      inferRuleSorts equationsSorted signatures = .ok total.1 ∧
      total.2.1.relationDeclarations = signatures := by
  unfold inferSorts at computed
  cases inferred : LanguageSortInference.inferLanguageSignatures language [] with
  | error reason => simp [inferred] at computed
  | ok signatures =>
      simp only [inferred] at computed
      cases equations : inferEquationSorts language signatures with
      | error reason => simp [equations] at computed
      | ok equationsSorted =>
          simp only [equations] at computed
          cases rules : inferRuleSorts equationsSorted signatures with
          | error reason => simp [rules] at computed
          | ok sorted =>
              simp only [rules] at computed
              split at computed
              · simp only [Except.ok.injEq] at computed
                subst computed
                refine ⟨signatures, equationsSorted, rfl, equations, rules, ?_⟩
                simp [LogicExtension.LogicProgram.relationDeclarations, List.filterMap_map]
              · cases computed

/-- The surface was normalized before its written applications were
recognized. A changed head can expose an abstraction slot. Read the
result in the same grammar, then compare the argument addresses with
the source when installing the declarations. -/
def interpreted (source addressed : LanguageDef.Source) : LanguageDef.Source :=
  if source = addressed then source
  else normalizeSyntax (Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapLanguage addressed)

theorem interpreted_source (name : String) (value : Value) (addressed : LanguageDef.Source) :
    ∃ basis, interpreted (represent name value) addressed =
      normalizeSyntax (Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapLanguage basis) := by
  unfold interpreted
  split
  · exact ⟨presented name value,rfl⟩
  · exact ⟨addressed,rfl⟩

/-- All operator arguments come from their written sites. The sorted
binder installation checks every source position against that reading. -/
def readSource (source : LanguageDef.Source) : Except Error LogicExtension.layer.Total :=
  match ContextualApplications.language source with
  | .error msg => .error (.application msg)
  | .ok addressed => do
    let input ← inferSorts (interpreted source addressed)
    let program := input.2.1
    match checked : AppliedDeclarations.install program.relationDeclarations source input.1 with
    | .error reason => .error (.binding reason)
    | .ok output =>
      let proof := AppliedDeclarations.install_sound checked
      return ⟨output,program,(proof.admissible program).trans input.2.2⟩

def elaborateValue (name : String) (value : Value) : Except Error LogicExtension.layer.Total :=
  match BinderArity.first? (flattenRaw name value) with
  | some fault => .error (.binderArity fault)
  | none => readSource (represent name value)

theorem readSource_ok {source : LanguageDef.Source} {output : LogicExtension.layer.Total}
    (ok : readSource source = .ok output) :
    ∃ (addressed : LanguageDef.Source) (input : LogicExtension.layer.Total),
      ContextualApplications.language source = .ok addressed ∧
      inferSorts (interpreted source addressed) = .ok input ∧
      AppliedDeclarations.Installed input.2.1.relationDeclarations source input.1 output.1 ∧
      output.2.1 = input.2.1 := by
  unfold readSource at ok
  cases h : ContextualApplications.language source with
  | error msg => simp [h] at ok
  | ok addressed =>
    simp only [h] at ok
    cases hs : inferSorts (interpreted source addressed) with
    | error failure => simp [hs,bind,Except.bind] at ok
    | ok input =>
      simp only [hs,bind,Except.bind] at ok
      split at ok
      · exact nomatch ok
      · rename_i target checked
        simp only [pure,Except.pure,Except.ok.injEq] at ok
        subst output
        exact ⟨addressed,input,rfl,hs,AppliedDeclarations.install_sound checked,rfl⟩

/-- The source is recovered by the declaration reader at the same
operator applications as in the direct higher-order interpreter. -/
theorem elaborateValue_ok {name : String} {value : Value} {output : LogicExtension.layer.Total}
    (ok : elaborateValue name value = .ok output) :
    ∃ (addressed : LanguageDef.Source) (input : LogicExtension.layer.Total),
      ContextualApplications.language (represent name value) = .ok addressed ∧
      inferSorts (interpreted (represent name value) addressed) = .ok input ∧
      AppliedDeclarations.Installed input.2.1.relationDeclarations
        (represent name value) input.1 output.1 ∧ output.2.1 = input.2.1 := by
  unfold elaborateValue at ok
  split at ok
  · contradiction
  exact readSource_ok ok

theorem elaborateValue_arity {name : String} {value : Value} {output : LogicExtension.layer.Total}
    (ok : elaborateValue name value = .ok output) : BinderArity.first? (flattenRaw name value) = none := by
  cases h : BinderArity.first? (flattenRaw name value) with
  | none => rfl
  | some fault => simp [elaborateValue,h] at ok

/-- Theory arguments can use provenance, a static signature inclusion,
or an inclusion which also preserves the required positive rules. -/
inductive ApplicationPolicy where
  | nominal
  | staticInclusion
  | positiveInclusion
  deriving DecidableEq, Repr

/-- A constructor introduces its result category. Use the same carrier
choice as the module reader. An argument sort must be declared, introduced by a result or
provided by a built-in token category. -/
def interfaceSignature (formal : String) (required : Value) : LanguageDef.Source :=
  let written := flattenRaw formal required
  {SortVocabulary.close written with «rewrites» := [], «equations» := []}

/-- The nonnominal policies compare source signatures. Exported sorts
must remain available and lexical directives, dependent operations and
evaluator obligations need their own interpretation. -/
def interfaceMetadata (formal : String) (required supplied : Value) : Bool :=
  let written := flattenRaw formal required
  written.equations.isEmpty && required.operations.isEmpty && required.lexical.isEmpty &&
    required.exports.all (supplied.exports.contains ·) &&
    written.terms.all (fun r => r.evalPolicy?.isNone) &&
    (interfaceSignature formal required).validate.isEmpty

def staticRealizes (formal : String) (required supplied : Value) : Bool :=
  (flattenRaw formal required).rewrites.isEmpty && interfaceMetadata formal required supplied &&
    StaticInterface.check (represent formal required) (represent formal supplied)

/-- Both values undergo ordinary sort inference and the checked source
binding pass. Each required relation signature and each elaborated rule
must survive in the supplied language. -/
def positiveRealizes (formal : String) (required supplied : Value) : Except Error Bool := do
  if !interfaceMetadata formal required supplied then return false
  let requiredProgram ← elaborateValue formal required
  let suppliedProgram ← elaborateValue (supplied.instanceOf.head?.getD "") supplied
  return requiredProgram.2.1.relationDeclarations.all (suppliedProgram.2.1.relationDeclarations.contains ·) &&
    PositiveInterface.check requiredProgram.1 suppliedProgram.1

def ApplicationPolicy.realizes (policy : ApplicationPolicy) (formal : String) (required supplied : Value) :
    Except Error Bool :=
  match policy with
  | .nominal => .ok false
  | .staticInclusion => .ok (staticRealizes formal required supplied)
  | .positiveInclusion => positiveRealizes formal required supplied

/-- A nonnominal application inspects the generic instance under the
selected policy. Its private counter is shared by the parameter values
and the formal body and never advances the caller's counter. -/
def admitArgument (policy : ApplicationPolicy) (owner param : String) (expected : Closure)
    (arg : Value) : Except Error Unit := do
  if arg.instanceOf.contains expected.name then return ()
  if policy != .nominal then
    let required ← expected.generic.run' 0
    if ← policy.realizes expected.name required arg then return ()
  throw (.notInstance owner param expected.name)

/-- The closure of a theory: applying it makes a fresh instance. -/
def closure (theories : List (Path × Closure)) (canonical : String) (theory : Theory)
    (policy : ApplicationPolicy := .nominal) : Except Error Closure := do
  let formals ← theory.params.mapM fun param => do
    let target ← lookupTheory { theories } param.theory
    pure (param.name, target)
  pure { name := canonical
         formals := formals.map (fun p => ⟨p.1,p.2.name,p.2.generic⟩)
         run := fun args => do
    if args.length ≠ formals.length then throw (.arity canonical formals.length args.length)
    for ((param, expected), arg) in formals.zip args do
      liftExcept (admitArgument policy canonical param expected arg)
    let inst ← fresh
    let value ← evalExpr { theories, values := (formals.map (·.1)).zip args } inst theory.body
    pure { value with instanceOf := (canonical :: value.instanceOf).eraseDups } }

/-- The theories a module defines, with those of its imports under their qualifiers. A module is
found in `library` by its file name; `fuel` bounds the import depth. -/
def theoriesOf (library : List (String × Module)) : Nat → Module → (policy : ApplicationPolicy := .nominal) → Except Error (List (Path × Closure))
  | 0, _, _ => .error (.importMissing "(import depth)")
  | fuel + 1, module, policy => do
      let mut scope : List (Path × Closure) := []
      for imported in module.imports do
        let some dependency := library.find? (·.1 == imported.file) | throw (.importMissing imported.file)
        let theirs ← theoriesOf library fuel dependency.2 policy
        scope := scope ++ (theirs.filter (·.1.length == 1)).map fun entry => (imported.qualifier :: entry.1, entry.2)
      for theory in module.theories do
        let made ← closure scope (module.name ++ "." ++ theory.name) theory policy
        scope := scope ++ [([theory.name], made)]
      pure scope

/-- The value of applying a theory to arguments, within a module. -/
def applyTheory (library : List (String × Module)) (module : Module) (path : Path) (args : List Expr)
    (policy : ApplicationPolicy := .nominal) :
    Except Error (String × Value) := do
  let theories ← theoriesOf library (library.length + 1) module policy
  let made ← lookupTheory { theories } path
  let value ← (evalExpr { theories } 0 (.apply path args)).run' 0
  pure (made.name, value)

/-- Apply the selected entry once and read the parts of its value required by a client. -/
def withEntry {α : Type} (library : List (String × Module)) (module : Module)
    (read : String → Value → Except Error α) (policy : ApplicationPolicy := .nominal) : Except Error α := do
  let some (path, args) := module.entry | throw .noEntry
  let (name, value) ← applyTheory library module path args policy
  read name value

/-- **A module's `LanguageDef.Source` with its logic layer**: its entry theory, elaborated (`elaborateValue`), and the
signatures inferred for the relations its premises query, declared by the layer. -/
def elaborateWithLogic (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) :
    Except Error LogicExtension.layer.Total :=
  withEntry library module elaborateValue policy

/-- **A module's `LanguageDef.Source`**: its entry theory, elaborated, without its logic layer. -/
def elaborate (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) : Except Error LanguageDef.Source :=
  (elaborateWithLogic library module policy).map Sigma.fst

/-- **A module's operations**: those its entry theory declares in `Operations` blocks, which its language does not
contain. -/
def elaborateOperations (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) :
    Except Error (List ContextualOperationDeclarations.Operation) :=
  withEntry library module (fun _ value => pure value.operations) policy

/-- Authored lexical and layout directives of the selected theory. The
ordinary language projection uses token carriers and coercion levels;
the complete concrete directives remain available through this entry. -/
def elaborateLexical (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) : Except Error (List PresentationRows.Directive) :=
  withEntry library module (fun _ v => .ok (v.lexical.map LexicalEntry.row)) policy

/-- The lines which order the operators of the selected theory's notation, under the present labels of its
constructors. The language does not contain them. -/
def elaboratePriorities (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) :
    Except Error (PriorityOrder.Declaration String) :=
  withEntry library module (fun _ value =>
    pure (value.priorities.map (PriorityOrder.Line.map (presentLabel value.entries)))) policy

/-- **The language of one theory of a module**, applied to no arguments: how a module that declares theories and no
entry is read, as CeTTa's core modules are. -/
def elaborateTheory (library : List (String × Module)) (module : Module) (path : Path) (policy : ApplicationPolicy := .nominal) : Except Error LanguageDef.Source := do
  let (name, value) ← applyTheory library module path [] policy
  (elaborateValue name value).map Sigma.fst

/-! ## Authored names

An elaborated language names itself by its theory's canonical name, `Module.Theory`, and each equation by its label,
which carries the instance that introduced it (`Assoc@2`): a join of two instances of one theory keeps their
equations apart by it. A module that writes one language reads back under the names it was written with: the entry's
name as the module writes it, and each equation under its own name. -/

/-- Choose the shortest run of `@` that begins no authored name. -/
def qualificationPrefix (names : List String) : String :=
  let leading := names.map fun n => (n.toList.takeWhile (· == '@')).length
  String.ofList (List.replicate (leading.foldl max 0 + 1) '@')

/-- Retrieve authored labels from their origins. Only colliding names need
a qualification when presenting the result in a single namespace. -/
def authoredNames (value : Value) : Value :=
  let names := value.entries.filterMap fun item =>
    match item.body with
    | .rewrite _ | .equation _ => some item.origin.name
    | _ => none
  let counts := names.foldl (fun (m : Std.HashMap String Nat) n =>
    m.insert n (m.getD n 0 + 1)) ∅
  let mark := qualificationPrefix names
  let showName := fun (o : Origin) (ending : String) =>
    if counts.getD o.name 0 > 1 then s!"{mark}{o.name}@{o.inst}{ending}" else o.name
  { value with entries := value.entries.map fun item =>
      match item.body with
      | .equation row => { item with body := .equation { row with name := showName item.origin "" } }
      | .rewrite row => { item with body := .rewrite { row with name := showName item.origin ":rewrite" } }
      | _ => item }

/-- **A module's `LanguageDef.Source` under its authored names**: `elaborate`, named as the module writes it. -/
def elaborateAuthored (library : List (String × Module)) (module : Module) (policy : ApplicationPolicy := .nominal) : Except Error LanguageDef.Source := do
  let some (path, args) := module.entry | throw .noEntry
  let (_, value) ← applyTheory library module path args policy
  (elaborateValue (path.foldl (fun name part => if name.isEmpty then part else name ++ "." ++ part) "")
    (authoredNames value)).map Sigma.fst

/-- **The language of one theory of a module under its authored names**: `elaborateTheory`, named as written. -/
def elaborateTheoryAuthored (library : List (String × Module)) (module : Module) (path : Path) (policy : ApplicationPolicy := .nominal) :
    Except Error LanguageDef.Source := do
  let (_, value) ← applyTheory library module path [] policy
  (elaborateValue (path.foldl (fun name part => if name.isEmpty then part else name ++ "." ++ part) "")
    (authoredNames value)).map Sigma.fst

end Mettapedia.GSLT.LanguageDef.ModuleSource
