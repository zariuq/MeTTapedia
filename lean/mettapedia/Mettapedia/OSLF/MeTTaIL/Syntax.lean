import Mathlib.Data.List.Basic
import Mathlib.Data.String.Basic
import Mettapedia.Util.LinearHash

/-!
# MeTTaIL Language Definition Syntax (Locally Nameless)

The authored language-definition format used by Mettapedia's GSLT and OSLF
constructions. Its notation is based on MeTTaIL's `language!` macro in
`mettail-rust`; its Lean semantics, dependent extensions and execution
contracts are defined in this development. This is not an assertion that
the evolving Rust implementation realizes every Lean construction.

Uses **locally nameless** representation: bound variables are de Bruijn indices
(`.bvar n`), free variables / metavariables are named (`.fvar x`). Patterns
retain optional binder display names for source diagnostics. The existing
alpha-canonicalization boundary erases those names for semantic admission.

## References

- `mettail-rust/macros/src/ast/`
- Williams & Stay, "Native Type Theory" (ACT 2021)
- Meredith & Stay, "Operational Semantics in Logical Form"
- Aydemir et al., "Engineering Formal Metatheory" (POPL 2008)
-/

namespace Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Collection Types -/

/-- Collection representations supported by MeTTaIL.

The tag determines the equality and multiplicity discipline of the immediate
collection payload in a realization: vectors retain order, bags forget order
but retain counts, and sets forget both order and duplicate occurrences.  It
does not by itself select a language operator, flatten nested occurrences, or
name a unit term.  Associativity/flattening and unit equations therefore need
an explicit algebraic presentation tying a constructor to this collection
representation; idempotence is appropriate only for the set case. -/
inductive CollType where
  | vec      : CollType  -- Vec(T): ordered list
  | hashBag  : CollType  -- HashBag(T): multiset (with counts)
  | hashSet  : CollType  -- HashSet(T): set (no duplicates)
deriving DecidableEq, Repr

/-! ## Type Declarations and Carriers -/

/-- Carrier class for declared language types. -/
inductive CarrierKind where
  | ast
  | tokenLabel
  | tokenRaw
  | tokenProof
  | tokenPath
  | builtinInt
  | builtinString
  | builtinBool
deriving DecidableEq, Repr

/-- Named type declaration in the authored language definition. -/
structure TypeDecl where
  name : String
  carrier : CarrierKind := .ast
deriving DecidableEq, Repr

namespace TypeDecl

def plain (typeName : String) : TypeDecl := { name := typeName }

end TypeDecl

instance : Coe String TypeDecl := ⟨TypeDecl.plain⟩
instance : ToString TypeDecl := ⟨TypeDecl.name⟩

instance : Membership String (List TypeDecl) where
  mem decls typeName := typeName ∈ decls.map (·.name)

/-! ## Type Expressions -/

/-- Type expressions in MeTTaIL -/
inductive TypeExpr where
  | base : String → TypeExpr
  | arrow : TypeExpr → TypeExpr → TypeExpr
  | multiBinder : TypeExpr → TypeExpr
  | collection : CollType → TypeExpr → TypeExpr
deriving Repr, DecidableEq

namespace TypeExpr

def baseType (name : String) : TypeExpr := .base name
def proc : TypeExpr := baseType "Proc"
def name : TypeExpr := baseType "Name"
def term : TypeExpr := baseType "Term"

/-- Whether a type expression mentions a collection of the given kind at any
    depth. -/
def mentionsCollection (kind : CollType) : TypeExpr → Bool
  | .base _ => false
  | .arrow domain codomain =>
      mentionsCollection kind domain || mentionsCollection kind codomain
  | .multiBinder body => mentionsCollection kind body
  | .collection collectionType element =>
      collectionType == kind || mentionsCollection kind element
def funType (dom cod : TypeExpr) : TypeExpr := .arrow dom cod
def bag (elem : TypeExpr) : TypeExpr := .collection .hashBag elem
def vec (elem : TypeExpr) : TypeExpr := .collection .vec elem
def set (elem : TypeExpr) : TypeExpr := .collection .hashSet elem

end TypeExpr

/-! ## Term Parameters -/

/-- Term parameters for constructor arguments.
    The single authoritative `LanguageDef` preserves authored binder names when
    available, while locally nameless patterns still erase them operationally.
    This keeps the Lean authoring notation close to Rust `language!` without
    introducing a second syntax tree. -/
inductive TermParam where
  | simple : String → TypeExpr → TermParam
  | abstractionNamed : Option String → String → TypeExpr → TermParam
  | multiAbstractionNamed : List String → String → TypeExpr → TermParam
deriving Repr, DecidableEq

namespace TermParam

/-- Backward-compatible abstraction constructor. Binder name is absent. -/
@[match_pattern] abbrev abstraction (bodyName : String) (ty : TypeExpr) : TermParam :=
  .abstractionNamed none bodyName ty

/-- Backward-compatible multi-abstraction constructor. Binder names are absent. -/
@[match_pattern] abbrev multiAbstraction (bodyName : String) (ty : TypeExpr) : TermParam :=
  .multiAbstractionNamed [] bodyName ty

/-- Preserve a single authored binder name on the term parameter. -/
def abstractionWithBinder (binderName bodyName : String) (ty : TypeExpr) : TermParam :=
  .abstractionNamed (some binderName) bodyName ty

/-- Preserve multiple authored binder names on the term parameter. -/
def multiAbstractionWithBinders (binderNames : List String) (bodyName : String) (ty : TypeExpr) :
    TermParam :=
  .multiAbstractionNamed binderNames bodyName ty

/-- Body metavariable name carried by the parameter. -/
def bodyName : TermParam → String
  | .simple name _ => name
  | .abstractionNamed _ name _ => name
  | .multiAbstractionNamed _ name _ => name

/-- Authored binder names, if present. -/
def binderNames : TermParam → List String
  | .simple _ _ => []
  | .abstractionNamed binder? _ _ => binder?.toList
  | .multiAbstractionNamed binders _ _ => binders

/-- Parameter type expression. -/
def typeExpr : TermParam → TypeExpr
  | .simple _ ty => ty
  | .abstractionNamed _ _ ty => ty
  | .multiAbstractionNamed _ _ ty => ty

end TermParam

/-! ## Syntax Items -/

mutual

/-- Syntax items for grammar rules.
    The `.op` branch carries Rust-style metasyntax like `*zip`, `*map`,
    `*opt`, and chained `.*sep`. -/
inductive SyntaxItem where
  | terminal : String → SyntaxItem
  | nonTerminal : String → SyntaxItem
  | separator : String → SyntaxItem
  | delimiter : String → String → SyntaxItem
  | op : SyntaxPatternOp → SyntaxItem
deriving Repr

/-- Rust-style compile-time syntax operators authored inside `terms { ... }`
    syntax patterns. These stay in the single Lean `LanguageDef` rather than
    being hidden in backend text. -/
inductive SyntaxPatternOp where
  | var : String → SyntaxPatternOp
  | sep : String → String → Option SyntaxPatternOp → SyntaxPatternOp
  | zip : String → String → SyntaxPatternOp
  | map : SyntaxPatternOp → List String → List SyntaxItem → SyntaxPatternOp
  | opt : List SyntaxItem → SyntaxPatternOp
deriving Repr

end

/-! ## DecidableEq for SyntaxItem / SyntaxPatternOp

These are mutual because syntax operators can contain nested `List SyntaxItem`
payloads (`map` / `opt`), and syntax items can contain operators via `.op`.
-/

mutual
  private def decEqSyntaxItem : (a b : SyntaxItem) → Decidable (a = b)
    | .terminal s₁, .terminal s₂ =>
        if h : s₁ = s₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | .nonTerminal s₁, .nonTerminal s₂ =>
        if h : s₁ = s₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | .separator s₁, .separator s₂ =>
        if h : s₁ = s₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | .delimiter l₁ r₁, .delimiter l₂ r₂ =>
        if hl : l₁ = l₂ then
          if hr : r₁ = r₂ then
            isTrue (by subst hl; subst hr; rfl)
          else
            isFalse (by intro h'; cases h'; exact hr rfl)
        else
          isFalse (by intro h'; cases h'; exact hl rfl)
    | .op op₁, .op op₂ =>
        match decEqSyntaxPatternOp op₁ op₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | .terminal _, .nonTerminal _ => isFalse SyntaxItem.noConfusion
    | .terminal _, .separator _ => isFalse SyntaxItem.noConfusion
    | .terminal _, .delimiter _ _ => isFalse SyntaxItem.noConfusion
    | .terminal _, .op _ => isFalse SyntaxItem.noConfusion
    | .nonTerminal _, .terminal _ => isFalse SyntaxItem.noConfusion
    | .nonTerminal _, .separator _ => isFalse SyntaxItem.noConfusion
    | .nonTerminal _, .delimiter _ _ => isFalse SyntaxItem.noConfusion
    | .nonTerminal _, .op _ => isFalse SyntaxItem.noConfusion
    | .separator _, .terminal _ => isFalse SyntaxItem.noConfusion
    | .separator _, .nonTerminal _ => isFalse SyntaxItem.noConfusion
    | .separator _, .delimiter _ _ => isFalse SyntaxItem.noConfusion
    | .separator _, .op _ => isFalse SyntaxItem.noConfusion
    | .delimiter _ _, .terminal _ => isFalse SyntaxItem.noConfusion
    | .delimiter _ _, .nonTerminal _ => isFalse SyntaxItem.noConfusion
    | .delimiter _ _, .separator _ => isFalse SyntaxItem.noConfusion
    | .delimiter _ _, .op _ => isFalse SyntaxItem.noConfusion
    | .op _, .terminal _ => isFalse SyntaxItem.noConfusion
    | .op _, .nonTerminal _ => isFalse SyntaxItem.noConfusion
    | .op _, .separator _ => isFalse SyntaxItem.noConfusion
    | .op _, .delimiter _ _ => isFalse SyntaxItem.noConfusion

  private def decEqSyntaxPatternOp : (a b : SyntaxPatternOp) → Decidable (a = b)
    | .var s₁, .var s₂ =>
        if h : s₁ = s₂ then isTrue (by subst h; rfl)
        else isFalse (by intro h'; cases h'; exact h rfl)
    | .sep c₁ s₁ src₁, .sep c₂ s₂ src₂ =>
        if hc : c₁ = c₂ then
          if hs : s₁ = s₂ then
            match decEqSyntaxPatternOpOption src₁ src₂ with
            | isTrue hsrc => isTrue (by subst hc; subst hs; subst hsrc; rfl)
            | isFalse hsrc => isFalse (by intro h'; cases h'; exact hsrc rfl)
          else
            isFalse (by intro h'; cases h'; exact hs rfl)
        else
          isFalse (by intro h'; cases h'; exact hc rfl)
    | .zip l₁ r₁, .zip l₂ r₂ =>
        if hl : l₁ = l₂ then
          if hr : r₁ = r₂ then
            isTrue (by subst hl; subst hr; rfl)
          else
            isFalse (by intro h'; cases h'; exact hr rfl)
        else
          isFalse (by intro h'; cases h'; exact hl rfl)
    | .map src₁ params₁ body₁, .map src₂ params₂ body₂ =>
        match decEqSyntaxPatternOp src₁ src₂ with
        | isTrue hsrc =>
            if hparams : params₁ = params₂ then
              match decEqSyntaxItemList body₁ body₂ with
              | isTrue hbody => isTrue (by subst hsrc; subst hparams; subst hbody; rfl)
              | isFalse hbody => isFalse (by intro h'; cases h'; exact hbody rfl)
            else
              isFalse (by intro h'; cases h'; exact hparams rfl)
        | isFalse hsrc =>
            isFalse (by intro h'; cases h'; exact hsrc rfl)
    | .opt inner₁, .opt inner₂ =>
        match decEqSyntaxItemList inner₁ inner₂ with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | .var _, .sep _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .var _, .zip _ _ => isFalse SyntaxPatternOp.noConfusion
    | .var _, .map _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .var _, .opt _ => isFalse SyntaxPatternOp.noConfusion
    | .sep _ _ _, .var _ => isFalse SyntaxPatternOp.noConfusion
    | .sep _ _ _, .zip _ _ => isFalse SyntaxPatternOp.noConfusion
    | .sep _ _ _, .map _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .sep _ _ _, .opt _ => isFalse SyntaxPatternOp.noConfusion
    | .zip _ _, .var _ => isFalse SyntaxPatternOp.noConfusion
    | .zip _ _, .sep _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .zip _ _, .map _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .zip _ _, .opt _ => isFalse SyntaxPatternOp.noConfusion
    | .map _ _ _, .var _ => isFalse SyntaxPatternOp.noConfusion
    | .map _ _ _, .sep _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .map _ _ _, .zip _ _ => isFalse SyntaxPatternOp.noConfusion
    | .map _ _ _, .opt _ => isFalse SyntaxPatternOp.noConfusion
    | .opt _, .var _ => isFalse SyntaxPatternOp.noConfusion
    | .opt _, .sep _ _ _ => isFalse SyntaxPatternOp.noConfusion
    | .opt _, .zip _ _ => isFalse SyntaxPatternOp.noConfusion
    | .opt _, .map _ _ _ => isFalse SyntaxPatternOp.noConfusion

  private def decEqSyntaxPatternOpOption :
      (a b : Option SyntaxPatternOp) → Decidable (a = b)
    | none, none => isTrue rfl
    | some a, some b =>
        match decEqSyntaxPatternOp a b with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | none, some _ => isFalse (by intro h; cases h)
    | some _, none => isFalse (by intro h; cases h)

  private def decEqSyntaxItemList :
      (a b : List SyntaxItem) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match decEqSyntaxItem x y, decEqSyntaxItemList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by subst hx; subst hxs; rfl)
        | isFalse hx, _ => isFalse (by intro h'; cases h'; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h'; cases h'; exact hxs rfl)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq SyntaxItem := decEqSyntaxItem
instance : DecidableEq SyntaxPatternOp := decEqSyntaxPatternOp

namespace SyntaxPatternOp

mutual
  private def freeRefsOp : SyntaxPatternOp → List String
    | .var name => [name]
    | .sep collection _ none => [collection]
    | .sep _ _ (some source) => freeRefsOp source
    | .zip left right => [left, right]
    | .map source binders body =>
        freeRefsOp source ++ freeRefsItems binders body
    | .opt inner => freeRefsItems [] inner

  private def freeRefsItems (bound : List String) : List SyntaxItem → List String
    | [] => []
    | item :: rest =>
        freeRefsItem bound item ++ freeRefsItems bound rest

  private def freeRefsItem (bound : List String) : SyntaxItem → List String
    | .terminal _ => []
    | .nonTerminal name =>
        if name ∈ bound then [] else [name]
    | .separator _ => []
    | .delimiter _ _ => []
    | .op op => freeRefsOpWithBound bound op

  private def freeRefsOpWithBound (bound : List String) : SyntaxPatternOp → List String
    | .var name =>
        if name ∈ bound then [] else [name]
    | .sep collection _ none =>
        if collection ∈ bound then [] else [collection]
    | .sep _ _ (some source) => freeRefsOpWithBound bound source
    | .zip left right =>
        let leftRefs := if left ∈ bound then [] else [left]
        let rightRefs := if right ∈ bound then [] else [right]
        leftRefs ++ rightRefs
    | .map source binders body =>
        freeRefsOpWithBound bound source ++ freeRefsItems (binders ++ bound) body
    | .opt inner =>
        freeRefsItems bound inner
end

/-- Free syntax-variable references used by an operator after accounting for
    variables bound by nested `*map` closures. -/
def freeRefs (op : SyntaxPatternOp) : List String :=
  freeRefsOp op

end SyntaxPatternOp

namespace SyntaxItem

/-- Free syntax-variable references used by an authored syntax item. -/
def freeRefs : SyntaxItem → List String
  | .terminal _ => []
  | .nonTerminal name => [name]
  | .separator _ => []
  | .delimiter _ _ => []
  | .op patOp => patOp.freeRefs

end SyntaxItem

/-! ## Grammar Rules (Constructors) -/

/-- Evaluation policy for authored grammar rules.
    - `.rewrite`: pure rewrite-driven term
    - `.fold`: host-native fold implementation (typed contract in LanguageDef)
    - `.oracle`: external/host effectful implementation boundary -/
inductive TermEvalPolicy where
  | rewrite
  | fold
  | oracle
deriving Repr, DecidableEq

/-- Declared algebraic laws of a collection constructor beyond its collection
    tag.  A bag tag by itself justifies permutation invariance with
    multiplicity, and a set tag adds idempotence; neither justifies flattening
    a nested occurrence into the enclosing collection or a unit element,
    because those laws name the operator and its unit.  This declaration
    supplies them for the rule it is attached to:
    - `flatten`: a nested occurrence of the same collection constructor is
      equivalent to its elements spliced in place, and a singleton collection
      is equivalent to its element;
    - `unit`: the named nullary constructor is absorbed inside the collection,
      and the empty collection is equivalent to it.
    The laws are generated only for collections sorted at the rule's category,
    so two bag sorts of one language never exchange laws. -/
structure CollectionAlgebra where
  flatten : Bool := true
  unit : Option String := none
deriving Repr, DecidableEq

/-- A collection-valued constructor may expose the collection node itself or
retain its named application. The latter distinguishes independent operations
that use the same collection carrier. -/
inductive CollectionRepresentation where
  | bare
  | wrapped
deriving Repr, DecidableEq

/-- A grammar rule defines a constructor. `syntaxPattern` is the single
    authored syntax authority and may contain both plain tokens/nonterminals and
    Rust-style metasyntax operators.  `algebra?` declares the flattening and
    unit laws of a bare collection constructor; it is meaningful only when the
    rule's single parameter is a collection of the rule's own category. -/
structure GrammarRule where
  label : String
  category : String
  params : List TermParam
  syntaxPattern : List SyntaxItem
  evalPolicy? : Option TermEvalPolicy := none
  algebra? : Option CollectionAlgebra := none
  collectionRepresentation : CollectionRepresentation := .bare
deriving Repr, DecidableEq

namespace GrammarRule

/-- Parameters visible to the bare-collection typing rule. Wrapped
constructors use their ordinary application and full parameter list. -/
def bareParams (rule : GrammarRule) : List TermParam :=
  match rule.collectionRepresentation with
  | .bare => rule.params
  | .wrapped => []

@[simp] theorem bareParams_of_bare (rule : GrammarRule)
    (mode : rule.collectionRepresentation = .bare) : rule.bareParams = rule.params := by
  simp [bareParams, mode]

@[simp] theorem bareParams_of_wrapped (rule : GrammarRule)
    (mode : rule.collectionRepresentation = .wrapped) : rule.bareParams = [] := by
  simp [bareParams, mode]

theorem bareParams_cons_iff (rule : GrammarRule) (head : TermParam) (tail : List TermParam) :
    rule.bareParams = head :: tail ↔
      rule.collectionRepresentation = .bare ∧ rule.params = head :: tail := by
  cases mode : rule.collectionRepresentation <;> simp [bareParams, mode]

end GrammarRule

/-! ## Patterns (Locally Nameless) -/

/-- Patterns using locally nameless representation.
    - `.bvar n`: bound variable (de Bruijn index `n`, counting from innermost binder)
    - `.fvar x`: free variable / metavariable (named)
    - `.lambda binderName? body`: binder — `binderName?` preserves the authored name
      for export/diagnostics, BVar 0 = the bound variable
    - `.subst body repl`: substitute `repl` for BVar 0 in `body`
    Binder names are retained metadata, so structural equality sees them.
    Direct lambda matching ignores display names; repeated metavariable
    consistency remains structural until a canonical-metadata profile is
    admitted. -/
inductive Pattern where
  | bvar : Nat → Pattern
  | fvar : String → Pattern
  | apply : String → List Pattern → Pattern
  | lambda : Option String → Pattern → Pattern
  | multiLambda : Nat → List String → Pattern → Pattern
  | subst : Pattern → Pattern → Pattern
  | collection : CollType → List Pattern → Option String → Pattern
deriving Repr

/-! ## DecidableEq for Pattern

Pattern is a nested inductive (contains `List Pattern`), so `deriving DecidableEq`
fails. We define it manually via mutual recursion on Pattern and List Pattern.
-/

mutual
  private def decEqPattern : (a b : Pattern) → Decidable (a = b)
    | .bvar n₁, .bvar n₂ =>
      if h : n₁ = n₂ then isTrue (by subst h; rfl)
      else isFalse (by intro h'; cases h'; exact h rfl)
    | .fvar x₁, .fvar x₂ =>
      if h : x₁ = x₂ then isTrue (by subst h; rfl)
      else isFalse (by intro h'; cases h'; exact h rfl)
    | .apply c₁ args₁, .apply c₂ args₂ =>
      if hc : c₁ = c₂ then
        match decEqPatternList args₁ args₂ with
        | isTrue ha => isTrue (by subst hc; subst ha; rfl)
        | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
      else isFalse (by intro h; cases h; exact hc rfl)
    | .lambda nm₁ b₁, .lambda nm₂ b₂ =>
      if hn : nm₁ = nm₂ then
        match decEqPattern b₁ b₂ with
        | isTrue hb => isTrue (by subst hn; subst hb; rfl)
        | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
      else isFalse (by intro h; cases h; exact hn rfl)
    | .multiLambda n₁ nms₁ b₁, .multiLambda n₂ nms₂ b₂ =>
      if hn : n₁ = n₂ then
        if hnms : nms₁ = nms₂ then
          match decEqPattern b₁ b₂ with
          | isTrue hb => isTrue (by subst hn; subst hnms; subst hb; rfl)
          | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
        else isFalse (by intro h; cases h; exact hnms rfl)
      else isFalse (by intro h; cases h; exact hn rfl)
    | .subst b₁ r₁, .subst b₂ r₂ =>
      match decEqPattern b₁ b₂, decEqPattern r₁ r₂ with
      | isTrue hb, isTrue hr => isTrue (by subst hb; subst hr; rfl)
      | isFalse hb, _ => isFalse (by intro h; cases h; exact hb rfl)
      | _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)
    | .collection ct₁ es₁ r₁, .collection ct₂ es₂ r₂ =>
      if hct : ct₁ = ct₂ then
        match decEqPatternList es₁ es₂ with
        | isTrue he =>
          if hr : r₁ = r₂ then isTrue (by subst hct; subst he; subst hr; rfl)
          else isFalse (by intro h; cases h; exact hr rfl)
        | isFalse he => isFalse (by intro h; cases h; exact he rfl)
      else isFalse (by intro h; cases h; exact hct rfl)
    -- Cross-constructor cases (7 × 6 = 42)
    | .bvar _, .fvar _ => isFalse Pattern.noConfusion
    | .bvar _, .apply _ _ => isFalse Pattern.noConfusion
    | .bvar _, .lambda _ _ => isFalse Pattern.noConfusion
    | .bvar _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .bvar _, .subst _ _ => isFalse Pattern.noConfusion
    | .bvar _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .fvar _, .bvar _ => isFalse Pattern.noConfusion
    | .fvar _, .apply _ _ => isFalse Pattern.noConfusion
    | .fvar _, .lambda _ _ => isFalse Pattern.noConfusion
    | .fvar _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .fvar _, .subst _ _ => isFalse Pattern.noConfusion
    | .fvar _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .bvar _ => isFalse Pattern.noConfusion
    | .apply _ _, .fvar _ => isFalse Pattern.noConfusion
    | .apply _ _, .lambda _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .subst _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .lambda _ _, .bvar _ => isFalse Pattern.noConfusion
    | .lambda _ _, .fvar _ => isFalse Pattern.noConfusion
    | .lambda _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .lambda _ _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .lambda _ _, .subst _ _ => isFalse Pattern.noConfusion
    | .lambda _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .bvar _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .fvar _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .lambda _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .subst _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .bvar _ => isFalse Pattern.noConfusion
    | .subst _ _, .fvar _ => isFalse Pattern.noConfusion
    | .subst _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .lambda _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .bvar _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .fvar _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .lambda _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .multiLambda _ _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .subst _ _ => isFalse Pattern.noConfusion

  private def decEqPatternList : (a b : List Pattern) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match decEqPattern x y, decEqPatternList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by subst hx; subst hxs; rfl)
      | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
      | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
end

instance : DecidableEq Pattern := decEqPattern
instance : BEq Pattern := ⟨fun a b => decide (a = b)⟩

/-- Proves a decreasing goal `sizeOf a < sizeOf b` of a recursion over `Pattern`
or `List Pattern` measured by `sizeOf`.  It substitutes pending equations,
rewrites with the constructors' size equations only, uses
`List.sizeOf_lt_of_mem` when the recursive argument is a list member, and
closes the arithmetic with `omega`.  The default `decreasing_tactic` runs the
full simplifier instead, whose ordered-monoid lemmas make the termination
proof depend on `Classical.choice`. -/
macro "sizeOf_pattern_dec" : tactic =>
  `(tactic| (
    subst_vars
    (try simp only [Pattern.bvar.sizeOf_spec, Pattern.fvar.sizeOf_spec,
      Pattern.apply.sizeOf_spec, Pattern.lambda.sizeOf_spec,
      Pattern.multiLambda.sizeOf_spec, Pattern.subst.sizeOf_spec,
      Pattern.collection.sizeOf_spec, List.cons.sizeOf_spec]) <;>
      first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_›; omega)))

namespace Pattern

/-- Backward-compatible alias used by legacy process-calculus files. -/
@[match_pattern] abbrev var (name : String) : Pattern := .fvar name

def zipHead : String := "$zip"
def mapHead : String := "$map"
def evalHead : String := "$eval"

def mkFVar (name : String) : Pattern := .fvar name
def mkBVar (n : Nat) : Pattern := .bvar n

def mkApp (constructor : String) (args : List Pattern) : Pattern :=
  .apply constructor args

def mkBag (elements : List Pattern) (rest : Option String := none) : Pattern :=
  .collection .hashBag elements rest

/-- Structured rule-pattern zip inside the one `Pattern` type. -/
def zip (first second : Pattern) : Pattern :=
  .apply zipHead [first, second]

/-- Structured rule-pattern map inside the one `Pattern` type. The body binds
    the given parameters through the existing `multiLambda` node. -/
def map (source : Pattern) (params : List String) (body : Pattern) : Pattern :=
  .apply mapHead [source, .multiLambda params.length params body]

/-- Structured authored eval/substitution fragment inside the one `Pattern`
    type. This stays distinct from `.subst`, which is the older explicit
    locally-nameless single-binder substitution node. -/
def eval (scope repl : Pattern) : Pattern :=
  .apply evalHead [scope, repl]

def zipArgs? : Pattern → Option (Pattern × Pattern)
  | .apply head [first, second] =>
      if head = zipHead then some (first, second) else none
  | _ => none

def mapArgs? : Pattern → Option (Pattern × List String × Pattern)
  | .apply head [source, .multiLambda _ params body] =>
      if head = mapHead then some (source, params, body) else none
  | _ => none

def evalArgs? : Pattern → Option (Pattern × Pattern)
  | .apply head [scope, repl] =>
      if head = evalHead then some (scope, repl) else none
  | _ => none

/-- Detect the authored `...rest` collection remainder shape. This stays within
    the existing locally nameless `Pattern` representation instead of
    introducing a second authored pattern AST. -/
def collectionRestName? : Pattern → Option String
  | .collection _ [] (some rest) => some rest
  | _ => none

end Pattern

/-! ## JSON Serialization for Artifact Export

These produce JSON matching the Rust `PatternNode` / `PremiseNode` enums
which use `#[serde(tag = "kind", rename_all = "snake_case")]`.
The format is language-agnostic — any `LanguageDef` can use it. -/

private def jsonEscapeSyntax (s : String) : String :=
  s.foldl
    (fun acc c =>
      acc ++
      match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | _ => String.singleton c)
    ""

private def jsonStrSyntax (s : String) : String :=
  "\"" ++ jsonEscapeSyntax s ++ "\""

private def jsonNatSyntax (n : Nat) : String :=
  toString n

/-- JSON encoding of the complete sort expression used by scoped premises. -/
def TypeExpr.renderJson : TypeExpr → String
  | .base name => "{\"kind\":\"base\",\"name\":" ++ jsonStrSyntax name ++ "}"
  | .arrow domain codomain =>
      "{\"kind\":\"arrow\",\"domain\":" ++ domain.renderJson
        ++ ",\"codomain\":" ++ codomain.renderJson ++ "}"
  | .multiBinder body =>
      "{\"kind\":\"multi_binder\",\"body\":" ++ body.renderJson ++ "}"
  | .collection kind element =>
      "{\"kind\":\"collection\",\"collection_kind\":"
        ++ jsonStrSyntax (match kind with
          | .vec => "vec" | .hashBag => "hash_bag" | .hashSet => "hash_set")
        ++ ",\"element\":" ++ element.renderJson ++ "}"

mutual
  partial def Pattern.renderJson : Pattern → String
    | .bvar n => "{\"kind\":\"bvar\",\"index\":" ++ jsonNatSyntax n ++ "}"
    | .fvar name => "{\"kind\":\"fvar\",\"name\":" ++ jsonStrSyntax name ++ "}"
    | pat@(.apply ctor args) =>
        match Pattern.zipArgs? pat with
        | some (first, second) =>
            "{\"kind\":\"zip\",\"first\":" ++ first.renderJson
              ++ ",\"second\":" ++ second.renderJson ++ "}"
        | none =>
            match Pattern.mapArgs? pat with
            | some (source, params, body) =>
                let paramsJson := "[" ++ String.intercalate "," (params.map jsonStrSyntax) ++ "]"
                "{\"kind\":\"map\",\"source\":" ++ source.renderJson
                  ++ ",\"params\":" ++ paramsJson
                  ++ ",\"body\":" ++ body.renderJson ++ "}"
            | none =>
                match Pattern.evalArgs? pat with
                | some (scope, repl) =>
                    "{\"kind\":\"eval\",\"scope\":" ++ scope.renderJson
                      ++ ",\"repl\":" ++ repl.renderJson ++ "}"
                | none =>
                    "{\"kind\":\"apply\",\"ctor\":" ++ jsonStrSyntax ctor
                      ++ ",\"args\":[" ++ String.intercalate "," (renderJsonPatternList args) ++ "]}"
    | .lambda binderName? body =>
        let nmJson := match binderName? with
          | none => "null"
          | some nm => jsonStrSyntax nm
        "{\"kind\":\"lambda\",\"binder_name\":" ++ nmJson
          ++ ",\"body\":" ++ body.renderJson ++ "}"
    | .multiLambda arity binderNames body =>
        let nmsJson := "[" ++ String.intercalate "," (binderNames.map jsonStrSyntax) ++ "]"
        "{\"kind\":\"multi_lambda\",\"arity\":" ++ jsonNatSyntax arity
          ++ ",\"binder_names\":" ++ nmsJson
          ++ ",\"body\":" ++ body.renderJson ++ "}"
    | .subst body repl =>
        "{\"kind\":\"subst\",\"body\":" ++ body.renderJson
          ++ ",\"repl\":" ++ repl.renderJson ++ "}"
    | .collection ct elements rest =>
        let ctStr := match ct with
          | .vec => "vec"
          | .hashBag => "hash_bag"
          | .hashSet => "hash_set"
        let restJson := match rest with
          | none => "null"
          | some r => jsonStrSyntax r
        "{\"kind\":\"collection\",\"collection_type\":"
          ++ jsonStrSyntax ctStr
          ++ ",\"elements\":[" ++ String.intercalate "," (renderJsonPatternList elements)
          ++ "],\"rest\":" ++ restJson ++ "}"
  partial def renderJsonPatternList : List Pattern → List String
    | [] => []
    | p :: ps => p.renderJson :: renderJsonPatternList ps
end

/-! ## Custom Induction Principle for Pattern

Pattern is a nested inductive (contains `List Pattern`), so the standard
`induction` tactic doesn't work. We define a custom recursor that handles
both Pattern and List Pattern simultaneously.
-/

/-- Custom induction principle for Pattern that handles nested List Pattern. -/
theorem Pattern.inductionOn {motive : Pattern → Prop}
    (p : Pattern)
    (hbvar : ∀ n, motive (.bvar n))
    (hfvar : ∀ x, motive (.fvar x))
    (happly : ∀ constructor args, (∀ q ∈ args, motive q) →
      motive (.apply constructor args))
    (hlambda : ∀ nm body, motive body → motive (.lambda nm body))
    (hmultiLambda : ∀ n nms body, motive body → motive (.multiLambda n nms body))
    (hsubst : ∀ body repl, motive body → motive repl → motive (.subst body repl))
    (hcollection : ∀ ct elems rest, (∀ q ∈ elems, motive q) →
      motive (.collection ct elems rest))
    : motive p :=
  match p with
  | .bvar n => hbvar n
  | .fvar x => hfvar x
  | .apply constructor args =>
    happly constructor args (fun q _hq =>
      inductionOn q hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
  | .lambda nm body =>
    hlambda nm body
      (inductionOn body hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
  | .multiLambda n nms body =>
    hmultiLambda n nms body
      (inductionOn body hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
  | .subst body repl =>
    hsubst body repl
      (inductionOn body hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
      (inductionOn repl hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
  | .collection ct elems rest =>
    hcollection ct elems rest (fun q _hq =>
      inductionOn q hbvar hfvar happly hlambda hmultiLambda hsubst hcollection)
termination_by sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-! ## Premises -/

/-- Freshness condition: x # P -/
structure FreshnessCondition where
  varName : String
  term : Pattern
deriving Repr, DecidableEq

/-- A step premise with its own local binders and a common endpoint sort.
The endpoints live in the local binders followed by the ambient rule context.
Typing and well-scopedness are checked when the premise is admitted. -/
structure ScopedStepPremise where
  binders : List TypeExpr
  resultType : TypeExpr
  source : Pattern
  target : Pattern
deriving Repr, DecidableEq

/-- A root premise is the case with no premise-local binders. -/
def ScopedStepPremise.root (resultType : TypeExpr)
    (source target : Pattern) : ScopedStepPremise where
  binders := []
  resultType := resultType
  source := source
  target := target

def ScopedStepPremise.renderJson (premise : ScopedStepPremise) : String :=
  "{\"kind\":\"scoped_step\",\"binders\":["
    ++ String.intercalate "," (premise.binders.map TypeExpr.renderJson)
    ++ "],\"result_type\":" ++ premise.resultType.renderJson
    ++ ",\"source\":" ++ premise.source.renderJson
    ++ ",\"target\":" ++ premise.target.renderJson ++ "}"

/-- Premises for rules -/
inductive Premise where
  | freshness : FreshnessCondition → Premise
  | congruence : Pattern → Pattern → Premise
  | scopedStep : ScopedStepPremise → Premise
  | relationQuery : String → List Pattern → Premise
  | forAll : String → String → Premise → Premise
deriving Repr, DecidableEq

def Premise.renderJson : Premise → String
  | .freshness fc =>
      "{\"kind\":\"freshness\",\"var_name\":" ++ jsonStrSyntax fc.varName
        ++ ",\"term\":" ++ fc.term.renderJson ++ "}"
  | .congruence lhs rhs =>
      "{\"kind\":\"congruence\",\"lhs\":" ++ lhs.renderJson
        ++ ",\"rhs\":" ++ rhs.renderJson ++ "}"
  | .scopedStep premise => premise.renderJson
  | .relationQuery rel args =>
      "{\"kind\":\"relation_query\",\"relation\":" ++ jsonStrSyntax rel
        ++ ",\"args\":[" ++ String.intercalate "," (args.map Pattern.renderJson) ++ "]}"
  | .forAll collection param body =>
      "{\"kind\":\"for_all\",\"collection\":" ++ jsonStrSyntax collection
        ++ ",\"param\":" ++ jsonStrSyntax param
        ++ ",\"body\":" ++ body.renderJson ++ "}"

/-! ## Equations -/

/-- A pattern within an authored conditional rule. A quantified premise has
one body; `quantifiers` selects that many enclosing `forAll` bodies. The
argument is the relation argument, the freshness subject (zero), or the
source/target of a congruence (zero/one). -/
inductive RulePatternSite where
  | left
  | right
  | premise (index quantifiers argument : Nat)
deriving Repr, DecidableEq

/-- An explicit occurrence substitution for a rule metavariable. Child paths
use ordered constructor/collection indices, zero for a binder body, and
zero/one for an explicit substitution's body/replacement. A collection rest
has the child index immediately after its explicit elements. Arguments are
object terms in the occurrence's context, in declared dependency order. -/
structure MetavariableOccurrence where
  name : String
  site : RulePatternSite
  path : List Nat
  arguments : List Pattern
deriving Repr, DecidableEq

/-- Rule-local dependency contexts. The result types remain in the rule's
existing `typeContext`; these entries add only the sorts of permitted bound
dependencies. Ambient object variables are separate from these dependencies.
An omitted occurrence substitution is inferable only for an empty dependency
context. Constructor binders still come from the original grammar. -/
structure RuleBindingSpec where
  dependencies : List (String × List TypeExpr)
  occurrences : List MetavariableOccurrence := []
deriving Repr, DecidableEq

/-- An equation defines bidirectional equality -/
structure Equation where
  name : String
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
  bindings : Option RuleBindingSpec := none
deriving Repr, DecidableEq

/-! ## Rewrite Rules -/

/-- A rewrite rule defines a directional reduction -/
structure RewriteRule where
  name : String
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
  bindings : Option RuleBindingSpec := none
deriving Repr, DecidableEq


/-! ## Proof-calculus declaration vocabulary

These are the elaborated payload types of the proof-calculus extension.  They
are defined near the shared pattern vocabulary, but are attached to a language
through a separate validated presentation rather than stored in
`LanguageDef`.
-/

/-- Stable external identifier for one inference rule. -/
structure RuleId where
  value : String
deriving Repr, DecidableEq, Hashable

/-- Structural declaration of one proof-judgment form. -/
structure JudgmentDecl where
  head : String
  arity : Nat
deriving Repr, DecidableEq

/-- Generic, decidable obligations attached to an inference-rule instance.
Argument positions refer to the rule's ordered metavariable/argument vectors;
the checker interprets each constructor without a language-specific branch. -/
inductive RuleSideCondition where
  /-- The result argument must be the binder-eliminating substitution of the
  replacement argument into the body argument.  At ambient depth `d`, the body
  is declared at `d + 1` and the replacement and result at `d`. -/
  | explicitSubstitution
      (ambientDepth bodyArgument replacementArgument resultArgument : Nat)
  /-- The result argument is obtained by removing one unused binder from the
  body argument.  At ambient depth `d`, the body is declared at `d + 1` and
  the result at `d`; an occurrence of the removed variable fails closed. -/
  | unusedBinderElimination
      (ambientDepth bodyArgument resultArgument : Nat)
deriving Repr, DecidableEq

/-- One ordered inference-rule schema.  Each metavariable records its exact
occurrence depth; premise order is proof-child order. -/
structure RuleSchema where
  id : RuleId
  metavariables : List (String × Nat)
  premises : List Pattern
  conclusion : Pattern
  sideConditions : List RuleSideCondition := []
deriving Repr, DecidableEq

/-- Rooted declaration of the binary judgment used for explicit conversion
certificates.  Conversion steps themselves remain ordinary inference rules. -/
structure ConversionDecl where
  judgmentHead : String
  version : String
deriving Repr, DecidableEq

/-! ## Complete Language Definition -/

/-- Signature for a derived relation declaration in the logic layer. -/
structure LogicRelationDecl where
  name : String
  argTypes : List TypeExpr
deriving Repr, DecidableEq

/-! ### Typed Datalog rules (function-free LP)

These types provide a properly typed Datalog (function-free Horn clause) AST
for LanguageDef logic rules. They bridge to `Mettapedia.Logic.LP.Core` for
proven semantics (T_P operator, least Herbrand model, fixpoint theorems).

Using String names for relations, variables, and constants matches the
LanguageDef record schema and the OSLF `RelationEnv` encoding. The bridge to
LP.Core converts List→Fin and String→abstract types. -/

/-- A Datalog term: variable or constant (function-free, no compound terms). -/
inductive DatalogTerm where
  | var : String → DatalogTerm
  | const : String → DatalogTerm
deriving Repr, DecidableEq

/-- A Datalog atom: relation name applied to argument terms. -/
structure DatalogAtom where
  rel : String
  args : List DatalogTerm
deriving Repr, DecidableEq

namespace DatalogAtom

/-- Variable names occurring in an atom. -/
def vars (a : DatalogAtom) : List String :=
  a.args.filterMap fun | .var v => some v | .const _ => none

end DatalogAtom

/-- A Datalog clause: `head :- body₁, body₂, ...` (definite Horn clause).
    When `body` is empty, this is a fact. -/
structure DatalogClause where
  head : DatalogAtom
  body : List DatalogAtom
  /-- Optional clause name for traceability. -/
  name : String := ""
deriving Repr, DecidableEq

namespace DatalogClause

/-- A clause is safe (range-restricted) when every head variable appears in the body.
    This is the standard Datalog safety condition. -/
def isSafe (c : DatalogClause) : Bool :=
  c.head.vars.all fun v => c.body.any fun b => v ∈ b.vars

/-- A fact: a clause with empty body. -/
def isFact (c : DatalogClause) : Bool :=
  c.body.isEmpty

end DatalogClause

/-- Signature for host/runtime-provided oracle operations. -/
structure OracleDecl where
  name : String
  argTypes : List TypeExpr
  resultType : TypeExpr
deriving Repr, DecidableEq

/-! ### Language Options

Options classify runtime/backend/semantic behavior, matching Rust's
`options { ... }` block in `language!`:
- **semantic**: change what language is being defined (e.g., `higher_order`)
- **operational**: affect execution strategy, not denotation (e.g., `dispatch`)
- **backend**: host integration (e.g., `mork_backend`)
- **debug**: observability only (e.g., `log_semiring_model_path`) -/

/-- The five-field mathematical language definition.  Proof calculi, logic
programs, oracle libraries, reflective presentations, and runtime profiles are
separate dependent extensions over this core. -/
structure LanguageDef where
  name : String
  types : List TypeDecl
  terms : List GrammarRule
  equations : List Equation
  rewrites : List RewriteRule
deriving Repr, DecidableEq

namespace LanguageDef

def empty (name : String) : LanguageDef :=
  { name, types := [], terms := [], equations := [], rewrites := [] }

/-- Construct the five-field language definition. Dependent capability
    extensions are separate values, not optional fields of this core. -/
def ofCore
    (name : String)
    (types : List TypeDecl)
    (terms : List GrammarRule)
    (equations : List Equation)
    (rewrites : List RewriteRule) : LanguageDef :=
  { name
    types
    terms
    equations
    rewrites }

/-- Whether some authored constructor parameter mentions a collection of the
    given kind.  A presentation that never declares a bag or set carries none
    of the tag-derived laws. -/
def usesCollection (lang : LanguageDef) (kind : CollType) : Bool :=
  lang.terms.any fun rule => rule.params.any fun parameter =>
    (TermParam.typeExpr parameter).mentionsCollection kind

/-- Whether any authored constructor carries a collection-algebra
    declaration. -/
def hasAlgebraDeclarations (lang : LanguageDef) : Bool :=
  lang.terms.any fun rule => rule.algebra?.isSome

/-- A presentation generates no static equations: no authored equations, no
    bag or set collections, and no collection-algebra declarations.  Binder
    alpha-equivalence is already canonicalized at the semantic carrier
    boundary and therefore is not an additional generated equation.  This is
    the exact condition under which the generated equation theory is
    syntactic equality. -/
def isEquationFree (lang : LanguageDef) : Bool :=
  lang.equations.isEmpty && !lang.usesCollection .hashBag &&
    !lang.usesCollection .hashSet && !lang.hasAlgebraDeclarations

def addType (lang : LanguageDef) (typeName : String) : LanguageDef :=
  { lang with types := lang.types ++ [TypeDecl.plain typeName] }

def addTypeDecl (lang : LanguageDef) (typeDecl : TypeDecl) : LanguageDef :=
  { lang with types := lang.types ++ [typeDecl] }

def typeNames (lang : LanguageDef) : List String :=
  lang.types.map (·.name)

def hasTypeNamed (lang : LanguageDef) (typeName : String) : Prop :=
  typeName ∈ lang.typeNames

instance (lang : LanguageDef) (typeName : String) :
    Decidable (lang.hasTypeNamed typeName) := by
  unfold LanguageDef.hasTypeNamed LanguageDef.typeNames
  infer_instance

@[simp] theorem hasTypeNamed_iff (lang : LanguageDef) (typeName : String) :
    lang.hasTypeNamed typeName ↔ typeName ∈ lang.typeNames := Iff.rfl

def addTypeNamed (lang : LanguageDef) (typeName : String) : LanguageDef :=
  addType lang typeName

def addTerm (lang : LanguageDef) (rule : GrammarRule) : LanguageDef :=
  { lang with terms := lang.terms ++ [rule] }

def addEquation (lang : LanguageDef) (eq : Equation) : LanguageDef :=
  { lang with equations := lang.equations ++ [eq] }

def addRewrite (lang : LanguageDef) (rw : RewriteRule) : LanguageDef :=
  { lang with rewrites := lang.rewrites ++ [rw] }

end LanguageDef

/-! ## Language Validation -/

/-- Semantic validation error for an authored `LanguageDef`. -/
structure ValidationError where
  context : String
  message : String
deriving Repr, BEq, DecidableEq

namespace ValidationError

def render (err : ValidationError) : String :=
  s!"[{err.context}] {err.message}"

end ValidationError

/-! Relation modes are execution-profile data. They are deliberately separate
from relation signatures until the Metamath and HOL anchors determine whether
modes belong in the common presentation schema. -/

inductive RelationArgMode where
  | input
  | output
deriving Repr, DecidableEq, BEq

structure RelationModeDecl where
  relation : String
  args : List RelationArgMode
deriving Repr, DecidableEq

abbrev RelationModeTable := List RelationModeDecl

namespace RelationModeTable

/-- Look up an unambiguous mode declaration at an exact arity. Missing and
duplicate declarations both fail closed. -/
def lookup? (table : RelationModeTable) (relation : String) (arity : Nat) :
    Option (List RelationArgMode) :=
  match table.filter fun decl => decl.relation == relation && decl.args.length == arity with
  | [decl] => some decl.args
  | _ => none

end RelationModeTable

namespace TypeExpr

/-- Base type names referenced by a type expression. -/
def baseNames : TypeExpr → List String
  | .base name => [name]
  | .arrow dom cod => baseNames dom ++ baseNames cod
  | .multiBinder inner => baseNames inner
  | .collection _ inner => baseNames inner

end TypeExpr

namespace Pattern

mutual
  /-- Constructor references occurring in a pattern, paired with arity.
  The three well-formed metasyntax applications are structural and therefore
  do not count their outer heads as language constructors. -/
  def constructorRefs : Pattern → List (String × Nat)
    | .bvar _ => []
    | .fvar _ => []
    | .apply ctor args =>
        let nested := constructorRefsList args
        match ctor, args with
        | "$zip", [_, _] => nested
        | "$map", [_, .multiLambda _ _ _] => nested
        | "$eval", [_, _] => nested
        | _, _ => (ctor, args.length) :: nested
    | .lambda _ body => constructorRefs body
    | .multiLambda _ _ body => constructorRefs body
    | .subst body repl => constructorRefs body ++ constructorRefs repl
    | .collection _ elems _ => constructorRefsList elems

  def constructorRefsList : List Pattern → List (String × Nat)
    | [] => []
    | pattern :: patterns =>
        constructorRefs pattern ++ constructorRefsList patterns
end

mutual

/-- Named metavariable positions in a pattern. Lambda binder names are only
export/diagnostic metadata in the locally nameless representation; actual
bound occurrences are `.bvar` and therefore do not appear here. Collection
rest names are metavariable positions and do appear.  The recursion is
structural, through `freeFvarNamesList`, so the kernel evaluates it on a
concrete pattern. -/
def freeFvarNames : Pattern → List String
  | .bvar _ => []
  | .fvar name => [name]
  | .apply _ args => freeFvarNamesList args
  | .lambda _ body => freeFvarNames body
  | .multiLambda _ _ body => freeFvarNames body
  | .subst body replacement => freeFvarNames body ++ freeFvarNames replacement
  | .collection _ elems rest => freeFvarNamesList elems ++ rest.toList
termination_by structural pattern => pattern

/-- Named metavariable positions of a list of patterns, in order. -/
def freeFvarNamesList : List Pattern → List String
  | [] => []
  | pattern :: patterns => freeFvarNames pattern ++ freeFvarNamesList patterns
termination_by structural patterns => patterns

end

/-- The list form is the concatenation of the element forms. -/
@[simp] theorem freeFvarNamesList_eq_flatMap :
    ∀ patterns : List Pattern, freeFvarNamesList patterns = patterns.flatMap freeFvarNames
  | [] => rfl
  | pattern :: patterns =>
      congrArg (freeFvarNames pattern ++ ·) (freeFvarNamesList_eq_flatMap patterns)

mutual

/-- Locally closed, metavariable-free patterns at a binder depth.  A
collection rest is a metavariable position.  A substitution body is checked
under one additional de Bruijn binder because `subst body replacement`
eliminates `body`'s index zero. -/
def isGroundAt (depth : Nat) : Pattern → Bool
  | .bvar index => decide (index < depth)
  | .fvar _ => false
  | .apply _ args => isGroundListAt depth args
  | .lambda _ body => isGroundAt (depth + 1) body
  | .multiLambda arity _ body => isGroundAt (depth + arity) body
  | .subst body replacement =>
      isGroundAt (depth + 1) body && isGroundAt depth replacement
  | .collection _ elems rest =>
      isGroundListAt depth elems && rest.isNone

def isGroundListAt (depth : Nat) : List Pattern → Bool
  | [] => true
  | pattern :: rest => isGroundAt depth pattern && isGroundListAt depth rest

end

/-- Closed executable data: no free pattern metavariables, no unresolved
collection rest, and every de Bruijn index is in scope. -/
def isGround (pattern : Pattern) : Bool := pattern.isGroundAt 0

mutual

/-- Locally closed pattern schema at a binder depth.  Unlike `isGroundAt`,
free metavariables and collection-rest metavariables are permitted; de Bruijn
indices must still be in scope. -/
def isWellScopedAt (depth : Nat) : Pattern → Bool
  | .bvar index => decide (index < depth)
  | .fvar _ => true
  | .apply _ args => isWellScopedListAt depth args
  | .lambda _ body => isWellScopedAt (depth + 1) body
  | .multiLambda arity _ body => isWellScopedAt (depth + arity) body
  | .subst body replacement =>
      isWellScopedAt (depth + 1) body && isWellScopedAt depth replacement
  | .collection _ elems _ => isWellScopedListAt depth elems

def isWellScopedListAt (depth : Nat) : List Pattern → Bool
  | [] => true
  | pattern :: rest =>
      isWellScopedAt depth pattern && isWellScopedListAt depth rest

end

/-- Locally closed pattern schema at top level. -/
def isWellScoped (pattern : Pattern) : Bool := pattern.isWellScopedAt 0

mutual

/-- **The binders a pattern's loose bound variables reach**: one more than the largest index a bound variable has
past the binders above it inside the pattern, zero when the pattern has no loose bound variable. A pattern is well
scoped exactly at the depths that cover it (`isWellScopedAt_iff_looseBVarRange_le`). -/
def looseBVarRange : Pattern → Nat
  | .bvar index => index + 1
  | .fvar _ => 0
  | .apply _ args => looseBVarRangeList args
  | .lambda _ body => looseBVarRange body - 1
  | .multiLambda arity _ body => looseBVarRange body - arity
  | .subst body replacement => max (looseBVarRange body - 1) (looseBVarRange replacement)
  | .collection _ elems _ => looseBVarRangeList elems

/-- The binders the loose bound variables of a list of patterns reach. -/
def looseBVarRangeList : List Pattern → Nat
  | [] => 0
  | pattern :: rest => max (looseBVarRange pattern) (looseBVarRangeList rest)

end

mutual

theorem isWellScopedAt_iff_looseBVarRange_le : ∀ (depth : Nat) (pattern : Pattern),
    pattern.isWellScopedAt depth = true ↔ pattern.looseBVarRange ≤ depth
  | depth, .bvar index => by simp only [isWellScopedAt, looseBVarRange, decide_eq_true_eq]; omega
  | _, .fvar _ => by simp [isWellScopedAt, looseBVarRange]
  | depth, .apply _ args => by
      simp only [isWellScopedAt, looseBVarRange]; exact isWellScopedListAt_iff_looseBVarRangeList_le depth args
  | depth, .lambda _ body => by
      simp only [isWellScopedAt, looseBVarRange, isWellScopedAt_iff_looseBVarRange_le (depth + 1) body]; omega
  | depth, .multiLambda arity _ body => by
      simp only [isWellScopedAt, looseBVarRange, isWellScopedAt_iff_looseBVarRange_le (depth + arity) body]; omega
  | depth, .subst body replacement => by
      simp only [isWellScopedAt, looseBVarRange, Bool.and_eq_true,
        isWellScopedAt_iff_looseBVarRange_le (depth + 1) body, isWellScopedAt_iff_looseBVarRange_le depth replacement]
      omega
  | depth, .collection _ elems _ => by
      simp only [isWellScopedAt, looseBVarRange]; exact isWellScopedListAt_iff_looseBVarRangeList_le depth elems

theorem isWellScopedListAt_iff_looseBVarRangeList_le : ∀ (depth : Nat) (patterns : List Pattern),
    isWellScopedListAt depth patterns = true ↔ looseBVarRangeList patterns ≤ depth
  | _, [] => by simp [isWellScopedListAt, looseBVarRangeList]
  | depth, pattern :: rest => by
      simp only [isWellScopedListAt, looseBVarRangeList, Bool.and_eq_true,
        isWellScopedAt_iff_looseBVarRange_le depth pattern, isWellScopedListAt_iff_looseBVarRangeList_le depth rest]
      omega

end

/-- A pattern is well scoped at the binders its loose bound variables reach. -/
theorem isWellScopedAt_looseBVarRange (pattern : Pattern) : pattern.isWellScopedAt pattern.looseBVarRange = true :=
  (isWellScopedAt_iff_looseBVarRange_le _ pattern).mpr (Nat.le_refl _)

mutual
/-- **A term whose collections carry no rest.** -/
def restFree : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ arguments => restFreeList arguments
  | .lambda _ body => restFree body
  | .multiLambda _ _ body => restFree body
  | .subst body replacement => restFree body && restFree replacement
  | .collection _ elements rest => rest.isNone && restFreeList elements
termination_by structural pattern => pattern

/-- Every term of a list carries no collection rest. -/
def restFreeList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => restFree pattern && restFreeList patterns
termination_by structural patterns => patterns
end

/-- A list carries no collection rest exactly when none of its terms does. -/
theorem restFreeList_iff : ∀ {patterns : List Pattern},
    restFreeList patterns = true ↔ ∀ pattern ∈ patterns, pattern.restFree = true
  | [] => by simp [restFreeList]
  | pattern :: patterns => by simp [restFreeList, restFreeList_iff]


mutual

/-- Canonical locally nameless metadata profile.  Verified matching can require
this form so structural equality and α-equivalence coincide; display names may
be retained outside that boundary for diagnostics/export. -/
def hasCanonicalBinderMetadata : Pattern → Bool
  | .bvar _ | .fvar _ => true
  | .apply _ args => hasCanonicalBinderMetadataList args
  | .lambda binder body => binder.isNone && hasCanonicalBinderMetadata body
  | .multiLambda _ binders body =>
      binders.isEmpty && hasCanonicalBinderMetadata body
  | .subst body replacement =>
      hasCanonicalBinderMetadata body && hasCanonicalBinderMetadata replacement
  | .collection _ elems _ => hasCanonicalBinderMetadataList elems

def hasCanonicalBinderMetadataList : List Pattern → Bool
  | [] => true
  | pattern :: rest =>
      hasCanonicalBinderMetadata pattern && hasCanonicalBinderMetadataList rest

end

/-! ## Generic alpha quotient

`Pattern` retains binder display names for source-preserving diagnostics, but
those names are not part of object-language binding.  The generic semantic
boundary erases them once; de Bruijn indices continue to carry all binding
information.  Thus alpha-equivalence is equality after this erasure, and the
canonical locally nameless carrier is a section of the resulting quotient.
-/

mutual

/-- Erase source-only binder display names while preserving the complete term
shape and every de Bruijn index. The recursion is structural, through
`eraseBinderMetadataList`, so the kernel evaluates it on a concrete pattern. -/
def eraseBinderMetadata : Pattern → Pattern
  | .bvar index => .bvar index
  | .fvar name => .fvar name
  | .apply constructor arguments =>
      .apply constructor (eraseBinderMetadataList arguments)
  | .lambda _ body => .lambda none body.eraseBinderMetadata
  | .multiLambda arity _ body =>
      .multiLambda arity [] body.eraseBinderMetadata
  | .subst body replacement =>
      .subst body.eraseBinderMetadata replacement.eraseBinderMetadata
  | .collection kind elements rest =>
      .collection kind (eraseBinderMetadataList elements) rest
termination_by structural pattern => pattern

/-- Binder-metadata erasure of each pattern of a list, in order. -/
def eraseBinderMetadataList : List Pattern → List Pattern
  | [] => []
  | pattern :: patterns => pattern.eraseBinderMetadata :: eraseBinderMetadataList patterns
termination_by structural patterns => patterns

end

/-- The list form is the pointwise erasure. -/
@[simp] theorem eraseBinderMetadataList_eq_map :
    ∀ patterns : List Pattern, eraseBinderMetadataList patterns = patterns.map eraseBinderMetadata
  | [] => rfl
  | pattern :: patterns =>
      congrArg (pattern.eraseBinderMetadata :: ·) (eraseBinderMetadataList_eq_map patterns)

/-- The Boolean canonical-metadata predicate is pointwise on lists. -/
theorem hasCanonicalBinderMetadataList_eq_true_iff (patterns : List Pattern) :
    hasCanonicalBinderMetadataList patterns = true ↔
      ∀ pattern ∈ patterns, pattern.hasCanonicalBinderMetadata = true := by
  induction patterns with
  | nil => simp [hasCanonicalBinderMetadataList]
  | cons pattern patterns inductionHypothesis =>
      simp [hasCanonicalBinderMetadataList, inductionHypothesis,
        or_imp, forall_and]

/-- Erasure always lands in the canonical locally nameless representation. -/
theorem eraseBinderMetadata_hasCanonicalBinderMetadata (pattern : Pattern) :
    pattern.eraseBinderMetadata.hasCanonicalBinderMetadata = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => simp [eraseBinderMetadata, hasCanonicalBinderMetadata]
  | hfvar name => simp [eraseBinderMetadata, hasCanonicalBinderMetadata]
  | happly constructor arguments inductionHypothesis =>
      simp only [eraseBinderMetadata, eraseBinderMetadataList_eq_map, hasCanonicalBinderMetadata]
      rw [hasCanonicalBinderMetadataList_eq_true_iff]
      intro normalized membership
      rw [List.mem_map] at membership
      obtain ⟨argument, argumentMember, rfl⟩ := membership
      exact inductionHypothesis argument argumentMember
  | hlambda binder body inductionHypothesis =>
      simpa [eraseBinderMetadata, hasCanonicalBinderMetadata] using
        inductionHypothesis
  | hmultiLambda arity binders body inductionHypothesis =>
      simpa [eraseBinderMetadata, hasCanonicalBinderMetadata] using
        inductionHypothesis
  | hsubst body replacement bodyHypothesis replacementHypothesis =>
      simp [eraseBinderMetadata, hasCanonicalBinderMetadata,
        bodyHypothesis, replacementHypothesis]
  | hcollection kind elements rest inductionHypothesis =>
      simp only [eraseBinderMetadata, eraseBinderMetadataList_eq_map, hasCanonicalBinderMetadata]
      rw [hasCanonicalBinderMetadataList_eq_true_iff]
      intro normalized membership
      rw [List.mem_map] at membership
      obtain ⟨element, elementMember, rfl⟩ := membership
      exact inductionHypothesis element elementMember

/-- Erasing an already canonical pattern changes nothing. -/
theorem eraseBinderMetadata_eq_self_of_canonical {pattern : Pattern}
    (canonical : pattern.hasCanonicalBinderMetadata = true) :
    pattern.eraseBinderMetadata = pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => simp [eraseBinderMetadata]
  | hfvar name => simp [eraseBinderMetadata]
  | happly constructor arguments inductionHypothesis =>
      simp only [hasCanonicalBinderMetadata] at canonical
      simp only [eraseBinderMetadata, eraseBinderMetadataList_eq_map]
      apply congrArg (Pattern.apply constructor)
      simpa only [List.map_id, id_eq] using
        (List.map_congr_left (l := arguments)
          (f := eraseBinderMetadata) (g := id) (fun argument membership =>
            inductionHypothesis argument membership
              ((hasCanonicalBinderMetadataList_eq_true_iff arguments).mp
                canonical argument membership)))
  | hlambda binder body inductionHypothesis =>
      simp only [hasCanonicalBinderMetadata, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at canonical
      obtain ⟨rfl, bodyCanonical⟩ := canonical
      simp [eraseBinderMetadata, inductionHypothesis bodyCanonical]
  | hmultiLambda arity binders body inductionHypothesis =>
      simp only [hasCanonicalBinderMetadata, Bool.and_eq_true,
        List.isEmpty_iff] at canonical
      obtain ⟨rfl, bodyCanonical⟩ := canonical
      simp [eraseBinderMetadata, inductionHypothesis bodyCanonical]
  | hsubst body replacement bodyHypothesis replacementHypothesis =>
      simp only [hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
      simp [eraseBinderMetadata, bodyHypothesis canonical.1,
        replacementHypothesis canonical.2]
  | hcollection kind elements rest inductionHypothesis =>
      simp only [hasCanonicalBinderMetadata] at canonical
      simp only [eraseBinderMetadata, eraseBinderMetadataList_eq_map]
      apply congrArg (fun normalized => Pattern.collection kind normalized rest)
      simpa only [List.map_id, id_eq] using
        (List.map_congr_left (l := elements)
          (f := eraseBinderMetadata) (g := id) (fun element membership =>
            inductionHypothesis element membership
              ((hasCanonicalBinderMetadataList_eq_true_iff elements).mp
                canonical element membership)))

/-- Binder-metadata erasure is a genuine normalization. -/
@[simp]
theorem eraseBinderMetadata_idempotent (pattern : Pattern) :
    pattern.eraseBinderMetadata.eraseBinderMetadata =
      pattern.eraseBinderMetadata :=
  eraseBinderMetadata_eq_self_of_canonical
    (eraseBinderMetadata_hasCanonicalBinderMetadata pattern)

/-- Generic alpha-equivalence on source-preserving patterns. -/
def AlphaEquiv (left right : Pattern) : Prop :=
  left.eraseBinderMetadata = right.eraseBinderMetadata

/-- Alpha-equivalence is the setoid presented by binder-metadata erasure. -/
def alphaSetoid : Setoid Pattern where
  r := AlphaEquiv
  iseqv :=
    { refl := fun _ => rfl
      symm := fun equality => equality.symm
      trans := fun first second => first.trans second }

/-- Canonical patterns have no residual alpha quotient: alpha-equivalence is
literal equality there. -/
theorem alphaEquiv_iff_eq_of_canonical {left right : Pattern}
    (leftCanonical : left.hasCanonicalBinderMetadata = true)
    (rightCanonical : right.hasCanonicalBinderMetadata = true) :
    AlphaEquiv left right ↔ left = right := by
  rw [AlphaEquiv,
    eraseBinderMetadata_eq_self_of_canonical leftCanonical,
    eraseBinderMetadata_eq_self_of_canonical rightCanonical]

/-- Select the canonical locally nameless representative of an alpha class. -/
def alphaRepresentative : Quotient alphaSetoid → Pattern :=
  Quotient.lift eraseBinderMetadata (fun _ _ equivalent => equivalent)

@[simp]
theorem alphaRepresentative_mk (pattern : Pattern) :
    alphaRepresentative (Quotient.mk alphaSetoid pattern) =
      pattern.eraseBinderMetadata :=
  rfl

/-- The selected representative belongs to the original alpha class. -/
theorem alphaRepresentative_spec (equivalenceClass : Quotient alphaSetoid) :
    Quotient.mk alphaSetoid (alphaRepresentative equivalenceClass) =
      equivalenceClass := by
  refine Quotient.inductionOn equivalenceClass ?_
  intro pattern
  apply Quotient.sound
  exact eraseBinderMetadata_idempotent pattern

/-- Positive canary: changing a display name does not change binding. -/
example (body : Pattern) :
    AlphaEquiv (.lambda (some "x") body) (.lambda (some "y") body) := by
  simp [AlphaEquiv, eraseBinderMetadata]

/-- Negative canary: erasure does not confuse binder arity. -/
example :
    ¬ AlphaEquiv (.lambda (some "x") (.bvar 0))
        (.multiLambda 1 ["x"] (.bvar 0)) := by
  simp [AlphaEquiv, eraseBinderMetadata]

end Pattern

/-! ## Declarative reflective substitution -/

/-- The spelling of a frozen binder: a global name, with no free metavariable and
no dangling index. -/
structure FrozenSpelling where
  spelling : Pattern
  ground : spelling.freeFvarNames = [] ∧ spelling.isWellScopedAt 0 = true

instance : DecidableEq FrozenSpelling := fun left right =>
  decidable_of_iff (left.spelling = right.spelling)
    ⟨fun same => by cases left; cases right; cases same; rfl, fun same => same ▸ rfl⟩

instance : Repr FrozenSpelling := ⟨fun frozen precedence => reprPrec frozen.spelling precedence⟩

/-- What substitution does with an eliminated binder inside a genuine quotation,
when a presentation's binders reach into quotations. -/
inductive QuoteView where
  /-- Substitution enters quotations like any other constructor, as in the
  Rholang interpreter and in MetaML. -/
  | apply
  /-- Inside a quotation the eliminated binder becomes the declared spelling, a
  global name. -/
  | freeze (spelling : FrozenSpelling)
  /-- Inside a quotation the eliminated binder keeps its value as explicit
  context `κ(v)`. The context constructor `κ` lies outside the signature, as
  CMTT's closure `clo(u, σ)` lies outside its object language. -/
  | closure (context : String)
deriving Repr, DecidableEq

/-- Whether a presentation's binders reach into quotations. -/
inductive QuoteScope where
  /-- Quoted code is closed with respect to object binders: names inside a
  quotation are global and are never substituted or renamed. This is the reading
  of the reflective higher-order calculus of Meredith and Radestock (2005), and
  the closedness of code under CMTT's `box`. -/
  | closed
  /-- Binders reach into quotations, and substitution acts there through the
  view. -/
  | reaching (view : QuoteView)
deriving Repr, DecidableEq

/-- The context constructor a quote scope introduces, if any. -/
def QuoteScope.contextConstructor? : QuoteScope → Option String
  | .reaching (.closure context) => some context
  | _ => none

@[simp] theorem QuoteScope.contextConstructor?_closed : QuoteScope.closed.contextConstructor? = none := rfl

@[simp] theorem QuoteScope.contextConstructor?_apply :
    (QuoteScope.reaching .apply).contextConstructor? = none := rfl

@[simp] theorem QuoteScope.contextConstructor?_freeze (spelling : FrozenSpelling) :
    (QuoteScope.reaching (.freeze spelling)).contextConstructor? = none := rfl

@[simp] theorem QuoteScope.contextConstructor?_closure (context : String) :
    (QuoteScope.reaching (.closure context)).contextConstructor? = some context := rfl


/-- Serializable data for the canonical core of a reflective presentation.

The declaration identifies exactly the sorts and constructors needed to
compile paper-style name equality and reflective substitution.  Input and
output constructors are deliberately absent: they belong to a particular
process syntax, while canonical matching and substitution also apply to
derived presentations whose interaction constructors have been retyped.
The pair `parallelCollection`/`parallelUnitConstructor` is also why a bare
`CollType` is insufficient to infer monoidal equations: the collection tag
supplies the immediate payload discipline, while this declaration selects the
operator whose nested occurrences flatten and the term acting as its unit.
The `quoteDropEquation` field links the compiler to an equation already
authored in the same `LanguageDef`; it does not silently add an equation.
The `quoteScope` field states whether the presentation's binders reach into
quotations. It has no default: every presentation says what its semantics is. -/
structure ReflectivePresentationDecl where
  name : String
  processSort : String
  nameSort : String
  quoteConstructor : String
  dropConstructor : String
  parallelCollection : CollType
  parallelUnitConstructor : String
  quoteDropEquation : String
  /-- Whether binders reach into quotations. Every presentation declares it;
  there is no default. -/
  quoteScope : QuoteScope
deriving Repr, DecidableEq

/-- The additional constructor roles needed for the mutually derived
name/process sorting judgments of a communication calculus.  This is a
proof-oriented enrichment of the canonical reflective presentation, not a
second language definition. -/
structure ReflectiveProcessSignature extends ReflectivePresentationDecl where
  inputConstructor : String
  outputConstructor : String
deriving Repr, DecidableEq

instance : Coe ReflectiveProcessSignature ReflectivePresentationDecl :=
  ⟨ReflectiveProcessSignature.toReflectivePresentationDecl⟩

/-- A rewrite selects one presentation for equivalence-aware matching and
one for interpreting explicit substitution in its contractum.  They coincide
for ordinary rho COMM and may differ after a typed theory transformation. -/
structure ReflectiveRuleDecl where
  name : String
  rewriteRule : String
  matchingPresentation : String
  substitutionPresentation : String
deriving Repr, DecidableEq

namespace ReflectivePresentationDecl

/-- Stable data rendering for the authored reflective-semantics declaration. -/
def renderJson (declaration : ReflectivePresentationDecl) : String :=
  "{\"name\":" ++ jsonStrSyntax declaration.name ++
    ",\"process_sort\":" ++ jsonStrSyntax declaration.processSort ++
    ",\"name_sort\":" ++ jsonStrSyntax declaration.nameSort ++
    ",\"quote_constructor\":" ++ jsonStrSyntax declaration.quoteConstructor ++
    ",\"drop_constructor\":" ++ jsonStrSyntax declaration.dropConstructor ++
    ",\"parallel_collection\":" ++
      jsonStrSyntax (match declaration.parallelCollection with
        | .vec => "vec" | .hashBag => "hash_bag" | .hashSet => "hash_set") ++
    ",\"parallel_unit_constructor\":" ++
      jsonStrSyntax declaration.parallelUnitConstructor ++
    ",\"quote_drop_equation\":" ++
      jsonStrSyntax declaration.quoteDropEquation ++
    ",\"quote_scope\":" ++
      (match declaration.quoteScope with
        | .closed => "{\"kind\":\"closed\"}"
        | .reaching .apply => "{\"kind\":\"reaching\",\"view\":{\"kind\":\"apply\"}}"
        | .reaching (.freeze spelling) =>
            "{\"kind\":\"reaching\",\"view\":{\"kind\":\"freeze\",\"spelling\":" ++
              spelling.spelling.renderJson ++ "}}"
        | .reaching (.closure context) =>
            "{\"kind\":\"reaching\",\"view\":{\"kind\":\"closure\",\"context\":" ++
              jsonStrSyntax context ++ "}}") ++ "}"

end ReflectivePresentationDecl

namespace ReflectiveRuleDecl

/-- Stable data rendering for rule-to-presentation selection. -/
def renderJson (declaration : ReflectiveRuleDecl) : String :=
  "{\"name\":" ++ jsonStrSyntax declaration.name ++
    ",\"rewrite_rule\":" ++ jsonStrSyntax declaration.rewriteRule ++
    ",\"matching_presentation\":" ++
      jsonStrSyntax declaration.matchingPresentation ++
    ",\"substitution_presentation\":" ++
      jsonStrSyntax declaration.substitutionPresentation ++ "}"

end ReflectiveRuleDecl

namespace Premise

/-- Relation names referenced by a premise tree. -/
def relationRefs : Premise → List String
  | .freshness _ => []
  | .congruence _ _ => []
  | .scopedStep _ => []
  | .relationQuery rel _ => [rel]
  | .forAll _ _ body => relationRefs body

/-- Relation calls paired with their authored arity, including nested `forAll`
bodies. -/
def relationCalls : Premise → List (String × Nat)
  | .freshness _ => []
  | .congruence _ _ => []
  | .scopedStep _ => []
  | .relationQuery relation args => [(relation, args.length)]
  | .forAll _ _ body => relationCalls body

end Premise

namespace LanguageDef

private def mkValidationError (context message : String) : ValidationError :=
  { context, message }

def duplicateErrorsAux
    (context what : String) (seen remaining : List String) : List ValidationError :=
  match remaining with
  | [] => []
  | name :: rest =>
      let tailErrors := duplicateErrorsAux context what (name :: seen) rest
      if name ∈ seen then
        mkValidationError context s!"duplicate {what} `{name}`" :: tailErrors
      else
        tailErrors
termination_by structural remaining

private def duplicateErrorsFastAux
    (context what : String) (seen : Std.HashSet String) :
    List String -> List ValidationError -> List ValidationError
  | [], reversedErrors => reversedErrors.reverse
  | name :: rest, reversedErrors =>
      let nextErrors :=
        if seen.contains name then
          mkValidationError context s!"duplicate {what} `{name}`" ::
            reversedErrors
        else
          reversedErrors
      duplicateErrorsFastAux context what (seen.insert name) rest nextErrors

/-- Hash-indexed executable duplicate scan retaining the exact diagnostic
order and payloads of `duplicateErrorsAux`. -/
def duplicateErrorsFast
    (context what : String) (names : List String) : List ValidationError :=
  duplicateErrorsFastAux context what {} names []

private theorem duplicateErrorsFastAux_eq
    (context what : String) (seenSet : Std.HashSet String)
    (seenList remaining : List String) (reversedErrors : List ValidationError)
    (sameMembers : forall name, name ∈ seenSet <-> name ∈ seenList) :
    duplicateErrorsFastAux context what seenSet remaining reversedErrors =
      reversedErrors.reverse ++
        duplicateErrorsAux context what seenList remaining := by
  induction remaining generalizing seenSet seenList reversedErrors with
  | nil => simp [duplicateErrorsFastAux, duplicateErrorsAux]
  | cons name rest inductionHypothesis =>
      have nextMembers : forall candidate,
          candidate ∈ seenSet.insert name <-> candidate ∈ name :: seenList := by
        intro candidate
        constructor
        · intro inserted
          rcases Std.HashSet.mem_insert.mp inserted with equal | oldMember
          · exact List.mem_cons.mpr
              (Or.inl (LawfulBEq.eq_of_beq equal).symm)
          · exact List.mem_cons.mpr
              (Or.inr ((sameMembers candidate).mp oldMember))
        · intro member
          rcases List.mem_cons.mp member with equal | oldMember
          · subst candidate
            exact Std.HashSet.mem_insert_self
          · exact Std.HashSet.mem_insert.mpr
              (Or.inr ((sameMembers candidate).mpr oldMember))
      by_cases repeated : name ∈ seenList
      · have observed : seenSet.contains name = true :=
          Std.HashSet.mem_iff_contains.mp ((sameMembers name).mpr repeated)
        simp only [duplicateErrorsFastAux, observed, ↓reduceIte,
          duplicateErrorsAux, repeated]
        rw [inductionHypothesis (seenSet := seenSet.insert name)
          (seenList := name :: seenList)
          (reversedErrors :=
            mkValidationError context s!"duplicate {what} `{name}`" ::
              reversedErrors) nextMembers]
        simp [List.reverse_cons, List.append_assoc]
      · have unobserved : seenSet.contains name = false := by
          cases equality : seenSet.contains name with
          | false => rfl
          | true =>
              exact (repeated ((sameMembers name).mp
                (Std.HashSet.mem_iff_contains.mpr equality))).elim
        simp only [duplicateErrorsFastAux, unobserved, Bool.false_eq_true,
          ↓reduceIte, duplicateErrorsAux, repeated]
        exact inductionHypothesis (seenSet := seenSet.insert name)
          (seenList := name :: seenList) (reversedErrors := reversedErrors)
          nextMembers

theorem duplicateErrorsFast_eq
    (context what : String) (names : List String) :
    duplicateErrorsFast context what names =
      duplicateErrorsAux context what [] names := by
  simpa [duplicateErrorsFast] using
    duplicateErrorsFastAux_eq context what {} [] names [] (by simp)

@[implemented_by duplicateErrorsFast]
def duplicateErrors (context what : String) (names : List String) : List ValidationError :=
  duplicateErrorsAux context what [] names

theorem duplicateErrorsFast_eq_duplicateErrors
    (context what : String) (names : List String) :
    duplicateErrorsFast context what names =
      duplicateErrors context what names :=
  duplicateErrorsFast_eq context what names

private theorem duplicateErrorsAux_eq_nil_of_nodup
    (context what : String) (seen remaining : List String)
    (hnodup : remaining.Nodup)
    (hfresh : ∀ name ∈ remaining, name ∉ seen) :
    duplicateErrorsAux context what seen remaining = [] := by
  induction remaining generalizing seen with
  | nil => simp [duplicateErrorsAux]
  | cons name rest ih =>
      have hsplit := List.nodup_cons.mp hnodup
      have hname : name ∉ seen := hfresh name (by simp)
      have htail : ∀ other ∈ rest, other ∉ name :: seen := by
        intro other hother hmember
        rcases List.mem_cons.mp hmember with heq | hseen
        · exact hsplit.1 (heq ▸ hother)
        · exact hfresh other (by simp [hother]) hseen
      simp [duplicateErrorsAux, hname, ih (seen := name :: seen) hsplit.2 htail]

/-- A duplicate scan produces no errors for a duplicate-free name list. -/
@[simp] theorem duplicateErrors_eq_nil_of_nodup
    (context what : String) (names : List String) (hnodup : names.Nodup) :
    duplicateErrors context what names = [] := by
  apply duplicateErrorsAux_eq_nil_of_nodup context what [] names hnodup
  simp

private theorem nodup_and_fresh_of_duplicateErrorsAux_eq_nil
    (context what : String) (seen remaining : List String)
    (clean : duplicateErrorsAux context what seen remaining = []) :
    remaining.Nodup ∧ ∀ name ∈ remaining, name ∉ seen := by
  induction remaining generalizing seen with
  | nil => simp
  | cons name rest inductionHypothesis =>
      simp only [duplicateErrorsAux] at clean
      split at clean
      · simp at clean
      · rename_i nameFresh
        have tail := inductionHypothesis (seen := name :: seen) clean
        refine ⟨List.nodup_cons.mpr ⟨?_, tail.1⟩, ?_⟩
        · intro inTail
          exact (tail.2 name inTail) (by simp)
        · intro other membership inSeen
          rcases List.mem_cons.mp membership with equal | inTail
          · exact nameFresh (equal ▸ inSeen)
          · exact (tail.2 other inTail) (by simp [inSeen])

/-- The duplicate scanner is exact, not merely sound in one direction. -/
theorem duplicateErrors_eq_nil_iff_nodup
    (context what : String) (names : List String) :
    duplicateErrors context what names = [] ↔ names.Nodup := by
  constructor
  · intro clean
    exact (nodup_and_fresh_of_duplicateErrorsAux_eq_nil
      context what [] names clean).1
  · exact duplicateErrors_eq_nil_of_nodup context what names

private def validateTypeExpr (knownTypes : List String) (context : String) (ty : TypeExpr) :
    List ValidationError :=
  (TypeExpr.baseNames ty).flatMap fun name =>
    if name ∈ knownTypes then
      []
    else
      [mkValidationError context s!"unknown type `{name}`"]

/-- A type expression contributes no validation errors when all of its base
type names are declared. -/
@[simp] theorem validateTypeExpr_eq_nil_of_baseNames
    (knownTypes : List String) (context : String) (ty : TypeExpr)
    (hknown : ∀ name ∈ ty.baseNames, name ∈ knownTypes) :
    validateTypeExpr knownTypes context ty = [] := by
  unfold validateTypeExpr
  rw [List.flatMap_eq_nil_iff]
  intro name hname
  simp [hknown name hname]

/-- The type-expression validation gate is also necessary: every referenced
base sort of an accepted type expression is declared. -/
theorem baseName_mem_of_validateTypeExpr_eq_nil
    (knownTypes : List String) (context : String) (ty : TypeExpr)
    (clean : validateTypeExpr knownTypes context ty = [])
    {name : String} (membership : name ∈ ty.baseNames) :
    name ∈ knownTypes := by
  unfold validateTypeExpr at clean
  have component := (List.flatMap_eq_nil_iff.mp clean) name membership
  by_contra missing
  simp [missing] at component

/-- Type-expression validation succeeds exactly when every referenced base
sort is declared. This interface also applies beneath compound types. -/
theorem validateTypeExpr_eq_nil_iff
    (knownTypes : List String) (context : String) (ty : TypeExpr) :
    validateTypeExpr knownTypes context ty = [] ↔
      ∀ name ∈ ty.baseNames, name ∈ knownTypes := by
  constructor
  · intro clean name membership
    exact baseName_mem_of_validateTypeExpr_eq_nil
      knownTypes context ty clean membership
  · exact validateTypeExpr_eq_nil_of_baseNames knownTypes context ty

mutual

private def validateSyntaxPatternOp
    (ctx : String)
    (bound : List String)
    (op : SyntaxPatternOp) : List ValidationError :=
  match op with
  | .var name =>
      if name ∈ bound then [] else [mkValidationError ctx s!"unknown syntax parameter `{name}`"]
  | .sep collection _ none =>
      if collection ∈ bound then [] else [mkValidationError ctx s!"unknown syntax parameter `{collection}`"]
  | .sep _ _ (some source) =>
      validateSyntaxPatternOp ctx bound source
  | .zip left right =>
      (if left ∈ bound then [] else [mkValidationError ctx s!"unknown syntax parameter `{left}`"]) ++
      (if right ∈ bound then [] else [mkValidationError ctx s!"unknown syntax parameter `{right}`"])
  | .map source params body =>
      validateSyntaxPatternOp ctx bound source ++
      validateSyntaxPatternItems ctx (params ++ bound) body
  | .opt inner =>
      validateSyntaxPatternItems ctx bound inner
termination_by structural op

private def validateSyntaxPatternItem
    (ctx : String)
    (bound : List String)
    (item : SyntaxItem) : List ValidationError :=
  match item with
  | .terminal _ => []
  | .nonTerminal name =>
      if name ∈ bound then [] else [mkValidationError ctx s!"unknown syntax parameter `{name}`"]
  | .separator _ => []
  | .delimiter _ _ => []
  | .op op => validateSyntaxPatternOp ctx bound op
termination_by structural item

private def validateSyntaxPatternItems
    (ctx : String)
    (bound : List String)
    (items : List SyntaxItem) : List ValidationError :=
  match items with
  | [] => []
  | item :: rest =>
      validateSyntaxPatternItem ctx bound item ++
        validateSyntaxPatternItems ctx bound rest
termination_by structural items

end

private def validateSyntaxPattern
    (ctx : String)
    (boundNames : List String)
    (items : List SyntaxItem) : List ValidationError :=
  validateSyntaxPatternItems ctx boundNames items

/-- An omitted concrete-syntax pattern contributes no validation errors.

This public simp lemma keeps the recursive syntax validator encapsulated while
allowing constructor-only language definitions to discharge `validate = []`
by kernel reduction. -/
@[simp] theorem validateSyntaxPattern_nil (ctx : String) (boundNames : List String) :
    validateSyntaxPattern ctx boundNames [] = [] := by
  simp [validateSyntaxPattern, validateSyntaxPatternItems]

private theorem validateSyntaxPatternItems_nonTerminals
    (ctx : String) (boundNames names : List String)
    (hbound : ∀ name ∈ names, name ∈ boundNames) :
    validateSyntaxPatternItems ctx boundNames (names.map SyntaxItem.nonTerminal) = [] := by
  induction names with
  | nil => simp [validateSyntaxPatternItems]
  | cons name names ih =>
      have hname : name ∈ boundNames := hbound name (by simp)
      have hrest : ∀ other ∈ names, other ∈ boundNames := by
        intro other hother
        exact hbound other (by simp [hother])
      simp [validateSyntaxPatternItems, validateSyntaxPatternItem, hname, ih hrest]

/-- Parameter-only concrete syntax is valid when every referenced nonterminal
is among the constructor's bound parameter names. -/
@[simp] theorem validateSyntaxPattern_nonTerminals
    (ctx : String) (boundNames names : List String)
    (hbound : ∀ name ∈ names, name ∈ boundNames) :
    validateSyntaxPattern ctx boundNames (names.map SyntaxItem.nonTerminal) = [] := by
  simpa [validateSyntaxPattern] using
    validateSyntaxPatternItems_nonTerminals ctx boundNames names hbound

/-- A first-order concrete-syntax row made only of literal terminals and
declared nonterminal parameters contributes no validation errors. Separators
and delimiters are literal presentation data too, so they require no bound
parameter. -/
@[simp] theorem validateSyntaxPattern_terminalsAndBoundNonTerminals
    (ctx : String) (boundNames : List String) (items : List SyntaxItem)
    (allowed : ∀ item ∈ items,
      match item with
      | .terminal _ => True
      | .nonTerminal name => name ∈ boundNames
      | .separator _ | .delimiter _ _ => True
      | .op _ => False) :
    validateSyntaxPattern ctx boundNames items = [] := by
  unfold validateSyntaxPattern
  induction items with
  | nil => simp [validateSyntaxPatternItems]
  | cons item rest inductionHypothesis =>
      have headAllowed := allowed item (by simp)
      have restAllowed : ∀ candidate ∈ rest,
          match candidate with
          | .terminal _ => True
          | .nonTerminal name => name ∈ boundNames
          | .separator _ | .delimiter _ _ => True
          | .op _ => False := by
        intro candidate membership
        exact allowed candidate (by simp [membership])
      cases item with
      | terminal token =>
          simp [validateSyntaxPatternItems, validateSyntaxPatternItem,
            inductionHypothesis restAllowed]
      | nonTerminal name =>
          simp [validateSyntaxPatternItems, validateSyntaxPatternItem,
            headAllowed, inductionHypothesis restAllowed]
      | separator token =>
          simp [validateSyntaxPatternItems, validateSyntaxPatternItem,
            inductionHypothesis restAllowed]
      | delimiter openToken closeToken =>
          simp [validateSyntaxPatternItems, validateSyntaxPatternItem,
            inductionHypothesis restAllowed]
      | op operation => contradiction

/-- The canonical parameter-only syntax generated from a constructor
signature passes syntax validation, including parameters that carry authored
binder metadata. -/
@[simp] theorem validateSyntaxPattern_termParameters
    (ctx : String) (params : List TermParam) :
    validateSyntaxPattern ctx
      (params.flatMap fun param =>
        TermParam.bodyName param :: TermParam.binderNames param)
      (params.map fun param =>
        SyntaxItem.nonTerminal (TermParam.bodyName param)) = [] := by
  have hbound : ∀ name ∈ params.map TermParam.bodyName,
      name ∈ params.flatMap (fun param =>
        TermParam.bodyName param :: TermParam.binderNames param) := by
    intro name hname
    simp only [List.mem_map] at hname
    obtain ⟨param, hparam, rfl⟩ := hname
    simp only [List.mem_flatMap]
    exact ⟨param, hparam, by simp⟩
  simpa [List.map_map, Function.comp_def] using
    validateSyntaxPattern_nonTerminals ctx
      (params.flatMap fun param =>
        TermParam.bodyName param :: TermParam.binderNames param)
      (params.map TermParam.bodyName) hbound

section SyntaxPatternValidationRegression

example : validateSyntaxPattern "fixture" ["x", "y"]
    [.nonTerminal "x", .nonTerminal "y"] = [] := by
  simp [validateSyntaxPattern, validateSyntaxPatternItems, validateSyntaxPatternItem]

example : validateSyntaxPattern "fixture" ["xs"]
    [.op (.map (.sep "xs" "," (some (.var "xs"))) ["x"]
      [.nonTerminal "x", .op (.opt [.nonTerminal "x"])])] = [] := by
  simp [validateSyntaxPattern, validateSyntaxPatternItems,
    validateSyntaxPatternItem, validateSyntaxPatternOp]

example : validateSyntaxPattern "fixture" ["xs"]
    [.op (.map (.sep "unused" "," (some (.var "missingSource"))) ["x"]
      [.op (.opt [.nonTerminal "missingBody"])])] =
      [mkValidationError "fixture" s!"unknown syntax parameter `{"missingSource"}`",
       mkValidationError "fixture" s!"unknown syntax parameter `{"missingBody"}`"] := by
  simp [validateSyntaxPattern, validateSyntaxPatternItems,
    validateSyntaxPatternItem, validateSyntaxPatternOp]

example : validateSyntaxPattern "fixture" ["xs"]
    [.op (.sep "missingCollection" "," none)] =
      [mkValidationError "fixture" s!"unknown syntax parameter `{"missingCollection"}`"] := by
  simp [validateSyntaxPattern, validateSyntaxPatternItems,
    validateSyntaxPatternItem, validateSyntaxPatternOp]

end SyntaxPatternValidationRegression

def validatePatternConstructors
    (ctx : String)
    (constructors : List GrammarRule)
    (pat : Pattern) : List ValidationError :=
  (Pattern.constructorRefs pat).flatMap fun (ctor, arity) =>
    match constructors.filter fun decl => decl.label == ctor with
    | [] => [mkValidationError ctx s!"unknown constructor `{ctor}/{arity}`"]
    | [decl] =>
        if decl.params.length == arity then
          []
        else
          [mkValidationError ctx
            s!"constructor `{ctor}` expects arity {decl.params.length}, got {arity}"]
    | _ => [mkValidationError ctx s!"ambiguous constructor `{ctor}/{arity}`"]

def validatePremises
    (ctx : String) (relations : List LogicRelationDecl) (premises : List Premise) :
    List ValidationError :=
  premises.flatMap fun prem =>
    prem.relationCalls.flatMap fun (relation, arity) =>
      match relations.filter fun decl =>
        decl.name == relation && decl.argTypes.length == arity with
      | [_] => []
      | [] => [mkValidationError ctx s!"unknown relation `{relation}/{arity}`"]
      | _ => [mkValidationError ctx s!"ambiguous relation `{relation}/{arity}`"]

/-- Free (unshadowed) fvar names of a pattern. -/
def patternFvarNames (bound : List String) (pattern : Pattern) : List String :=
  pattern.freeFvarNames.filter fun name => !(bound.contains name)

mutual

/-- Binder names introduced anywhere in a pattern. The recursion is structural,
through `patternBinderNamesList`, so the kernel evaluates it on a concrete
pattern. -/
def patternBinderNames : Pattern → List String
  | .bvar _ => []
  | .fvar _ => []
  | .apply _ args => patternBinderNamesList args
  | .lambda b body =>
      (match b with | some n => [n] | none => []) ++ patternBinderNames body
  | .multiLambda _ bs body => bs ++ patternBinderNames body
  | .subst a b => patternBinderNames a ++ patternBinderNames b
  | .collection _ elems _ => patternBinderNamesList elems
termination_by structural pattern => pattern

/-- Binder names introduced anywhere in a list of patterns, in order. -/
def patternBinderNamesList : List Pattern → List String
  | [] => []
  | pattern :: patterns => patternBinderNames pattern ++ patternBinderNamesList patterns
termination_by structural patterns => patterns

end

/-- The list form is the concatenation of the element forms. -/
@[simp] theorem patternBinderNamesList_eq_flatMap :
    ∀ patterns : List Pattern, patternBinderNamesList patterns = patterns.flatMap patternBinderNames
  | [] => rfl
  | pattern :: patterns =>
      congrArg (patternBinderNames pattern ++ ·) (patternBinderNamesList_eq_flatMap patterns)

def premisePatterns : Premise → List Pattern
  | .freshness fc => [fc.term]
  | .congruence l r => [l, r]
  | .scopedStep step => [step.source, step.target]
  | .relationQuery _ args => args
  | .forAll _ _ p => premisePatterns p

/-- Check each premise in its own local binder context. Quantified collection
parameters are named schema variables and do not add de Bruijn binders. -/
def premiseLocallyScoped : Premise → Bool
  | .freshness fc => fc.term.isWellScoped
  | .congruence source target =>
      source.isWellScoped && target.isWellScoped
  | .scopedStep step =>
      step.source.isWellScopedAt step.binders.length &&
        step.target.isWellScopedAt step.binders.length
  | .relationQuery _ args => args.all Pattern.isWellScoped
  | .forAll _ _ body => premiseLocallyScoped body

/-- All explicit sorts contributed by scoped step premises, including those
inside collection quantification. -/
def premiseStepTypeExprs : Premise → List TypeExpr
  | .freshness _ | .congruence _ _ | .relationQuery _ _ => []
  | .scopedStep step => step.resultType :: step.binders
  | .forAll _ _ body => premiseStepTypeExprs body

/-- Free fvars in a premise, respecting the local parameter of `forAll`. -/
def premiseFvarNames (bound : List String) : Premise → List String
  | .freshness fc => patternFvarNames bound fc.term
  | .congruence left right =>
      patternFvarNames bound left ++ patternFvarNames bound right
  | .scopedStep step =>
      patternFvarNames bound step.source ++ patternFvarNames bound step.target
  | .relationQuery _ args => args.flatMap (patternFvarNames bound)
  | .forAll _ param body => premiseFvarNames (param :: bound) body

/-- Fvars that may escape a successfully evaluated premise as new bindings in
the current generic premise semantics. Freshness is a check only; a `forAll`
parameter and bindings local to its body do not escape. Congruence matches its
target, and relation queries match their argument patterns against rows. -/
def premiseProducedFvarNames (bound : List String) : Premise → List String
  | .freshness _ => []
  | .congruence _ target => patternFvarNames bound target
  | .scopedStep step => patternFvarNames bound step.target
  | .relationQuery _ args => args.flatMap (patternFvarNames bound)
  | .forAll _ _ _ => []

def premiseForAllParams : Premise → List String
  | .forAll _ param p => param :: premiseForAllParams p
  | _ => []

/-- Anti-wildcard checks on one rule-shaped item (rewrite or equation):
(f) a free pattern variable sharing a name with ANY declared constructor label
    is a silent wildcard / arity misuse / typo — error;
(b) a binder or forAll-param named like a declared label is ambiguous
    authorship — error;
(d) a typeContext name colliding with a declared label — error;
(dangling) a right-hand-side variable bound neither on the left nor by an
    output-capable premise position leaks into outputs as a free atom — error. -/
def validateRulePatterns
    (ctx : String) (knownConstructors : List String)
    (typeContext : List (String × TypeExpr)) (premises : List Premise)
    (left right : Pattern) : List ValidationError :=
  let premPats := premises.flatMap premisePatterns
  let scopeErrors :=
    if left.isWellScoped && right.isWellScoped &&
        premises.all premiseLocallyScoped then
      []
    else
      [mkValidationError ctx "rule contains an out-of-scope de Bruijn index"]
  let labelCollisions :=
    ((patternFvarNames [] left ++ patternFvarNames [] right ++
        premises.flatMap (premiseFvarNames [])).eraseDups).flatMap fun n =>
      if knownConstructors.contains n then
        [mkValidationError ctx
          s!"pattern variable `{n}` collides with declared constructor label `{n}` (silent wildcard)"]
      else []
  let binderCollisions :=
    ((patternBinderNames left ++ patternBinderNames right ++
        premPats.flatMap patternBinderNames ++
        premises.flatMap premiseForAllParams).eraseDups).flatMap fun n =>
      if knownConstructors.contains n then
        [mkValidationError ctx
          s!"binder `{n}` shadows declared constructor label `{n}`"]
      else []
  let ctxCollisions :=
    typeContext.filterMap fun (n, _) =>
      if knownConstructors.contains n then
        some (mkValidationError ctx
          s!"typeContext declares `{n}` which is also a constructor label")
      else none
  let boundByLeftOrPremises :=
    patternFvarNames [] left ++ premises.flatMap (premiseProducedFvarNames [])
  let dangling :=
    ((patternFvarNames [] right).eraseDups).flatMap fun n =>
      if boundByLeftOrPremises.contains n || knownConstructors.contains n then []
      else
        [mkValidationError ctx
          s!"right-hand side variable `{n}` is bound neither on the left nor by a premise"]
  scopeErrors ++ labelCollisions ++ binderCollisions ++ ctxCollisions ++ dangling

/-- Validation errors contributed by one bidirectional equation schema.

This is the proof-facing decomposition of the equation component of
`LanguageDef.validate`, parallel to `validateRewrite`.  Giving equations a
named validator lets theory transformations discharge validation one mapped
schema at a time instead of unfolding the whole language gate. -/
def validateEquation (lang : LanguageDef) (equation : Equation) :
    List ValidationError :=
  let knownTypes := lang.typeNames
  let knownConstructors := lang.terms.map (·.label)
  let ctx := s!"equation {equation.name}"
  let ctxTypeErrs := equation.typeContext.flatMap fun (_, type) =>
    validateTypeExpr knownTypes ctx type
  let premiseTypeErrs := (equation.premises.flatMap premiseStepTypeExprs).flatMap
    (validateTypeExpr knownTypes (ctx ++ " premise"))
  let lhsCtorErrs :=
    validatePatternConstructors (ctx ++ " lhs") lang.terms equation.left
  let rhsCtorErrs :=
    validatePatternConstructors (ctx ++ " rhs") lang.terms equation.right
  let premiseCtorErrs := (equation.premises.flatMap premisePatterns).flatMap
    (validatePatternConstructors (ctx ++ " premise") lang.terms)
  let wildcardErrs :=
    validateRulePatterns ctx knownConstructors equation.typeContext
      equation.premises equation.left equation.right
  ctxTypeErrs ++ premiseTypeErrs ++ lhsCtorErrs ++ rhsCtorErrs ++
    premiseCtorErrs ++ wildcardErrs

/-- Validation errors contributed by one rewrite rule in a language.  This is
the proof-facing decomposition of the corresponding `LanguageDef.validate`
component; it uses the same constructor, relation, scope, and wildcard checks. -/
def validateRewrite (lang : LanguageDef) (rewrite : RewriteRule) :
    List ValidationError :=
  let knownTypes := lang.typeNames
  let knownConstructors := lang.terms.map (·.label)
  let ctx := s!"rewrite {rewrite.name}"
  let ctxTypeErrs := rewrite.typeContext.flatMap fun (_, type) =>
    validateTypeExpr knownTypes ctx type
  let premiseTypeErrs := (rewrite.premises.flatMap premiseStepTypeExprs).flatMap
    (validateTypeExpr knownTypes (ctx ++ " premise"))
  let lhsCtorErrs :=
    validatePatternConstructors (ctx ++ " lhs") lang.terms rewrite.left
  let rhsCtorErrs :=
    validatePatternConstructors (ctx ++ " rhs") lang.terms rewrite.right
  let premiseCtorErrs := (rewrite.premises.flatMap premisePatterns).flatMap
    (validatePatternConstructors (ctx ++ " premise") lang.terms)
  let wildcardErrs :=
    validateRulePatterns ctx knownConstructors rewrite.typeContext
      rewrite.premises rewrite.left rewrite.right
  ctxTypeErrs ++ premiseTypeErrs ++ lhsCtorErrs ++ rhsCtorErrs ++
    premiseCtorErrs ++ wildcardErrs

private def reflectiveConstructorErrors
    (lang : LanguageDef) (context role constructor resultSort argumentSort : String) :
    List ValidationError :=
  match lang.terms.filter fun term => term.label == constructor with
  | [] => [mkValidationError context s!"unknown {role} constructor `{constructor}`"]
  | [term] =>
      match term.params with
      | [.simple _ (.base actualArgument)] =>
          (if term.category == resultSort then [] else
            [mkValidationError context
              s!"{role} constructor `{constructor}` returns `{term.category}`, expected `{resultSort}`"]) ++
          (if actualArgument == argumentSort then [] else
            [mkValidationError context
              s!"{role} constructor `{constructor}` accepts `{actualArgument}`, expected `{argumentSort}`"])
      | _ => [mkValidationError context
          s!"{role} constructor `{constructor}` must have one simple `{argumentSort}` parameter"]
  | _ => [mkValidationError context s!"ambiguous {role} constructor `{constructor}`"]

private def reflectiveUnitErrors
    (lang : LanguageDef) (context constructor processSort : String) :
    List ValidationError :=
  match lang.terms.filter fun term => term.label == constructor with
  | [] => [mkValidationError context s!"unknown parallel unit constructor `{constructor}`"]
  | [term] =>
      (if term.params.isEmpty then [] else
        [mkValidationError context
          s!"parallel unit constructor `{constructor}` must be nullary"]) ++
      (if term.category == processSort then [] else
        [mkValidationError context
          s!"parallel unit constructor `{constructor}` returns `{term.category}`, expected `{processSort}`"])
  | _ => [mkValidationError context s!"ambiguous parallel unit constructor `{constructor}`"]

private def reflectiveOutputErrors
    (lang : LanguageDef) (context constructor processSort nameSort : String) :
    List ValidationError :=
  match lang.terms.filter fun term => term.label == constructor with
  | [] => [mkValidationError context s!"unknown output constructor `{constructor}`"]
  | [term] =>
      (if term.category == processSort then [] else
        [mkValidationError context
          s!"output constructor `{constructor}` returns `{term.category}`, expected `{processSort}`"]) ++
      (match term.params with
      | [.simple _ (.base actualName), .simple _ (.base actualProcess)] =>
          (if actualName == nameSort then [] else
            [mkValidationError context
              s!"output constructor `{constructor}` channel has sort `{actualName}`, expected `{nameSort}`"]) ++
          (if actualProcess == processSort then [] else
            [mkValidationError context
              s!"output constructor `{constructor}` payload has sort `{actualProcess}`, expected `{processSort}`"])
      | _ => [mkValidationError context
          s!"output constructor `{constructor}` must have simple `{nameSort}`, `{processSort}` parameters"])
  | _ => [mkValidationError context s!"ambiguous output constructor `{constructor}`"]

private def reflectiveInputErrors
    (lang : LanguageDef) (context constructor processSort nameSort : String) :
    List ValidationError :=
  match lang.terms.filter fun term => term.label == constructor with
  | [] => [mkValidationError context s!"unknown input constructor `{constructor}`"]
  | [term] =>
      (if term.category == processSort then [] else
        [mkValidationError context
          s!"input constructor `{constructor}` returns `{term.category}`, expected `{processSort}`"]) ++
      (match term.params with
      | [.simple _ (.base actualName),
          .abstraction _ (.arrow (.base binderSort) (.base bodySort))] =>
          (if actualName == nameSort then [] else
            [mkValidationError context
              s!"input constructor `{constructor}` channel has sort `{actualName}`, expected `{nameSort}`"]) ++
          (if binderSort == nameSort then [] else
            [mkValidationError context
              s!"input constructor `{constructor}` binds `{binderSort}`, expected `{nameSort}`"]) ++
          (if bodySort == processSort then [] else
            [mkValidationError context
              s!"input constructor `{constructor}` body has sort `{bodySort}`, expected `{processSort}`"])
      | _ => [mkValidationError context
          s!"input constructor `{constructor}` must have a simple `{nameSort}` channel and `{nameSort} -> {processSort}` abstraction"])
  | _ => [mkValidationError context s!"ambiguous input constructor `{constructor}`"]

private def isQuoteDropEquation
    (declaration : ReflectivePresentationDecl) (equation : Equation) : Bool :=
  let forward :=
    match equation.left, equation.right with
    | .apply quote [.apply drop [.fvar leftName]], .fvar rightName =>
        quote == declaration.quoteConstructor &&
          drop == declaration.dropConstructor && leftName == rightName
    | _, _ => false
  let reverse :=
    match equation.right, equation.left with
    | .apply quote [.apply drop [.fvar rightName]], .fvar leftName =>
        quote == declaration.quoteConstructor &&
          drop == declaration.dropConstructor && leftName == rightName
    | _, _ => false
  forward || reverse

/-- A closure view's context constructor must lie outside the signature: a body
that already contains `κ(v)` would otherwise share its closure with a body that
mentions the eliminated binder, while their apply views differ. -/
private def reflectiveScopeErrors (lang : LanguageDef) (context : String) (scope : QuoteScope) :
    List ValidationError :=
  match scope.contextConstructor? with
  | some constructor =>
      if lang.terms.any (fun term => term.label == constructor) then
        [mkValidationError context
          s!"closure context constructor `{constructor}` must lie outside the signature"]
      else []
  | none => []

/-- Cross-reference and signature checks for one authored reflective
presentation.  These checks make the declaration data fail closed before an
engine may interpret it. -/
def validateReflectivePresentation
    (lang : LanguageDef) (declaration : ReflectivePresentationDecl) :
    List ValidationError :=
  let context := s!"reflective presentation {declaration.name}"
  let sortErrors :=
    (if declaration.processSort ∈ lang.typeNames then [] else
      [mkValidationError context s!"unknown process sort `{declaration.processSort}`"]) ++
    (if declaration.nameSort ∈ lang.typeNames then [] else
      [mkValidationError context s!"unknown name sort `{declaration.nameSort}`"]) ++
    (if declaration.quoteConstructor == declaration.dropConstructor then
      [mkValidationError context "quote and drop constructors must be distinct"] else [])
  let quoteErrors := reflectiveConstructorErrors lang context "quote"
    declaration.quoteConstructor declaration.nameSort declaration.processSort
  let dropErrors := reflectiveConstructorErrors lang context "drop"
    declaration.dropConstructor declaration.processSort declaration.nameSort
  let unitErrors := reflectiveUnitErrors lang context
    declaration.parallelUnitConstructor declaration.processSort
  let equationErrors :=
    match lang.equations.filter fun equation =>
        equation.name == declaration.quoteDropEquation with
    | [] => [mkValidationError context
        s!"unknown quote-drop equation `{declaration.quoteDropEquation}`"]
    | [equation] =>
        if isQuoteDropEquation declaration equation then [] else
          [mkValidationError context
            s!"equation `{declaration.quoteDropEquation}` does not have the declared quote-drop shape"]
    | _ => [mkValidationError context
        s!"ambiguous quote-drop equation `{declaration.quoteDropEquation}`"]
  let scopeErrors := reflectiveScopeErrors lang context declaration.quoteScope
  sortErrors ++ quoteErrors ++ dropErrors ++ unitErrors ++ equationErrors ++ scopeErrors

/-- A reflective presentation passes the exact validator when its sorts are
present, its quote and drop labels differ, its quote/drop/unit constructors are uniquely
resolved with the declared profiles, its named equation is uniquely
resolved with the declared quote-drop shape, and a closure view's context
constructor lies outside the signature.  This exposes the mathematical
validation obligations without exposing the validator's private scan helpers. -/
theorem validateReflectivePresentation_eq_nil_of_unique
    (lang : LanguageDef) (declaration : ReflectivePresentationDecl)
    (quote drop unit : GrammarRule) (equation : Equation)
    (quoteParameter dropParameter equationVariable : String)
    (processSort : declaration.processSort ∈ lang.typeNames)
    (nameSort : declaration.nameSort ∈ lang.typeNames)
    (quoteDropDistinct : declaration.quoteConstructor ≠ declaration.dropConstructor)
    (quoteUnique :
      lang.terms.filter (fun term => term.label == declaration.quoteConstructor) =
        [quote])
    (quoteCategory : quote.category = declaration.nameSort)
    (quoteParameters : quote.params =
      [.simple quoteParameter (.base declaration.processSort)])
    (dropUnique :
      lang.terms.filter (fun term => term.label == declaration.dropConstructor) =
        [drop])
    (dropCategory : drop.category = declaration.processSort)
    (dropParameters : drop.params =
      [.simple dropParameter (.base declaration.nameSort)])
    (unitUnique :
      lang.terms.filter
          (fun term => term.label == declaration.parallelUnitConstructor) =
        [unit])
    (unitCategory : unit.category = declaration.processSort)
    (unitParameters : unit.params = [])
    (equationUnique :
      lang.equations.filter
          (fun candidate => candidate.name == declaration.quoteDropEquation) =
        [equation])
    (equationShape :
      (equation.left = .apply declaration.quoteConstructor
          [.apply declaration.dropConstructor [.fvar equationVariable]] ∧
        equation.right = .fvar equationVariable) ∨
      (equation.right = .apply declaration.quoteConstructor
          [.apply declaration.dropConstructor [.fvar equationVariable]] ∧
        equation.left = .fvar equationVariable))
    (contextFresh : ∀ constructor, declaration.quoteScope.contextConstructor? = some constructor →
      lang.terms.any (fun term => term.label == constructor) = false) :
    lang.validateReflectivePresentation declaration = [] := by
  have scopeErrors : reflectiveScopeErrors lang s!"reflective presentation {declaration.name}"
      declaration.quoteScope = [] := by
    unfold reflectiveScopeErrors
    cases found : declaration.quoteScope.contextConstructor? with
    | none => rfl
    | some constructor => simp [contextFresh constructor found]
  rcases equationShape with forward | reverse
  · simp [validateReflectivePresentation, reflectiveConstructorErrors, scopeErrors,
      reflectiveUnitErrors, isQuoteDropEquation, processSort, nameSort,
      quoteDropDistinct, quoteUnique, quoteCategory, quoteParameters, dropUnique,
      dropCategory, dropParameters, unitUnique, unitCategory, unitParameters,
      equationUnique, forward.1, forward.2]
  · simp [validateReflectivePresentation, reflectiveConstructorErrors, scopeErrors,
      reflectiveUnitErrors, isQuoteDropEquation, processSort, nameSort,
      quoteDropDistinct, quoteUnique, quoteCategory, quoteParameters, dropUnique,
      dropCategory, dropParameters, unitUnique, unitCategory, unitParameters,
      equationUnique, reverse.1, reverse.2]

/-- In a signature with unique constructor labels, filtering for the label of
an authored constructor returns exactly that constructor. -/
theorem filter_terms_by_label_eq_singleton
    (terms : List GrammarRule) (term : GrammarRule)
    (labelsNodup : (terms.map (·.label)).Nodup)
    (membership : term ∈ terms) :
    terms.filter (fun candidate => candidate.label == term.label) = [term] := by
  induction terms with
  | nil => simp at membership
  | cons head tail inductionHypothesis =>
      simp only [List.map_cons, List.nodup_cons] at labelsNodup
      rcases labelsNodup with ⟨headFresh, tailNodup⟩
      rcases List.mem_cons.mp membership with equality | tailMembership
      · subst head
        simp only [List.filter_cons, beq_self_eq_true, if_true]
        have tailFilter :
            tail.filter (fun candidate => candidate.label == term.label) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro candidate candidateMembership
          have candidateLabelMembership : candidate.label ∈ tail.map (·.label) :=
            List.mem_map.mpr ⟨candidate, candidateMembership, rfl⟩
          have different : candidate.label ≠ term.label := by
            intro equality
            apply headFresh
            simpa [equality] using candidateLabelMembership
          simp [different]
        rw [tailFilter]
      · have different : head.label ≠ term.label := by
          intro equality
          apply headFresh
          exact List.mem_map.mpr ⟨term, tailMembership, equality.symm⟩
        simp [different,
          inductionHypothesis tailNodup tailMembership]

/-- In a static theory with unique equation names, filtering for an authored
equation's name returns exactly that equation. -/
theorem filter_equations_by_name_eq_singleton
    (equations : List Equation) (equation : Equation)
    (namesNodup : (equations.map (·.name)).Nodup)
    (membership : equation ∈ equations) :
    equations.filter (fun candidate => candidate.name == equation.name) =
      [equation] := by
  induction equations with
  | nil => simp at membership
  | cons head tail inductionHypothesis =>
      simp only [List.map_cons, List.nodup_cons] at namesNodup
      rcases namesNodup with ⟨headFresh, tailNodup⟩
      rcases List.mem_cons.mp membership with equality | tailMembership
      · subst head
        simp only [List.filter_cons, beq_self_eq_true, if_true]
        have tailFilter :
            tail.filter (fun candidate => candidate.name == equation.name) =
              [] := by
          apply List.filter_eq_nil_iff.mpr
          intro candidate candidateMembership
          have candidateNameMembership : candidate.name ∈ tail.map (·.name) :=
            List.mem_map.mpr ⟨candidate, candidateMembership, rfl⟩
          have different : candidate.name ≠ equation.name := by
            intro equality
            apply headFresh
            simpa [equality] using candidateNameMembership
          simp [different]
        rw [tailFilter]
      · have different : head.name ≠ equation.name := by
          intro equality
          apply headFresh
          exact List.mem_map.mpr ⟨equation, tailMembership, equality.symm⟩
        simp [different,
          inductionHypothesis tailNodup tailMembership]

/-- Filtering a declaration list by the string key of one of its members
returns exactly that member whenever the authored keys are unique. -/
theorem filter_by_string_key_eq_singleton
    {Declaration : Type} (key : Declaration → String)
    (declarations : List Declaration) (declaration : Declaration)
    (keysNodup : (declarations.map key).Nodup)
    (membership : declaration ∈ declarations) :
    declarations.filter
        (fun candidate => key candidate == key declaration) =
      [declaration] := by
  induction declarations with
  | nil => simp at membership
  | cons head tail inductionHypothesis =>
      simp only [List.map_cons, List.nodup_cons] at keysNodup
      rcases keysNodup with ⟨headFresh, tailNodup⟩
      rcases List.mem_cons.mp membership with equality | tailMembership
      · subst head
        simp only [List.filter_cons, beq_self_eq_true, if_true]
        have tailFilter :
            tail.filter (fun candidate => key candidate == key declaration) =
              [] := by
          apply List.filter_eq_nil_iff.mpr
          intro candidate candidateMembership
          have candidateKeyMembership : key candidate ∈ tail.map key :=
            List.mem_map.mpr ⟨candidate, candidateMembership, rfl⟩
          have different : key candidate ≠ key declaration := by
            intro keyEquality
            apply headFresh
            simpa [keyEquality] using candidateKeyMembership
          simp [different]
        rw [tailFilter]
      · have different : key head ≠ key declaration := by
          intro keyEquality
          apply headFresh
          exact List.mem_map.mpr
            ⟨declaration, tailMembership, keyEquality.symm⟩
        simp [different,
          inductionHypothesis tailNodup tailMembership]

/-- The exact quote/drop shape recognized by reflective validation, exposed
without exposing the validator's private scan implementation. -/
def QuoteDropShape (declaration : ReflectivePresentationDecl)
    (equation : Equation) : Prop :=
  isQuoteDropEquation declaration equation = true

/-- Structural characterization of the exact quote/drop equation accepted by
the reflective validator.  Downstream transports can use this theorem without
depending on the validator's private Boolean recognizer. -/
theorem quoteDropShape_iff
    (declaration : ReflectivePresentationDecl) (equation : Equation) :
    QuoteDropShape declaration equation ↔
      ∃ equationVariable,
        (equation.left = .apply declaration.quoteConstructor
            [.apply declaration.dropConstructor [.fvar equationVariable]] ∧
          equation.right = .fvar equationVariable) ∨
        (equation.right = .apply declaration.quoteConstructor
            [.apply declaration.dropConstructor [.fvar equationVariable]] ∧
          equation.left = .fvar equationVariable) := by
  unfold QuoteDropShape
  constructor
  · intro shape
    unfold isQuoteDropEquation at shape
    split at shape <;> split at shape <;> simp_all
  · rintro ⟨equationVariable, forward | reverse⟩
    · simp [isQuoteDropEquation, forward.1, forward.2]
    · simp [isQuoteDropEquation, reverse.1, reverse.2]

/-- Explicit evidence recovered from a successful reflective-presentation
validation.  The data records the unique declarations selected by the
validator and their exact profile facts. -/
structure ReflectivePresentationWitness (lang : LanguageDef)
    (declaration : ReflectivePresentationDecl) where
  quote : GrammarRule
  drop : GrammarRule
  unit : GrammarRule
  equation : Equation
  quoteParameter : String
  dropParameter : String
  processSort : declaration.processSort ∈ lang.typeNames
  nameSort : declaration.nameSort ∈ lang.typeNames
  quoteDropDistinct : declaration.quoteConstructor ≠ declaration.dropConstructor
  quoteUnique :
    lang.terms.filter (fun term => term.label == declaration.quoteConstructor) =
      [quote]
  quoteCategory : quote.category = declaration.nameSort
  quoteParameters : quote.params =
    [.simple quoteParameter (.base declaration.processSort)]
  dropUnique :
    lang.terms.filter (fun term => term.label == declaration.dropConstructor) =
      [drop]
  dropCategory : drop.category = declaration.processSort
  dropParameters : drop.params =
    [.simple dropParameter (.base declaration.nameSort)]
  unitUnique :
    lang.terms.filter
        (fun term => term.label == declaration.parallelUnitConstructor) =
      [unit]
  unitCategory : unit.category = declaration.processSort
  unitParameters : unit.params = []
  equationUnique :
    lang.equations.filter
        (fun candidate => candidate.name == declaration.quoteDropEquation) =
      [equation]
  equationShape : QuoteDropShape declaration equation
  contextFresh : ∀ constructor, declaration.quoteScope.contextConstructor? = some constructor →
    lang.terms.any (fun term => term.label == constructor) = false

private theorem reflectiveScopeErrors_eq_nil_iff (lang : LanguageDef) (context : String)
    (scope : QuoteScope) :
    reflectiveScopeErrors lang context scope = [] ↔
      ∀ constructor, scope.contextConstructor? = some constructor →
        lang.terms.any (fun term => term.label == constructor) = false := by
  unfold reflectiveScopeErrors
  cases found : scope.contextConstructor? with
  | none => simp
  | some constructor =>
      cases present : lang.terms.any (fun term => term.label == constructor) with
      | true =>
          exact ⟨fun clean => by simp [present] at clean, fun fresh => by
            have absent := fresh constructor rfl
            rw [present] at absent
            cases absent⟩
      | false =>
          exact ⟨fun _ other same => by cases same; exact present, fun _ => by simp [present]⟩

/-- The explicit witness is sufficient for the exact existing validator. -/
theorem ReflectivePresentationWitness.validate
    {lang : LanguageDef} {declaration : ReflectivePresentationDecl}
    (witness : ReflectivePresentationWitness lang declaration) :
    lang.validateReflectivePresentation declaration = [] := by
  have equationShape := witness.equationShape
  unfold QuoteDropShape at equationShape
  have scopeErrors := (reflectiveScopeErrors_eq_nil_iff lang
    s!"reflective presentation {declaration.name}" declaration.quoteScope).mpr witness.contextFresh
  simp [validateReflectivePresentation, reflectiveConstructorErrors, scopeErrors,
    reflectiveUnitErrors, witness.processSort, witness.nameSort,
    witness.quoteDropDistinct, witness.quoteUnique, witness.quoteCategory,
    witness.quoteParameters, witness.dropUnique, witness.dropCategory,
    witness.dropParameters, witness.unitUnique, witness.unitCategory,
    witness.unitParameters, witness.equationUnique, equationShape]

private theorem reflectiveConstructorWitness_of_errors_eq_nil
    (lang : LanguageDef) (context role constructor resultSort argumentSort : String)
    (clean : reflectiveConstructorErrors lang context role constructor
      resultSort argumentSort = []) :
    ∃ term parameterName,
      lang.terms.filter (fun candidate => candidate.label == constructor) =
          [term] ∧
        term.category = resultSort ∧
        term.params = [.simple parameterName (.base argumentSort)] := by
  generalize filterEquality :
      lang.terms.filter (fun candidate => candidate.label == constructor) =
        filtered at clean
  cases filtered with
  | nil => simp [reflectiveConstructorErrors, filterEquality] at clean
  | cons term tail =>
      cases tail with
      | cons next rest =>
          simp [reflectiveConstructorErrors, filterEquality] at clean
      | nil =>
          generalize parameterEquality : term.params = parameters at clean
          cases parameters with
          | nil =>
              simp [reflectiveConstructorErrors, filterEquality,
                parameterEquality] at clean
          | cons parameter remaining =>
              cases remaining with
              | cons next rest =>
                  simp [reflectiveConstructorErrors, filterEquality,
                    parameterEquality] at clean
              | nil =>
                  cases parameter with
                  | abstractionNamed binder name type =>
                      simp [reflectiveConstructorErrors, filterEquality,
                        parameterEquality] at clean
                  | multiAbstractionNamed binders name type =>
                      simp [reflectiveConstructorErrors, filterEquality,
                        parameterEquality] at clean
                  | simple parameterName type =>
                      cases type with
                      | arrow domain codomain =>
                          simp [reflectiveConstructorErrors, filterEquality,
                            parameterEquality] at clean
                      | multiBinder body =>
                          simp [reflectiveConstructorErrors, filterEquality,
                            parameterEquality] at clean
                      | collection collectionType element =>
                          simp [reflectiveConstructorErrors, filterEquality,
                            parameterEquality] at clean
                      | base actualSort =>
                          simp [reflectiveConstructorErrors, filterEquality,
                            parameterEquality] at clean
                          rcases clean with ⟨categoryEquality, sortEquality⟩
                          subst actualSort
                          exact ⟨term, parameterName, rfl,
                            categoryEquality, parameterEquality⟩

private theorem reflectiveUnitWitness_of_errors_eq_nil
    (lang : LanguageDef) (context constructor processSort : String)
    (clean : reflectiveUnitErrors lang context constructor processSort = []) :
    ∃ term,
      lang.terms.filter (fun candidate => candidate.label == constructor) =
          [term] ∧
        term.category = processSort ∧ term.params = [] := by
  generalize filterEquality :
      lang.terms.filter (fun candidate => candidate.label == constructor) =
        filtered at clean
  cases filtered with
  | nil => simp [reflectiveUnitErrors, filterEquality] at clean
  | cons term tail =>
      cases tail with
      | cons next rest => simp [reflectiveUnitErrors, filterEquality] at clean
      | nil =>
          generalize parameterEquality : term.params = parameters at clean
          cases parameters with
          | cons parameter remaining =>
              simp [reflectiveUnitErrors, filterEquality,
                parameterEquality] at clean
          | nil =>
              simp [reflectiveUnitErrors, filterEquality,
                parameterEquality] at clean
              exact ⟨term, rfl, clean, parameterEquality⟩

private theorem reflectiveEquationWitness_of_errors_eq_nil
    (lang : LanguageDef) (declaration : ReflectivePresentationDecl)
    (clean :
      (match lang.equations.filter fun equation =>
          equation.name == declaration.quoteDropEquation with
      | [] => [mkValidationError s!"reflective presentation {declaration.name}"
          s!"unknown quote-drop equation `{declaration.quoteDropEquation}`"]
      | [equation] =>
          if isQuoteDropEquation declaration equation then [] else
            [mkValidationError s!"reflective presentation {declaration.name}"
              s!"equation `{declaration.quoteDropEquation}` does not have the declared quote-drop shape"]
      | _ => [mkValidationError s!"reflective presentation {declaration.name}"
          s!"ambiguous quote-drop equation `{declaration.quoteDropEquation}`"]) = []) :
    ∃ equation,
      lang.equations.filter
          (fun candidate => candidate.name == declaration.quoteDropEquation) =
          [equation] ∧
        QuoteDropShape declaration equation := by
  generalize filterEquality :
      lang.equations.filter
          (fun candidate => candidate.name == declaration.quoteDropEquation) =
        filtered at clean
  cases filtered with
  | nil => simp at clean
  | cons equation tail =>
      cases tail with
      | cons next rest => simp at clean
      | nil =>
          by_cases shape : isQuoteDropEquation declaration equation = true
          · exact ⟨equation, rfl, shape⟩
          · have falseShape : isQuoteDropEquation declaration equation = false :=
              Bool.eq_false_of_not_eq_true shape
            simp [falseShape] at clean

/-- Successful reflective validation yields the unique declarations and
profile facts that the validator checked. -/
theorem reflectivePresentationWitness_of_validate_eq_nil
    (lang : LanguageDef) (declaration : ReflectivePresentationDecl)
    (clean : lang.validateReflectivePresentation declaration = []) :
    Nonempty (ReflectivePresentationWitness lang declaration) := by
  unfold validateReflectivePresentation at clean
  simp only [List.append_eq_nil_iff] at clean
  have sortClean :
      ((if declaration.processSort ∈ lang.typeNames then [] else
          [mkValidationError s!"reflective presentation {declaration.name}"
            s!"unknown process sort `{declaration.processSort}`"]) ++
        (if declaration.nameSort ∈ lang.typeNames then [] else
          [mkValidationError s!"reflective presentation {declaration.name}"
            s!"unknown name sort `{declaration.nameSort}`"]) ++
        (if declaration.quoteConstructor == declaration.dropConstructor then
          [mkValidationError s!"reflective presentation {declaration.name}"
            "quote and drop constructors must be distinct"] else [])) = [] := by
    aesop
  have quoteClean := clean.1.1.1.1.2
  have dropClean := clean.1.1.1.2
  have unitClean := clean.1.1.2
  have equationClean := clean.1.2
  have contextFresh := (reflectiveScopeErrors_eq_nil_iff _ _ _).mp clean.2
  have processSort : declaration.processSort ∈ lang.typeNames := by
    by_contra absent
    simp [absent] at sortClean
  have nameSort : declaration.nameSort ∈ lang.typeNames := by
    by_contra absent
    simp [absent] at sortClean
  have quoteDropDistinct : declaration.quoteConstructor ≠ declaration.dropConstructor := by
    intro equality
    simp [equality] at sortClean
  rcases reflectiveConstructorWitness_of_errors_eq_nil _ _ "quote" _ _ _
      quoteClean with
    ⟨quote, quoteParameter, quoteUnique, quoteCategory, quoteParameters⟩
  rcases reflectiveConstructorWitness_of_errors_eq_nil _ _ "drop" _ _ _
      dropClean with
    ⟨drop, dropParameter, dropUnique, dropCategory, dropParameters⟩
  rcases reflectiveUnitWitness_of_errors_eq_nil _ _ _ _ unitClean with
    ⟨unit, unitUnique, unitCategory, unitParameters⟩
  rcases reflectiveEquationWitness_of_errors_eq_nil lang declaration
      equationClean with
    ⟨equation, equationUnique, equationShape⟩
  exact ⟨{
    quote := quote
    drop := drop
    unit := unit
    equation := equation
    quoteParameter := quoteParameter
    dropParameter := dropParameter
    processSort := processSort
    nameSort := nameSort
    quoteDropDistinct := quoteDropDistinct
    quoteUnique := quoteUnique
    quoteCategory := quoteCategory
    quoteParameters := quoteParameters
    dropUnique := dropUnique
    dropCategory := dropCategory
    dropParameters := dropParameters
    unitUnique := unitUnique
    unitCategory := unitCategory
    unitParameters := unitParameters
    equationUnique := equationUnique
    equationShape := equationShape
    contextFresh := contextFresh }⟩

private def reflectivePresentationReferenceErrors
    (presentations : List ReflectivePresentationDecl)
    (context role presentationName : String) :
    List ValidationError :=
  match presentations.filter fun presentation =>
      presentation.name == presentationName with
  | [_] => []
  | [] => [mkValidationError context
      s!"unknown {role} presentation `{presentationName}`"]
  | _ => [mkValidationError context
      s!"ambiguous {role} presentation `{presentationName}`"]

/-- Cross-reference checks for one rule-local reflective interpretation. -/
def validateReflectiveRule
    (lang : LanguageDef) (presentations : List ReflectivePresentationDecl)
    (declaration : ReflectiveRuleDecl) :
    List ValidationError :=
  let context := s!"reflective rule {declaration.name}"
  let rewriteErrors :=
    match lang.rewrites.filter fun rewrite =>
        rewrite.name == declaration.rewriteRule with
    | [_] => []
    | [] => [mkValidationError context
        s!"unknown selected rewrite rule `{declaration.rewriteRule}`"]
    | _ => [mkValidationError context
        s!"ambiguous selected rewrite rule `{declaration.rewriteRule}`"]
  rewriteErrors ++
    reflectivePresentationReferenceErrors presentations context "matching"
      declaration.matchingPresentation ++
    reflectivePresentationReferenceErrors presentations context "substitution"
      declaration.substitutionPresentation

/-- A selector for an absent rewrite is rejected independently of its
presentation references. -/
theorem validateReflectiveRule_ne_nil_of_missing_rewrite
    (lang : LanguageDef) (presentations : List ReflectivePresentationDecl)
    (declaration : ReflectiveRuleDecl)
    (missing :
      lang.rewrites.filter
          (fun rewrite => rewrite.name == declaration.rewriteRule) = []) :
    validateReflectiveRule lang presentations declaration ≠ [] := by
  simp [validateReflectiveRule, missing]

/-- Exact declarations selected by a valid rule-local reflective
interpretation.  This is the public proof interface for transporting
reflective compiler data without depending on the validator's private list
scans. -/
structure ReflectiveRuleWitness (lang : LanguageDef)
    (presentations : List ReflectivePresentationDecl)
    (declaration : ReflectiveRuleDecl) where
  rewrite : RewriteRule
  matchingPresentation : ReflectivePresentationDecl
  substitutionPresentation : ReflectivePresentationDecl
  rewriteUnique :
    lang.rewrites.filter
        (fun candidate => candidate.name == declaration.rewriteRule) =
      [rewrite]
  matchingUnique :
    presentations.filter
        (fun candidate => candidate.name == declaration.matchingPresentation) =
      [matchingPresentation]
  substitutionUnique :
    presentations.filter
        (fun candidate =>
          candidate.name == declaration.substitutionPresentation) =
      [substitutionPresentation]

/-- The explicit rule witness is sufficient for the exact existing
validator. -/
theorem ReflectiveRuleWitness.validate
    {lang : LanguageDef} {presentations : List ReflectivePresentationDecl}
    {declaration : ReflectiveRuleDecl}
    (witness : ReflectiveRuleWitness lang presentations declaration) :
    validateReflectiveRule lang presentations declaration = [] := by
  simp [validateReflectiveRule, reflectivePresentationReferenceErrors,
    witness.rewriteUnique, witness.matchingUnique,
    witness.substitutionUnique]

private theorem reflectiveRuleRewriteWitness_of_errors_eq_nil
    (lang : LanguageDef) (declaration : ReflectiveRuleDecl)
    (clean :
      (match lang.rewrites.filter fun rewrite =>
          rewrite.name == declaration.rewriteRule with
      | [_] => []
      | [] => [mkValidationError s!"reflective rule {declaration.name}"
          s!"unknown selected rewrite rule `{declaration.rewriteRule}`"]
      | _ => [mkValidationError s!"reflective rule {declaration.name}"
          s!"ambiguous selected rewrite rule `{declaration.rewriteRule}`"]) =
        []) :
    ∃ rewrite,
      lang.rewrites.filter
          (fun candidate => candidate.name == declaration.rewriteRule) =
        [rewrite] := by
  generalize filterEquality :
      lang.rewrites.filter
          (fun candidate => candidate.name == declaration.rewriteRule) =
        filtered at clean
  cases filtered with
  | nil => simp at clean
  | cons rewrite tail =>
      cases tail with
      | nil => exact ⟨rewrite, rfl⟩
      | cons next rest => simp at clean

private theorem reflectivePresentationReferenceWitness_of_errors_eq_nil
    (presentations : List ReflectivePresentationDecl)
    (context role presentationName : String)
    (clean : reflectivePresentationReferenceErrors presentations context role
      presentationName = []) :
    ∃ presentation,
      presentations.filter
          (fun candidate => candidate.name == presentationName) =
        [presentation] := by
  unfold reflectivePresentationReferenceErrors at clean
  generalize filterEquality :
      presentations.filter
          (fun candidate => candidate.name == presentationName) =
        filtered at clean
  cases filtered with
  | nil => simp at clean
  | cons presentation tail =>
      cases tail with
      | nil => exact ⟨presentation, rfl⟩
      | cons next rest => simp at clean

/-- Successful rule-local reflective validation exposes the exact rewrite
and presentation declarations selected by the authored names. -/
theorem reflectiveRuleWitness_of_validate_eq_nil
    (lang : LanguageDef) (presentations : List ReflectivePresentationDecl)
    (declaration : ReflectiveRuleDecl)
    (clean : validateReflectiveRule lang presentations declaration = []) :
    Nonempty (ReflectiveRuleWitness lang presentations declaration) := by
  unfold validateReflectiveRule at clean
  simp only [List.append_eq_nil_iff] at clean
  rcases reflectiveRuleRewriteWitness_of_errors_eq_nil lang declaration
      clean.1.1 with ⟨rewrite, rewriteUnique⟩
  rcases reflectivePresentationReferenceWitness_of_errors_eq_nil presentations
      s!"reflective rule {declaration.name}" "matching"
      declaration.matchingPresentation clean.1.2 with
    ⟨matchingPresentation, matchingUnique⟩
  rcases reflectivePresentationReferenceWitness_of_errors_eq_nil presentations
      s!"reflective rule {declaration.name}" "substitution"
      declaration.substitutionPresentation clean.2 with
    ⟨substitutionPresentation, substitutionUnique⟩
  exact ⟨{
    rewrite := rewrite
    matchingPresentation := matchingPresentation
    substitutionPresentation := substitutionPresentation
    rewriteUnique := rewriteUnique
    matchingUnique := matchingUnique
    substitutionUnique := substitutionUnique }⟩

/-- Validation errors contributed by one constructor declaration in a
language.  Naming this row validator makes conservative language extension a
theorem about the stability of individual authored declarations rather than a
second whole-language computation. -/
@[simp] def validateTerm (lang : LanguageDef) (term : GrammarRule) :
    List ValidationError :=
  let ctx := s!"term {term.label}"
  let paramNames :=
    term.params.flatMap fun param =>
      TermParam.bodyName param :: TermParam.binderNames param
  let categoryErrs :=
    if term.category ∈ lang.typeNames then []
    else [mkValidationError ctx s!"unknown category `{term.category}`"]
  let paramTypeErrs := term.params.flatMap fun param =>
    validateTypeExpr lang.typeNames ctx (TermParam.typeExpr param)
  let syntaxErrs := validateSyntaxPattern ctx paramNames term.syntaxPattern
  categoryErrs ++ paramTypeErrs ++ syntaxErrs

/-- Generic semantic validation for an authored `LanguageDef`.
    This complements macro-time parsing checks with cross-reference checks on
    types, constructor names, relation names, and syntax-parameter usage. -/
def validate (lang : LanguageDef) : List ValidationError :=
  let knownTypes := lang.typeNames
  let knownConstructors := lang.terms.map (·.label)
  let typeDupErrs := duplicateErrors lang.name "type" knownTypes
  let ctorDupErrs := duplicateErrors lang.name "constructor" knownConstructors
  let equationDupErrs := duplicateErrors lang.name "equation" (lang.equations.map (·.name))
  let rewriteDupErrs := duplicateErrors lang.name "rewrite rule" (lang.rewrites.map (·.name))
  let termErrs := lang.terms.flatMap (validateTerm lang)
  let equationErrs := lang.equations.flatMap (validateEquation lang)
  let rewriteErrs := lang.rewrites.flatMap (validateRewrite lang)
  typeDupErrs ++ ctorDupErrs ++ equationDupErrs ++ rewriteDupErrs ++
    termErrs ++ equationErrs ++ rewriteErrs

private theorem termValidationErrors_eq_nil_of_validate_eq_nil
    (lang : LanguageDef) (valid : lang.validate = []) :
    lang.terms.flatMap (validateTerm lang) = [] := by
  unfold validate at valid
  simp only [List.append_eq_nil_iff] at valid
  aesop

/-- Every constructor row of a validated presentation remains individually
checkable against that same presentation. -/
theorem validateTerm_eq_nil_of_validate_eq_nil
    (lang : LanguageDef) (valid : lang.validate = [])
    (term : GrammarRule) (membership : term ∈ lang.terms) :
    validateTerm lang term = [] := by
  have clean := (List.flatMap_eq_nil_iff.mp
    (termValidationErrors_eq_nil_of_validate_eq_nil lang valid)) term membership
  simpa [validateTerm] using clean

/-- Every equation row of a validated presentation passes its named row
validator. -/
theorem validateEquation_eq_nil_of_validate_eq_nil
    (lang : LanguageDef) (valid : lang.validate = [])
    (equation : Equation) (membership : equation ∈ lang.equations) :
    validateEquation lang equation = [] := by
  have equationErrors :
      lang.equations.flatMap (validateEquation lang) = [] := by
    unfold validate at valid
    simp only [List.append_eq_nil_iff] at valid
    aesop
  exact (List.flatMap_eq_nil_iff.mp equationErrors) equation membership

/-- Every rewrite row of a validated presentation passes its named row
validator. -/
theorem validateRewrite_eq_nil_of_validate_eq_nil
    (lang : LanguageDef) (valid : lang.validate = [])
    (rewrite : RewriteRule) (membership : rewrite ∈ lang.rewrites) :
    validateRewrite lang rewrite = [] := by
  have rewriteErrors :
      lang.rewrites.flatMap (validateRewrite lang) = [] := by
    unfold validate at valid
    simp only [List.append_eq_nil_iff] at valid
    aesop
  exact (List.flatMap_eq_nil_iff.mp rewriteErrors) rewrite membership

/-- Every constructor accepted by structural validation returns a declared
sort. -/
theorem termCategory_mem_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) (term : GrammarRule)
    (membership : term ∈ lang.terms) : term.category ∈ lang.typeNames := by
  have termClean := (List.flatMap_eq_nil_iff.mp
    (termValidationErrors_eq_nil_of_validate_eq_nil lang valid)) term membership
  simp only [validateTerm, List.append_eq_nil_iff] at termClean
  have categoryClean := termClean.1.1
  by_contra missing
  simp [missing] at categoryClean

/-- Every base sort mentioned by an accepted constructor parameter is
declared by the same authored language. -/
theorem termParam_baseName_mem_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) (term : GrammarRule)
    (termMembership : term ∈ lang.terms) (parameter : TermParam)
    (parameterMembership : parameter ∈ term.params) (name : String)
    (nameMembership : name ∈ (TermParam.typeExpr parameter).baseNames) :
    name ∈ lang.typeNames := by
  have termClean := (List.flatMap_eq_nil_iff.mp
    (termValidationErrors_eq_nil_of_validate_eq_nil lang valid)) term termMembership
  simp only [validateTerm, List.append_eq_nil_iff] at termClean
  have parameterErrors := termClean.1.2
  have parameterClean := (List.flatMap_eq_nil_iff.mp parameterErrors)
    parameter parameterMembership
  exact baseName_mem_of_validateTypeExpr_eq_nil lang.typeNames
    s!"term {term.label}" (TermParam.typeExpr parameter) parameterClean
    nameMembership

private theorem leadingDuplicateErrors_eq_nil_of_validate_eq_nil
    (lang : LanguageDef) (valid : lang.validate = []) :
    duplicateErrors lang.name "type" lang.typeNames = [] ∧
    duplicateErrors lang.name "constructor" (lang.terms.map (·.label)) = [] ∧
    duplicateErrors lang.name "equation" (lang.equations.map (·.name)) = [] ∧
    duplicateErrors lang.name "rewrite rule" (lang.rewrites.map (·.name)) = [] := by
  unfold validate at valid
  simp only [List.append_eq_nil_iff] at valid
  aesop

/-- Structural validation exposes duplicate-free carrier sort names. -/
theorem typeNames_nodup_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) : lang.typeNames.Nodup := by
  exact (duplicateErrors_eq_nil_iff_nodup _ _ _).mp
    (leadingDuplicateErrors_eq_nil_of_validate_eq_nil lang valid).1

/-- Structural validation exposes duplicate-free constructor labels. -/
theorem constructorLabels_nodup_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) : (lang.terms.map (·.label)).Nodup := by
  exact (duplicateErrors_eq_nil_iff_nodup _ _ _).mp
    (leadingDuplicateErrors_eq_nil_of_validate_eq_nil lang valid).2.1

/-- Structural validation exposes duplicate-free equation names. -/
theorem equationNames_nodup_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) : (lang.equations.map (·.name)).Nodup := by
  exact (duplicateErrors_eq_nil_iff_nodup _ _ _).mp
    (leadingDuplicateErrors_eq_nil_of_validate_eq_nil lang valid).2.2.1

/-- Structural validation exposes duplicate-free rewrite names. -/
theorem rewriteNames_nodup_of_validate_eq_nil (lang : LanguageDef)
    (valid : lang.validate = []) : (lang.rewrites.map (·.name)).Nodup := by
  exact (duplicateErrors_eq_nil_iff_nodup _ _ _).mp
    (leadingDuplicateErrors_eq_nil_of_validate_eq_nil lang valid).2.2.2

/-- Exact row-wise constructor for validation.  A language is accepted when
its four authored name families are duplicate-free and every retained
constructor, equation, and rewrite row validates against the whole language.
This is the proof interface used by conservative disjoint unions. -/
theorem validate_eq_nil_of_rows
    (lang : LanguageDef)
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hequations : (lang.equations.map (·.name)).Nodup)
    (hrewrites : (lang.rewrites.map (·.name)).Nodup)
    (hterms : ∀ term ∈ lang.terms, validateTerm lang term = [])
    (hequationRows : ∀ equation ∈ lang.equations,
      validateEquation lang equation = [])
    (hrewriteRows : ∀ rewrite ∈ lang.rewrites,
      validateRewrite lang rewrite = []) :
    lang.validate = [] := by
  simp only [validate]
  rw [duplicateErrors_eq_nil_of_nodup _ _ _ htypes]
  rw [duplicateErrors_eq_nil_of_nodup _ _ _ hconstructors]
  rw [duplicateErrors_eq_nil_of_nodup _ _ _ hequations]
  rw [duplicateErrors_eq_nil_of_nodup _ _ _ hrewrites]
  simp only [List.nil_append, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff]
  exact ⟨⟨hterms, hequationRows⟩, hrewriteRows⟩

/-- Kernel-checkable sufficient conditions for a constructor-signature-only
language to pass the full `LanguageDef.validate` gate. Concrete syntax may be
omitted or be the canonical parameter-only pattern. -/
theorem validate_eq_nil_of_constructorOnly
    (lang : LanguageDef)
    (hequations : lang.equations = [])
    (hrewrites : lang.rewrites = [])
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hcategory : ∀ term ∈ lang.terms, term.category ∈ lang.typeNames)
    (hparams : ∀ term ∈ lang.terms, ∀ param ∈ term.params,
      ∀ typeName ∈ (TermParam.typeExpr param).baseNames,
        typeName ∈ lang.typeNames)
    (hsyntax : ∀ term ∈ lang.terms,
      term.syntaxPattern = [] ∨
      term.syntaxPattern = term.params.map (fun param =>
        SyntaxItem.nonTerminal (TermParam.bodyName param))) :
    lang.validate = [] := by
  simp [validate, hequations, hrewrites, htypes, hconstructors]
  intro term hterm
  refine ⟨hcategory term hterm, ?_, ?_⟩
  · intro param hparam
    apply validateTypeExpr_eq_nil_of_baseNames
    exact hparams term hterm param hparam
  · rcases hsyntax term hterm with hnone | hcanonical
    · rw [hnone]
      exact validateSyntaxPattern_nil _ _
    · rw [hcanonical]
      exact validateSyntaxPattern_termParameters _ _

/-- Kernel-checkable sufficient conditions for a language with typed
constructor declarations, bidirectional equation schemas, and directional
rewrite schemas.  Each static or operational schema is checked by the same
named component used by `LanguageDef.validate`; reflective declarations are
handled by their own compiler-specific closure theorem. -/
theorem validate_eq_nil_of_constructorEquationsAndRewrites
    (lang : LanguageDef)
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hequations : (lang.equations.map (·.name)).Nodup)
    (hrewrites : (lang.rewrites.map (·.name)).Nodup)
    (hcategory : ∀ term ∈ lang.terms, term.category ∈ lang.typeNames)
    (hparams : ∀ term ∈ lang.terms, ∀ param ∈ term.params,
      ∀ typeName ∈ (TermParam.typeExpr param).baseNames,
        typeName ∈ lang.typeNames)
    (hsyntax : ∀ term ∈ lang.terms,
      term.syntaxPattern = [] ∨
      term.syntaxPattern = term.params.map (fun param =>
        SyntaxItem.nonTerminal (TermParam.bodyName param)))
    (hequationValid : ∀ equation ∈ lang.equations,
      validateEquation lang equation = [])
    (hrewriteValid : ∀ rewrite ∈ lang.rewrites,
      validateRewrite lang rewrite = []) :
    lang.validate = [] := by
  simp [validate, htypes, hconstructors, hequations, hrewrites]
  refine ⟨?_, ?_, hrewriteValid⟩
  · intro term hterm
    refine ⟨hcategory term hterm, ?_, ?_⟩
    · intro param hparam
      apply validateTypeExpr_eq_nil_of_baseNames
      exact hparams term hterm param hparam
    · rcases hsyntax term hterm with hnone | hcanonical
      · rw [hnone]
        exact validateSyntaxPattern_nil _ _
      · rw [hcanonical]
        exact validateSyntaxPattern_termParameters _ _
  · exact hequationValid

/-- Kernel-checkable sufficient conditions for a language whose operational
rules are rewrite declarations over an otherwise constructor-only signature.
Each rewrite must pass the same per-rule checks used by `LanguageDef.validate`;
this theorem only decomposes the aggregate gate into reusable obligations. -/
theorem validate_eq_nil_of_constructorAndRewrites
    (lang : LanguageDef)
    (hequations : lang.equations = [])
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hrewrites : (lang.rewrites.map (·.name)).Nodup)
    (hcategory : ∀ term ∈ lang.terms, term.category ∈ lang.typeNames)
    (hparams : ∀ term ∈ lang.terms, ∀ param ∈ term.params,
      ∀ typeName ∈ (TermParam.typeExpr param).baseNames,
        typeName ∈ lang.typeNames)
    (hsyntax : ∀ term ∈ lang.terms,
      term.syntaxPattern = [] ∨
      term.syntaxPattern = term.params.map (fun param =>
        SyntaxItem.nonTerminal (TermParam.bodyName param)))
    (hrewriteValid : ∀ rewrite ∈ lang.rewrites,
      validateRewrite lang rewrite = []) :
    lang.validate = [] := by
  simp [validate, hequations, htypes, hconstructors, hrewrites]
  constructor
  · intro term hterm
    refine ⟨hcategory term hterm, ?_, ?_⟩
    · intro param hparam
      apply validateTypeExpr_eq_nil_of_baseNames
      exact hparams term hterm param hparam
    · rcases hsyntax term hterm with hnone | hcanonical
      · rw [hnone]
        exact validateSyntaxPattern_nil _ _
      · rw [hcanonical]
        exact validateSyntaxPattern_termParameters _ _
  · exact hrewriteValid

/-- Decide whether a first-order concrete-syntax item uses only literal
presentation data or a declared constructor parameter. -/
def concreteSyntaxItemAllowed (boundNames : List String) : SyntaxItem → Bool
  | .terminal _ => true
  | .nonTerminal name => boundNames.contains name
  | .separator _ | .delimiter _ _ => true
  | .op _ => false

/-- Executable certificate that every constructor's first-order concrete
syntax refers only to its own declared parameters. -/
def concreteSyntaxRowsValid (lang : LanguageDef) : Bool :=
  lang.terms.all fun term =>
    let boundNames := term.params.flatMap fun param =>
      TermParam.bodyName param :: TermParam.binderNames param
    term.syntaxPattern.all (concreteSyntaxItemAllowed boundNames)

/-- Executable finite certificate that every authored rewrite passes the
same per-row validator used by `LanguageDef.validate`. -/
def rewriteRowsValid (lang : LanguageDef) : Bool :=
  lang.rewrites.all fun rewrite => (validateRewrite lang rewrite).isEmpty

/-- Kernel-checkable sufficient conditions for a language whose concrete
constructor syntax uses literal terminals, separators, delimiters, and
declared nonterminal parameters.  This is the general first-order companion
to `validate_eq_nil_of_constructorAndRewrites`; it exposes the exact syntax
class already accepted by `LanguageDef.validate`. -/
theorem validate_eq_nil_of_concreteSyntaxAndRewrites
    (lang : LanguageDef)
    (hequations : lang.equations = [])
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hrewrites : (lang.rewrites.map (·.name)).Nodup)
    (hcategory : ∀ term ∈ lang.terms, term.category ∈ lang.typeNames)
    (hparams : ∀ term ∈ lang.terms, ∀ param ∈ term.params,
      ∀ typeName ∈ (TermParam.typeExpr param).baseNames,
        typeName ∈ lang.typeNames)
    (hsyntax : concreteSyntaxRowsValid lang = true)
    (hrewriteValid : ∀ rewrite ∈ lang.rewrites,
      validateRewrite lang rewrite = []) :
    lang.validate = [] := by
  simp [validate, hequations, htypes, hconstructors, hrewrites]
  constructor
  · intro term hterm
    refine ⟨hcategory term hterm, ?_, ?_⟩
    · intro param hparam
      apply validateTypeExpr_eq_nil_of_baseNames
      exact hparams term hterm param hparam
    · apply validateSyntaxPattern_terminalsAndBoundNonTerminals
      intro item hitem
      unfold concreteSyntaxRowsValid at hsyntax
      simp only [List.all_eq_true] at hsyntax
      have itemSyntax := hsyntax term hterm item hitem
      cases item with
      | terminal _ => trivial
      | nonTerminal _ =>
          simp [concreteSyntaxItemAllowed] at itemSyntax
          simpa only [List.mem_flatMap, List.mem_cons] using itemSyntax
      | separator _ => trivial
      | delimiter _ _ => trivial
      | op _ => simp [concreteSyntaxItemAllowed] at itemSyntax
  · exact hrewriteValid

/-- Fully finite form of
`validate_eq_nil_of_concreteSyntaxAndRewrites`.  The rewrite-family premise is
an executable Boolean certificate, while the conclusion remains an ordinary
kernel theorem about the authored `LanguageDef`. -/
theorem validate_eq_nil_of_concreteSyntaxAndCertifiedRewrites
    (lang : LanguageDef)
    (hequations : lang.equations = [])
    (htypes : lang.typeNames.Nodup)
    (hconstructors : (lang.terms.map (·.label)).Nodup)
    (hrewrites : (lang.rewrites.map (·.name)).Nodup)
    (hcategory : ∀ term ∈ lang.terms, term.category ∈ lang.typeNames)
    (hparams : ∀ term ∈ lang.terms, ∀ param ∈ term.params,
      ∀ typeName ∈ (TermParam.typeExpr param).baseNames,
        typeName ∈ lang.typeNames)
    (hsyntax : concreteSyntaxRowsValid lang = true)
    (hrewritesValid : rewriteRowsValid lang = true) :
    lang.validate = [] := by
  apply validate_eq_nil_of_concreteSyntaxAndRewrites lang hequations htypes
    hconstructors hrewrites hcategory hparams hsyntax
  intro rewrite membership
  unfold rewriteRowsValid at hrewritesValid
  simp only [List.all_eq_true] at hrewritesValid
  have rowValid := hrewritesValid rewrite membership
  exact List.isEmpty_iff.mp rowValid

/-! ## Ordered execution-flow admission

`validate` checks the authored presentation structurally.  The following
second gate checks whether premise execution can obtain every binding before
it is consumed. Relation argument modes are supplied by the execution
profile; they are not guessed from relation names. -/

private structure FlowState where
  termAvail : List String

private def FlowState.addBindings (state : FlowState) (names : List String) : FlowState :=
  let names := names.eraseDups
  { termAvail := (names ++ state.termAvail).eraseDups }

private def missingNames (available required : List String) : List String :=
  required.eraseDups.filter fun name => !(available.contains name)

private def availabilityErrors
    (ctx role : String) (available required : List String) : List ValidationError :=
  (missingNames available required).map fun name =>
    mkValidationError ctx s!"{role} uses `{name}` before it is bound"

/-- Cross-check supplied execution modes against declared relation signatures.
Unused declared relations need no mode, but every supplied mode must name one
unambiguous signature at the exact arity, and duplicate mode declarations fail
closed. -/
private def relationModeErrors
    (lang : LanguageDef) (modes : RelationModeTable)
    (signatures : List LogicRelationDecl := []) : List ValidationError :=
  let duplicateModeErrors :=
    duplicateErrors lang.name "relation mode"
      (modes.map fun mode => s!"{mode.relation}/{mode.args.length}")
  let signatureErrors := modes.flatMap fun mode =>
    let matching := signatures.filter fun sig =>
      sig.name == mode.relation && sig.argTypes.length == mode.args.length
    match matching with
    | [_] => []
    | [] =>
        [mkValidationError lang.name
          s!"relation mode `{mode.relation}/{mode.args.length}` has no declared signature"]
    | _ =>
        [mkValidationError lang.name
          s!"relation mode `{mode.relation}/{mode.args.length}` has an ambiguous signature"]
  duplicateModeErrors ++ signatureErrors

private def checkPremiseFlow
    (modes : RelationModeTable) (ruleCtx : String) :
    List Premise → Nat → FlowState → FlowState × List ValidationError
  | [], _, state => (state, [])
  | premise :: rest, index, state =>
      let ctx := s!"{ruleCtx} premise {index}"
      let (nextState, hereErrors) :=
        match premise with
        | .freshness fc =>
            let subjectErrors := availabilityErrors ctx "freshness subject"
              state.termAvail [fc.varName]
            let termErrors := availabilityErrors ctx "freshness term"
              state.termAvail fc.term.freeFvarNames
            (state, subjectErrors ++ termErrors)
        | .congruence source target =>
            let sourceErrors := availabilityErrors ctx "congruence source"
              state.termAvail source.freeFvarNames
            (state.addBindings target.freeFvarNames, sourceErrors)
        | .scopedStep step =>
            let sourceErrors := availabilityErrors ctx "step source"
              state.termAvail step.source.freeFvarNames
            (state.addBindings step.target.freeFvarNames, sourceErrors)
        | .relationQuery relation args =>
            match modes.lookup? relation args.length with
            | none =>
                (state, [mkValidationError ctx
                  s!"missing or ambiguous relation mode for `{relation}/{args.length}`"])
            | some argModes =>
                let paired := args.zip argModes
                let inputErrors := paired.zipIdx.flatMap fun (entry, argIndex) =>
                  match entry.2 with
                  | .input => availabilityErrors ctx
                      s!"relation `{relation}` input {argIndex}" state.termAvail
                      entry.1.freeFvarNames
                  | .output => []
                let outputs := paired.flatMap fun entry =>
                  match entry.2 with
                  | .input => []
                  | .output => entry.1.freeFvarNames
                (state.addBindings outputs, inputErrors)
        | .forAll collection _ _ =>
            (state, [mkValidationError ctx
              s!"forAll over `{collection}` is unsupported by this execution-flow profile"])
      let (finalState, laterErrors) :=
        checkPremiseFlow modes ruleCtx rest (index + 1) nextState
      (finalState, hereErrors ++ laterErrors)

private def directedRuleFlowErrors
    (modes : RelationModeTable) (ctx : String)
    (premises : List Premise) (left right : Pattern) : List ValidationError :=
  let leftFvars := left.freeFvarNames.eraseDups
  let initial : FlowState :=
    { termAvail := leftFvars }
  let (finalState, premiseErrors) := checkPremiseFlow modes ctx premises 0 initial
  premiseErrors ++ availabilityErrors ctx "right-hand side"
    finalState.termAvail right.freeFvarNames

private theorem availabilityErrors_eq_nil_of_subset
    (ctx role : String) (available required : List String)
    (subset : ∀ name, name ∈ required → name ∈ available) :
    availabilityErrors ctx role available required = [] := by
  unfold availabilityErrors missingNames
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro name member
  have requiredMember := List.mem_eraseDups.mp member
  simp [subset name requiredMember]

/-- An input-only binary relation premise needs only the variables already
present in the redex. It adds no output bindings, so the contractum must also
use only redex variables. This is the local flow law for a declared guard. -/
private theorem directedRuleFlowErrors_binaryInputGuard
    (modes : RelationModeTable) (ctx relation : String)
    (first second left right : Pattern)
    (mode : modes.lookup? relation 2 = some [.input, .input])
    (firstBound : ∀ name, name ∈ first.freeFvarNames →
      name ∈ left.freeFvarNames)
    (secondBound : ∀ name, name ∈ second.freeFvarNames →
      name ∈ left.freeFvarNames)
    (rightBound : ∀ name, name ∈ right.freeFvarNames →
      name ∈ left.freeFvarNames) :
    directedRuleFlowErrors modes ctx
      [.relationQuery relation [first, second]] left right = [] := by
  have firstAvailable : ∀ name, name ∈ first.freeFvarNames →
      name ∈ left.freeFvarNames.eraseDups := by
    intro name member
    exact List.mem_eraseDups.mpr (firstBound name member)
  have secondAvailable : ∀ name, name ∈ second.freeFvarNames →
      name ∈ left.freeFvarNames.eraseDups := by
    intro name member
    exact List.mem_eraseDups.mpr (secondBound name member)
  have rightAvailable : ∀ name, name ∈ right.freeFvarNames →
      name ∈ left.freeFvarNames.eraseDups := by
    intro name member
    exact List.mem_eraseDups.mpr (rightBound name member)
  simp [directedRuleFlowErrors, checkPremiseFlow, mode,
    FlowState.addBindings]
  constructor
  · exact availabilityErrors_eq_nil_of_subset _ _ _ _ firstAvailable
  constructor
  · exact availabilityErrors_eq_nil_of_subset _ _ _ _ secondAvailable
  · apply availabilityErrors_eq_nil_of_subset
    intro name member
    exact List.mem_eraseDups.mpr (rightAvailable name member)

/-- Ordered binding-flow errors for a selected execution profile. Rewrites
are checked left-to-right; equations are checked in both orientations. -/
def executionFlowErrors (lang : LanguageDef) (modes : RelationModeTable) :
    List ValidationError :=
  lang.rewrites.flatMap (fun rule =>
    directedRuleFlowErrors modes s!"rewrite {rule.name}"
      rule.premises rule.left rule.right) ++
  lang.equations.flatMap (fun equation =>
    directedRuleFlowErrors modes s!"equation {equation.name} (forward)"
      equation.premises equation.left equation.right ++
    directedRuleFlowErrors modes s!"equation {equation.name} (reverse)"
      equation.premises equation.right equation.left)

/-- Adding a binary input-only guard preserves execution-flow admission when
its arguments and contractum use only variables bound by the redex. The old
equations and rules retain exactly their previous flow checks. -/
theorem executionFlowErrors_append_binaryInputGuard
    (lang : LanguageDef) (modes : RelationModeTable)
    (rule : RewriteRule) (relation : String) (first second : Pattern)
    (oldFlow : lang.executionFlowErrors modes = [])
    (premises : rule.premises = [.relationQuery relation [first, second]])
    (mode : modes.lookup? relation 2 = some [.input, .input])
    (firstBound : ∀ name, name ∈ first.freeFvarNames →
      name ∈ rule.left.freeFvarNames)
    (secondBound : ∀ name, name ∈ second.freeFvarNames →
      name ∈ rule.left.freeFvarNames)
    (rightBound : ∀ name, name ∈ rule.right.freeFvarNames →
      name ∈ rule.left.freeFvarNames) :
    ({ lang with rewrites := lang.rewrites ++ [rule] }).executionFlowErrors
      modes = [] := by
  have guardFlow := directedRuleFlowErrors_binaryInputGuard modes
    s!"rewrite {rule.name}" relation first second rule.left rule.right
    mode firstBound secondBound rightBound
  rw [← premises] at guardFlow
  unfold executionFlowErrors at oldFlow ⊢
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [guardFlow]
  simpa only [List.append_nil, List.append_assoc] using oldFlow

/-- A premise-free rewrite presentation passes ordered-flow admission when
every contractum variable already occurs in its redex.  This exposes the
mathematical boundary of the flow checker without exposing its private scan
state. -/
theorem executionFlowErrors_eq_nil_of_premiseFree
    (lang : LanguageDef) (modes : RelationModeTable)
    (equationsEmpty : lang.equations = [])
    (premisesEmpty : ∀ rule ∈ lang.rewrites, rule.premises = [])
    (rightBound : ∀ rule ∈ lang.rewrites, ∀ name,
      name ∈ rule.right.freeFvarNames →
        name ∈ rule.left.freeFvarNames) :
    lang.executionFlowErrors modes = [] := by
  unfold executionFlowErrors
  rw [equationsEmpty]
  simp only [List.flatMap_nil, List.append_nil]
  apply List.flatMap_eq_nil_iff.mpr
  intro rule membership
  unfold directedRuleFlowErrors
  rw [premisesEmpty rule membership]
  simp only [checkPremiseFlow]
  unfold availabilityErrors missingNames
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro name erasedMembership
  have rightMembership : name ∈ rule.right.freeFvarNames :=
    List.mem_eraseDups.mp erasedMembership
  have leftMembership := rightBound rule membership name rightMembership
  simp [leftMembership]

/-- Premise-free authored equations pass ordered-flow admission exactly when
their two sides use the same metavariables.  Rewrites remain directed, so
only contractum-to-redex inclusion is required for them. -/
theorem executionFlowErrors_eq_nil_of_premiseFree_withEquations
    (lang : LanguageDef) (modes : RelationModeTable)
    (rewritePremisesEmpty : ∀ rule ∈ lang.rewrites, rule.premises = [])
    (rewriteRightBound : ∀ rule ∈ lang.rewrites, ∀ name,
      name ∈ rule.right.freeFvarNames →
        name ∈ rule.left.freeFvarNames)
    (equationPremisesEmpty : ∀ equation ∈ lang.equations,
      equation.premises = [])
    (equationRightBound : ∀ equation ∈ lang.equations, ∀ name,
      name ∈ equation.right.freeFvarNames →
        name ∈ equation.left.freeFvarNames)
    (equationLeftBound : ∀ equation ∈ lang.equations, ∀ name,
      name ∈ equation.left.freeFvarNames →
        name ∈ equation.right.freeFvarNames) :
    lang.executionFlowErrors modes = [] := by
  have directedEmpty : ∀ (context : String) (left right : Pattern),
      (∀ name, name ∈ right.freeFvarNames →
        name ∈ left.freeFvarNames) →
      directedRuleFlowErrors modes context [] left right = [] := by
    intro context left right bound
    unfold directedRuleFlowErrors
    simp only [checkPremiseFlow, List.nil_append]
    unfold availabilityErrors missingNames
    apply List.map_eq_nil_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro name erasedMembership
    have rightMembership : name ∈ right.freeFvarNames :=
      List.mem_eraseDups.mp erasedMembership
    simp [bound name rightMembership]
  unfold executionFlowErrors
  rw [List.append_eq_nil_iff]
  constructor
  · apply List.flatMap_eq_nil_iff.mpr
    intro rule membership
    rw [rewritePremisesEmpty rule membership]
    exact directedEmpty _ _ _ (rewriteRightBound rule membership)
  · apply List.flatMap_eq_nil_iff.mpr
    intro equation membership
    rw [equationPremisesEmpty equation membership,
      List.append_eq_nil_iff]
    exact ⟨directedEmpty _ _ _ (equationRightBound equation membership),
      directedEmpty _ _ _ (equationLeftBound equation membership)⟩

/-- If a premise-free equation belongs to a flow-admitted language, every
metavariable on its left also occurs on its right.  This is the reverse-flow
fact that structural validation alone does not provide. -/
theorem equation_leftFvar_mem_right_of_executionFlowErrors_eq_nil
    (lang : LanguageDef) (modes : RelationModeTable)
    (flow : lang.executionFlowErrors modes = [])
    (equation : Equation) (membership : equation ∈ lang.equations)
    (premisesEmpty : equation.premises = []) (name : String)
    (leftMembership : name ∈ equation.left.freeFvarNames) :
    name ∈ equation.right.freeFvarNames := by
  unfold executionFlowErrors at flow
  have equationErrorsEmpty :
      lang.equations.flatMap (fun equation =>
        directedRuleFlowErrors modes
            s!"equation {equation.name} (forward)"
            equation.premises equation.left equation.right ++
          directedRuleFlowErrors modes
            s!"equation {equation.name} (reverse)"
            equation.premises equation.right equation.left) = [] :=
    (List.append_eq_nil_iff.mp flow).2
  have selectedEmpty :=
    (List.flatMap_eq_nil_iff.mp equationErrorsEmpty) equation membership
  have reverseEmpty := (List.append_eq_nil_iff.mp selectedEmpty).2
  unfold directedRuleFlowErrors at reverseEmpty
  rw [premisesEmpty] at reverseEmpty
  simp only [checkPremiseFlow, List.nil_append] at reverseEmpty
  unfold availabilityErrors missingNames at reverseEmpty
  have missingEmpty :
      equation.left.freeFvarNames.eraseDups.filter
          (fun candidate =>
            !(equation.right.freeFvarNames.eraseDups.contains candidate)) =
        [] :=
    List.map_eq_nil_iff.mp reverseEmpty
  have notMissing := (List.filter_eq_nil_iff.mp missingEmpty) name
    (List.mem_eraseDups.mpr leftMembership)
  simpa using notMissing

/-- Structural validation plus ordered, profile-indexed execution-flow
admission. This does not claim source adequacy or proof-checker correctness. -/
def executionAdmissionErrors (lang : LanguageDef) (modes : RelationModeTable)
    (signatures : List LogicRelationDecl := []) :
    List ValidationError :=
  lang.validate ++ relationModeErrors lang modes signatures ++
    lang.executionFlowErrors modes

/-- A single declared execution mode is admitted when its name and arity
agree with its unique declared relation signature and the structural and
ordered-flow gates pass. -/
theorem executionAdmissionErrors_eq_nil_of_single_mode
    (lang : LanguageDef) (mode : RelationModeDecl)
    (signature : LogicRelationDecl)
    (name : mode.relation = signature.name)
    (arity : mode.args.length = signature.argTypes.length)
    (valid : lang.validate = [])
    (flow : lang.executionFlowErrors [mode] = []) :
    lang.executionAdmissionErrors [mode] [signature] = [] := by
  unfold executionAdmissionErrors
  rw [valid, flow]
  simp [relationModeErrors, duplicateErrors, duplicateErrorsAux,
    name, arity]

/-- With no external relation modes, structural validity and ordered-flow
validity are the complete admission obligations. -/
theorem executionAdmissionErrors_eq_nil_of_emptyModes
    (lang : LanguageDef) (valid : lang.validate = [])
    (flow : lang.executionFlowErrors [] = []) :
    lang.executionAdmissionErrors [] = [] := by
  unfold executionAdmissionErrors
  rw [valid, flow]
  simp [relationModeErrors, duplicateErrors, duplicateErrorsAux]

/-- A language paired with evidence that the executable structural and binding
flow gates pass for a particular relation-mode table. -/
structure FlowAdmitted (modes : RelationModeTable) where
  lang : LanguageDef
  admitted : lang.executionAdmissionErrors modes = []

/-- Fail-closed constructor for the execution-flow wrapper. -/
def admitExecutionFlow? (lang : LanguageDef) (modes : RelationModeTable) :
    Option (FlowAdmitted modes) :=
  if h : lang.executionAdmissionErrors modes = [] then
    some ⟨lang, h⟩
  else
    none

end LanguageDef

/-! ## ρ-Calculus Example

In locally nameless, rule patterns use `.fvar` for metavariables and
`.lambda body` (no binder name) for abstractions. The COMM rule's
`.subst body repl` substitutes `repl` for BVar 0 in `body`. -/

/-- The authored reflective substitution/static-congruence data for rho.
Both the generic compiler and rho adequacy theorems refer to this value; it is
not duplicated in an engine callback. -/
def rhoReflectivePresentation : ReflectiveProcessSignature where
  name := "RhoCommSubstitution"
  processSort := "Proc"
  nameSort := "Name"
  quoteConstructor := "NQuote"
  dropConstructor := "PDrop"
  inputConstructor := "PInput"
  outputConstructor := "POutput"
  parallelCollection := .hashBag
  parallelUnitConstructor := "PZero"
  quoteDropEquation := "QuoteDrop"
  -- Closed: rho's binders do not reach into quotations; names inside a
  -- quotation are global, as in the 2005 reflective higher-order calculus.
  quoteScope := .closed

/-- Rho's binders do not reach into quotations. -/
@[simp] theorem rhoReflectivePresentation_quoteScope :
    rhoReflectivePresentation.quoteScope = .closed := rfl

/-- COMM's authored selection of rho's reflective matching and substitution
presentation.  The two selections are explicit even when they coincide. -/
def rhoReflectiveRule : ReflectiveRuleDecl where
  name := "RhoCommReflective"
  rewriteRule := "Comm"
  matchingPresentation := rhoReflectivePresentation.name
  substitutionPresentation := rhoReflectivePresentation.name

/-- The authored rho COMM rewrite.  Its explicit `.subst` node is interpreted
by `rhoReflectivePresentation`; ordinary languages and rules keep syntactic
substitution. -/
def rhoCommRewrite : RewriteRule where
  name := "Comm"
  typeContext := [("n", TypeExpr.name), ("p", TypeExpr.proc), ("q", TypeExpr.proc)]
  premises := []
  left := .collection .hashBag [
    .apply "PInput" [.fvar "n", .lambda none (.fvar "p")],
    .apply "POutput" [.fvar "n", .fvar "q"]
  ] (some "rest")
  right := .collection .hashBag [
    .subst (.fvar "p") (.apply "NQuote" [.fvar "q"])
  ] (some "rest")

/-- The authored rho contextual rule.  Parallel closure is semantic rule data,
not a property of the `hashBag` representation. -/
def rhoParCongRewrite : RewriteRule where
  name := "ParCong"
  typeContext := []
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection .hashBag [.fvar "S"] (some "rest")
  right := .collection .hashBag [.fvar "T"] (some "rest")

/-- The ρ-calculus language definition -/
def rhoCalc : LanguageDef := {
  name := "RhoCalc",
  types := ["Proc", "Name"],
  terms := [
    -- PZero . |- "0" : Proc
    { label := "PZero", category := "Proc", params := [],
      syntaxPattern := [.terminal "0"] },

    -- PDrop . n:Name |- "*" "(" n ")" : Proc
    { label := "PDrop", category := "Proc",
      params := [.simple "n" TypeExpr.name],
      syntaxPattern := [.terminal "*", .terminal "(", .nonTerminal "n", .terminal ")"] },

    -- NQuote . p:Proc |- "@" "(" p ")" : Name
    { label := "NQuote", category := "Name",
      params := [.simple "p" TypeExpr.proc],
      syntaxPattern := [.terminal "@", .terminal "(", .nonTerminal "p", .terminal ")"] },

    -- PPar . ps:HashBag(Proc) |- "{" ps.*sep("|") "}" : Proc
    { label := "PPar", category := "Proc",
      params := [.simple "ps" (TypeExpr.bag TypeExpr.proc)],
      syntaxPattern := [.terminal "{", .nonTerminal "ps", .separator "|", .terminal "}"],
      -- Parallel composition is associative (nested bags flatten, a
      -- singleton bag is its element) with unit `PZero`; commutativity and
      -- multiplicity already follow from the bag tag.
      algebra? := some { flatten := true, unit := some "PZero" } },

    -- POutput . n:Name, q:Proc |- n "!" "(" q ")" : Proc
    { label := "POutput", category := "Proc",
      params := [.simple "n" TypeExpr.name, .simple "q" TypeExpr.proc],
      syntaxPattern := [.nonTerminal "n", .terminal "!", .terminal "(", .nonTerminal "q", .terminal ")"] },

    -- PInput . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc
    { label := "PInput", category := "Proc",
      params := [.simple "n" TypeExpr.name,
                 .abstraction "p" (TypeExpr.funType TypeExpr.name TypeExpr.proc)],
      syntaxPattern := [.nonTerminal "n", .terminal "?",
                        .terminal ".", .terminal "{", .nonTerminal "p", .terminal "}"] }
  ],
  equations := [
    -- (NQuote (PDrop N)) = N
    { name := "QuoteDrop",
      typeContext := [("N", TypeExpr.name)],
      premises := [],
      left := .apply "NQuote" [.apply "PDrop" [.fvar "N"]],
      right := .fvar "N" }
  ],
  rewrites := [
    -- Comm: { n!(q) | for(<-n){p} | ...rest } ~> { p[@q] | ...rest }
    -- In LN: the input pattern is λ.body where BVar 0 is the received name.
    -- The subst node replaces BVar 0 in p with NQuote(q).
    rhoCommRewrite,

    -- ParCong: | S ~> T |- {S, ...rest} ~> {T, ...rest}
    rhoParCongRewrite
  ]
}

/-! ## Kernel-checked rho declaration admission -/

/-- The authored strict-core rho definition passes the five-field structural
validation gate.  Its reflective interpretation is validated by the separate
reflection extension. -/
theorem rhoCalc_validate_eq_nil : rhoCalc.validate = [] := by
  simp [LanguageDef.validate, rhoCalc, rhoCommRewrite, rhoParCongRewrite,
    LanguageDef.duplicateErrors, LanguageDef.duplicateErrorsAux,
    LanguageDef.validateTypeExpr, LanguageDef.validateSyntaxPattern,
    LanguageDef.validateSyntaxPatternItems, LanguageDef.validateSyntaxPatternItem,
    LanguageDef.validateEquation, LanguageDef.validateRewrite,
    LanguageDef.validatePatternConstructors,
    LanguageDef.validateRulePatterns,
    LanguageDef.typeNames, TypeDecl.plain, TypeExpr.baseType, TypeExpr.proc,
    TypeExpr.name, TypeExpr.funType, TypeExpr.bag, TypeExpr.baseNames,
    TermParam.bodyName, TermParam.binderNames, TermParam.typeExpr,
    LanguageDef.patternFvarNames, LanguageDef.patternBinderNames,
    LanguageDef.premiseProducedFvarNames, LanguageDef.premisePatterns,
    LanguageDef.premiseFvarNames, LanguageDef.premiseForAllParams,
    LanguageDef.premiseStepTypeExprs, LanguageDef.premiseLocallyScoped,
    Pattern.constructorRefs, Pattern.constructorRefsList,
    Pattern.freeFvarNames, Pattern.isWellScoped, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt]

/-- Static reflective equality is independently well formed when executable
parallel closure is absent.  Removing `ParCong` changes the reduction
relation; it does not invalidate the quote/drop and parallel-monoid
presentation used by canonical matching. -/
theorem rhoCalc_without_ParCong_validate_eq_nil :
    ({ rhoCalc with rewrites := [rhoCommRewrite] }).validate = [] := by
  simp [LanguageDef.validate, rhoCalc, rhoCommRewrite,
    LanguageDef.duplicateErrors, LanguageDef.duplicateErrorsAux,
    LanguageDef.validateTypeExpr, LanguageDef.validateSyntaxPattern,
    LanguageDef.validateSyntaxPatternItems, LanguageDef.validateSyntaxPatternItem,
    LanguageDef.validateEquation, LanguageDef.validateRewrite,
    LanguageDef.validatePatternConstructors,
    LanguageDef.validateRulePatterns,
    LanguageDef.typeNames, TypeDecl.plain, TypeExpr.baseType, TypeExpr.proc,
    TypeExpr.name, TypeExpr.funType, TypeExpr.bag, TypeExpr.baseNames,
    TermParam.bodyName, TermParam.binderNames, TermParam.typeExpr,
    LanguageDef.patternFvarNames, LanguageDef.patternBinderNames,
    Pattern.constructorRefs, Pattern.constructorRefsList,
    Pattern.freeFvarNames, Pattern.isWellScoped, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt]

/-- The exact strict-core rho definition also passes the existing ordered
binding-flow gate with no external relation modes. -/
theorem rhoCalc_executionAdmissionErrors_eq_nil :
    rhoCalc.executionAdmissionErrors [] = [] := by
  unfold LanguageDef.executionAdmissionErrors
  rw [rhoCalc_validate_eq_nil]
  simp [LanguageDef.relationModeErrors, LanguageDef.executionFlowErrors,
    LanguageDef.directedRuleFlowErrors, LanguageDef.checkPremiseFlow,
    LanguageDef.availabilityErrors, LanguageDef.missingNames,
    LanguageDef.FlowState.addBindings, rhoCalc, rhoCommRewrite,
    rhoParCongRewrite, LanguageDef.duplicateErrors,
    LanguageDef.duplicateErrorsAux, Pattern.freeFvarNames]

/-- The strict rho core has no relation-query premises, so its ordered-flow
check passes under every supplied mode table. This lets independently
declared guarded rules extend the same authored core. -/
theorem rhoCalc_executionFlowErrors_any_modes
    (modes : RelationModeTable) :
    rhoCalc.executionFlowErrors modes = [] := by
  simp [LanguageDef.executionFlowErrors,
    LanguageDef.directedRuleFlowErrors, LanguageDef.checkPremiseFlow,
    LanguageDef.availabilityErrors, LanguageDef.missingNames,
    LanguageDef.FlowState.addBindings, rhoCalc, rhoCommRewrite,
    rhoParCongRewrite, Pattern.freeFvarNames]

/-! ## Nullary-constructor resolution in authored patterns

The `languageDef!` notation lets rewrite/equation/premise patterns mention
declared NULLARY constructors by bare name (`KDone`, `BlockEmpty`, …). The
pattern elaborator, however, renders every bare identifier as `Pattern.fvar` —
a match-anything pattern variable on a LHS, a free atom on a RHS. That
silently turns every nullary-constructor mention into a wildcard
(probe-verified on `metamathCore`, 2026-07-09: `ReturnDbDone`'s `KDone`
matched every kont and the compile machine dropped statements). This pass
restores the intended reading: an `.fvar n` whose name is the label of a
declared zero-parameter grammar rule becomes the nullary application
`.apply n []`, uniformly in rewrite rules (both sides), equations, and
premise patterns. Names that are NOT nullary labels (tokens, genuine pattern
variables) are untouched.

The `languageDef!` macro applies this pass to every value it builds.
Programmatically-constructed `LanguageDef`s (explicit `.apply` patterns) are
unaffected by construction; the pass is idempotent (`resolveNullary_idem`). -/

mutual

def Pattern.resolveNullary (ls bound : List String) : Pattern → Pattern
  | .bvar k => .bvar k
  | .fvar n =>
      if ls.contains n && !(bound.contains n) then .apply n [] else .fvar n
  | .apply c args => .apply c (Pattern.resolveNullaryList ls bound args)
  | .lambda b body => .lambda b (Pattern.resolveNullary ls bound body)
  | .multiLambda k bs body =>
      .multiLambda k bs (Pattern.resolveNullary ls bound body)
  | .subst a b =>
      .subst (Pattern.resolveNullary ls bound a) (Pattern.resolveNullary ls bound b)
  | .collection ct elems rest =>
      .collection ct (Pattern.resolveNullaryList ls bound elems) rest

def Pattern.resolveNullaryList (ls bound : List String) : List Pattern → List Pattern
  | [] => []
  | p :: r =>
      Pattern.resolveNullary ls bound p :: Pattern.resolveNullaryList ls bound r

end

def Premise.resolveNullary (ls bound : List String) : Premise → Premise
  | .freshness fc =>
      .freshness { fc with term := fc.term.resolveNullary ls bound }
  | .congruence l r =>
      .congruence (l.resolveNullary ls bound) (r.resolveNullary ls bound)
  | .scopedStep step =>
      .scopedStep { step with
        source := step.source.resolveNullary ls bound
        target := step.target.resolveNullary ls bound }
  | .relationQuery rel args =>
      .relationQuery rel (Pattern.resolveNullaryList ls bound args)
  | .forAll collection param p =>
      .forAll collection param (Premise.resolveNullary ls (param :: bound) p)

mutual

/-- Structural condition saying that nullary resolution has no work to do in a
pattern. Collection rest names are explicit metavariable positions and are not
bare constructor occurrences. -/
def Pattern.nullaryClean (ls bound : List String) : Pattern → Bool
  | .bvar _ => true
  | .fvar n => !(ls.contains n && !(bound.contains n))
  | .apply _ args => Pattern.nullaryCleanList ls bound args
  | .lambda _ body => Pattern.nullaryClean ls bound body
  | .multiLambda _ _ body => Pattern.nullaryClean ls bound body
  | .subst body replacement =>
      Pattern.nullaryClean ls bound body && Pattern.nullaryClean ls bound replacement
  | .collection _ elems _ => Pattern.nullaryCleanList ls bound elems

def Pattern.nullaryCleanList (ls bound : List String) : List Pattern → Bool
  | [] => true
  | pattern :: rest =>
      Pattern.nullaryClean ls bound pattern && Pattern.nullaryCleanList ls bound rest

end

/-- Structural cleanliness for every pattern position in a premise, respecting
the parameter (the second `forAll` field) as the scoped name. -/
def Premise.nullaryClean (ls bound : List String) : Premise → Bool
  | .freshness fc => fc.term.nullaryClean ls bound
  | .congruence left right =>
      left.nullaryClean ls bound && right.nullaryClean ls bound
  | .scopedStep step =>
      step.source.nullaryClean ls bound && step.target.nullaryClean ls bound
  | .relationQuery _ args => Pattern.nullaryCleanList ls bound args
  | .forAll _ param body => Premise.nullaryClean ls (param :: bound) body

def RewriteRule.resolveNullary (ls : List String) (r : RewriteRule) : RewriteRule :=
  { r with
      premises := r.premises.map (Premise.resolveNullary ls [])
      left := r.left.resolveNullary ls []
      right := r.right.resolveNullary ls [] }

def RewriteRule.nullaryClean (ls : List String) (r : RewriteRule) : Bool :=
  r.premises.all (Premise.nullaryClean ls []) &&
    r.left.nullaryClean ls [] && r.right.nullaryClean ls []

def Equation.resolveNullary (ls : List String) (e : Equation) : Equation :=
  { e with
      premises := e.premises.map (Premise.resolveNullary ls [])
      left := e.left.resolveNullary ls []
      right := e.right.resolveNullary ls [] }

def Equation.nullaryClean (ls : List String) (e : Equation) : Bool :=
  e.premises.all (Premise.nullaryClean ls []) &&
    e.left.nullaryClean ls [] && e.right.nullaryClean ls []

namespace LanguageDef

/-- Labels of declared zero-parameter constructors. -/
def nullaryLabels (lang : LanguageDef) : List String :=
  lang.terms.filterMap (fun r => if r.params.isEmpty then some r.label else none)

/-- Worker with an explicit label set — indexed families sharing `terms`
resolve with a FIXED set, so monotonicity lemmas survive resolution verbatim. -/
def resolveNullaryWith (ls : List String) (lang : LanguageDef) : LanguageDef :=
  { lang with
      rewrites := lang.rewrites.map (RewriteRule.resolveNullary ls)
      equations := lang.equations.map (Equation.resolveNullary ls) }

/-- Resolve bare nullary-constructor names in all authored patterns.

NAMED THEOREM TARGET (match-semantics correspondence — formulation pinned
2026-07-09, dual-seat-confirmed, not yet proved): naked inclusion
`ContextualStep.Step (resolve L) ⊆ ContextualStep.Step L` is FALSE — an RHS-only nullary
mention changes the OUTPUT term. The confirmed package, with
`resolveTerm := Pattern.resolveNullary (nullaryLabels L) []` and `p` called
SATURATED when `resolveTerm p = p`:
(backward) for saturated `p`, `ContextualStep.Step (resolve L) p q →
  ∃ q₀, ContextualStep.Step L p q₀ ∧ resolveTerm q₀ = q`;
(forward, intended instances) an `L`-step whose match and premise solutions
  assign every nullary pseudo-variable its constant maps to a
  `resolve L`-step between the resolved endpoints;
(closure) `resolveTerm` is idempotent, so the saturated fragment is
  `resolve L`-closed and `resolveTerm` is a functional bisimulation
  (a P_ω-coalgebra homomorphism) between `L`-on-intended-matches and
  `resolve L`. -/
def resolveNullaryPatterns (lang : LanguageDef) : LanguageDef :=
  resolveNullaryWith lang.nullaryLabels lang

/-- Executable, structural criterion for a definition on which the whole
nullary-resolution pass is the identity. -/
def resolveNullaryClean (lang : LanguageDef) : Bool :=
  lang.rewrites.all (RewriteRule.nullaryClean lang.nullaryLabels) &&
    lang.equations.all (Equation.nullaryClean lang.nullaryLabels)

end LanguageDef

/-- Diagnostic (sweep aid): the fvar names in authored rewrite/equation
patterns that collide with nullary-constructor labels in resolvable (unshadowed)
positions — exactly what `resolveNullaryPatterns` rewrites. -/
def LanguageDef.nullaryFvarCollisions (lang : LanguageDef) : List String :=
  let ls := lang.nullaryLabels
  let rec patNames (bound : List String) : Pattern → List String
    | .bvar _ => []
    | .fvar n => if ls.contains n && !(bound.contains n) then [n] else []
    | .apply _ args => args.attach.flatMap (fun ⟨p, _⟩ => patNames bound p)
    | .lambda _ body => patNames bound body
    | .multiLambda _ _ body => patNames bound body
    | .subst a b => patNames bound a ++ patNames bound b
    | .collection _ elems _ => elems.attach.flatMap (fun ⟨p, _⟩ => patNames bound p)
    decreasing_by all_goals sizeOf_pattern_dec
  let rec premiseNames (bound : List String) : Premise → List String
    | .freshness fc => patNames bound fc.term
    | .congruence left right => patNames bound left ++ patNames bound right
    | .scopedStep step => patNames bound step.source ++ patNames bound step.target
    | .relationQuery _ args => args.flatMap (patNames bound)
    | .forAll _ param body => premiseNames (param :: bound) body
  ((lang.rewrites.flatMap (fun r =>
      r.premises.flatMap (premiseNames []) ++ patNames [] r.left ++ patNames [] r.right)) ++
    (lang.equations.flatMap (fun e =>
      e.premises.flatMap (premiseNames []) ++ patNames [] e.left ++ patNames [] e.right))).eraseDups

mutual

theorem Pattern.resolveNullary_idem (ls bound : List String) (p : Pattern) :
    Pattern.resolveNullary ls bound (Pattern.resolveNullary ls bound p)
      = Pattern.resolveNullary ls bound p := by
  cases p with
  | bvar k => rfl
  | fvar n =>
      by_cases h : ls.contains n && !(bound.contains n)
      · simp only [Pattern.resolveNullary, if_pos h, Pattern.resolveNullaryList]
      · simp only [Pattern.resolveNullary, if_neg h]
  | apply c args =>
      simp [Pattern.resolveNullary, Pattern.resolveNullaryList_idem ls bound args]
  | lambda b body =>
      simp [Pattern.resolveNullary, Pattern.resolveNullary_idem ls _ body]
  | multiLambda k bs body =>
      simp [Pattern.resolveNullary, Pattern.resolveNullary_idem ls _ body]
  | subst a b =>
      simp [Pattern.resolveNullary, Pattern.resolveNullary_idem ls bound a,
        Pattern.resolveNullary_idem ls bound b]
  | collection ct elems rest =>
      simp [Pattern.resolveNullary, Pattern.resolveNullaryList_idem ls bound elems]

theorem Pattern.resolveNullaryList_idem (ls bound : List String) (ps : List Pattern) :
    Pattern.resolveNullaryList ls bound (Pattern.resolveNullaryList ls bound ps)
      = Pattern.resolveNullaryList ls bound ps := by
  cases ps with
  | nil => rfl
  | cons p r =>
      simp [Pattern.resolveNullaryList, Pattern.resolveNullary_idem ls bound p,
        Pattern.resolveNullaryList_idem ls bound r]

end

mutual

theorem Pattern.resolveNullary_eq_self_of_clean
    (ls bound : List String) (pattern : Pattern)
    (hclean : pattern.nullaryClean ls bound = true) :
    pattern.resolveNullary ls bound = pattern := by
  cases pattern with
  | bvar index => rfl
  | fvar name =>
      simp [Pattern.nullaryClean] at hclean
      simp [Pattern.resolveNullary]
      intro hls
      rcases hclean with hnot | hbound
      · exact (hnot hls).elim
      · exact hbound
  | apply constructor args =>
      simp only [Pattern.nullaryClean] at hclean
      simp [Pattern.resolveNullary,
        Pattern.resolveNullaryList_eq_self_of_clean ls bound args hclean]
  | lambda binder body =>
      simp only [Pattern.nullaryClean] at hclean
      simp [Pattern.resolveNullary,
        Pattern.resolveNullary_eq_self_of_clean ls _ body hclean]
  | multiLambda arity binders body =>
      simp only [Pattern.nullaryClean] at hclean
      simp [Pattern.resolveNullary,
        Pattern.resolveNullary_eq_self_of_clean ls _ body hclean]
  | subst body replacement =>
      simp only [Pattern.nullaryClean, Bool.and_eq_true] at hclean
      simp [Pattern.resolveNullary,
        Pattern.resolveNullary_eq_self_of_clean ls bound body hclean.1,
        Pattern.resolveNullary_eq_self_of_clean ls bound replacement hclean.2]
  | collection collectionType elems rest =>
      simp only [Pattern.nullaryClean] at hclean
      simp [Pattern.resolveNullary,
        Pattern.resolveNullaryList_eq_self_of_clean ls bound elems hclean]

theorem Pattern.resolveNullaryList_eq_self_of_clean
    (ls bound : List String) (patterns : List Pattern)
    (hclean : Pattern.nullaryCleanList ls bound patterns = true) :
    Pattern.resolveNullaryList ls bound patterns = patterns := by
  cases patterns with
  | nil => rfl
  | cons pattern rest =>
      simp only [Pattern.nullaryCleanList, Bool.and_eq_true] at hclean
      simp [Pattern.resolveNullaryList,
        Pattern.resolveNullary_eq_self_of_clean ls bound pattern hclean.1,
        Pattern.resolveNullaryList_eq_self_of_clean ls bound rest hclean.2]

end


theorem Premise.resolveNullary_eq_self_of_clean
    (ls bound : List String) (premise : Premise)
    (hclean : premise.nullaryClean ls bound = true) :
    premise.resolveNullary ls bound = premise := by
  induction premise generalizing bound with
  | freshness fc =>
      simp only [Premise.nullaryClean] at hclean
      simp [Premise.resolveNullary,
        Pattern.resolveNullary_eq_self_of_clean ls bound fc.term hclean]
  | congruence left right =>
      simp only [Premise.nullaryClean, Bool.and_eq_true] at hclean
      simp [Premise.resolveNullary,
        Pattern.resolveNullary_eq_self_of_clean ls bound left hclean.1,
        Pattern.resolveNullary_eq_self_of_clean ls bound right hclean.2]
  | scopedStep step =>
      simp only [Premise.nullaryClean, Bool.and_eq_true] at hclean
      cases step with
      | mk binders resultType source target =>
          simp [Premise.resolveNullary,
            Pattern.resolveNullary_eq_self_of_clean ls bound source hclean.1,
            Pattern.resolveNullary_eq_self_of_clean ls bound target hclean.2]
  | relationQuery relation args =>
      simp only [Premise.nullaryClean] at hclean
      simp [Premise.resolveNullary,
        Pattern.resolveNullaryList_eq_self_of_clean ls bound args hclean]
  | forAll collection param body ih =>
      simp only [Premise.nullaryClean] at hclean
      simp [Premise.resolveNullary, ih (param :: bound) hclean]

private theorem Premise.resolveNullary_map_eq_self_of_all_clean
    (ls bound : List String) (premises : List Premise)
    (hclean : premises.all (Premise.nullaryClean ls bound) = true) :
    premises.map (Premise.resolveNullary ls bound) = premises := by
  induction premises with
  | nil => rfl
  | cons premise rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hclean
      simp [Premise.resolveNullary_eq_self_of_clean ls bound premise hclean.1,
        ih hclean.2]

theorem RewriteRule.resolveNullary_eq_self_of_clean
    (ls : List String) (rule : RewriteRule)
    (hclean : rule.nullaryClean ls = true) :
    rule.resolveNullary ls = rule := by
  cases rule with
  | mk name typeContext premises left right =>
      simp only [RewriteRule.nullaryClean, Bool.and_eq_true] at hclean
      have hpremises := Premise.resolveNullary_map_eq_self_of_all_clean
        ls [] premises hclean.1.1
      simp [RewriteRule.resolveNullary, hpremises,
        Pattern.resolveNullary_eq_self_of_clean ls [] left hclean.1.2,
        Pattern.resolveNullary_eq_self_of_clean ls [] right hclean.2]

theorem Equation.resolveNullary_eq_self_of_clean
    (ls : List String) (equation : Equation)
    (hclean : equation.nullaryClean ls = true) :
    equation.resolveNullary ls = equation := by
  cases equation with
  | mk name typeContext premises left right =>
      simp only [Equation.nullaryClean, Bool.and_eq_true] at hclean
      have hpremises := Premise.resolveNullary_map_eq_self_of_all_clean
        ls [] premises hclean.1.1
      simp [Equation.resolveNullary, hpremises,
        Pattern.resolveNullary_eq_self_of_clean ls [] left hclean.1.2,
        Pattern.resolveNullary_eq_self_of_clean ls [] right hclean.2]

private theorem RewriteRule.resolveNullary_map_eq_self_of_all_clean
    (ls : List String) (rules : List RewriteRule)
    (hclean : rules.all (RewriteRule.nullaryClean ls) = true) :
    rules.map (RewriteRule.resolveNullary ls) = rules := by
  induction rules with
  | nil => rfl
  | cons rule rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hclean
      simp [RewriteRule.resolveNullary_eq_self_of_clean ls rule hclean.1,
        ih hclean.2]

private theorem Equation.resolveNullary_map_eq_self_of_all_clean
    (ls : List String) (equations : List Equation)
    (hclean : equations.all (Equation.nullaryClean ls) = true) :
    equations.map (Equation.resolveNullary ls) = equations := by
  induction equations with
  | nil => rfl
  | cons equation rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hclean
      simp [Equation.resolveNullary_eq_self_of_clean ls equation hclean.1,
        ih hclean.2]

theorem LanguageDef.resolveNullaryPatterns_eq_self_of_clean
    (lang : LanguageDef) (hclean : lang.resolveNullaryClean = true) :
    lang.resolveNullaryPatterns = lang := by
  simp only [LanguageDef.resolveNullaryClean, Bool.and_eq_true] at hclean
  unfold LanguageDef.resolveNullaryPatterns LanguageDef.resolveNullaryWith
  rw [RewriteRule.resolveNullary_map_eq_self_of_all_clean _ _ hclean.1]
  rw [Equation.resolveNullary_map_eq_self_of_all_clean _ _ hclean.2]

theorem Premise.resolveNullary_idem (ls bound : List String) (premise : Premise) :
    Premise.resolveNullary ls bound (Premise.resolveNullary ls bound premise) =
      Premise.resolveNullary ls bound premise := by
  induction premise generalizing bound with
  | freshness fc =>
      simp [Premise.resolveNullary, Pattern.resolveNullary_idem]
  | congruence left right =>
      simp [Premise.resolveNullary, Pattern.resolveNullary_idem]
  | scopedStep step =>
      cases step with
      | mk binders resultType source target =>
          simp [Premise.resolveNullary, Pattern.resolveNullary_idem]
  | relationQuery relation args =>
      simp [Premise.resolveNullary, Pattern.resolveNullaryList_idem]
  | forAll collection param body ih =>
      simp [Premise.resolveNullary, ih]

theorem RewriteRule.resolveNullary_idem (ls : List String) (rule : RewriteRule) :
    RewriteRule.resolveNullary ls (RewriteRule.resolveNullary ls rule) =
      RewriteRule.resolveNullary ls rule := by
  cases rule
  simp [RewriteRule.resolveNullary, Premise.resolveNullary_idem,
    Pattern.resolveNullary_idem]

theorem Equation.resolveNullary_idem (ls : List String) (equation : Equation) :
    Equation.resolveNullary ls (Equation.resolveNullary ls equation) =
      Equation.resolveNullary ls equation := by
  cases equation
  simp [Equation.resolveNullary, Premise.resolveNullary_idem,
    Pattern.resolveNullary_idem]

theorem LanguageDef.resolveNullaryWith_idem
    (ls : List String) (lang : LanguageDef) :
    LanguageDef.resolveNullaryWith ls (LanguageDef.resolveNullaryWith ls lang) =
      LanguageDef.resolveNullaryWith ls lang := by
  cases lang
  simp [LanguageDef.resolveNullaryWith, RewriteRule.resolveNullary_idem,
    Equation.resolveNullary_idem]

@[simp] theorem LanguageDef.nullaryLabels_resolveNullaryWith
    (ls : List String) (lang : LanguageDef) :
    (LanguageDef.resolveNullaryWith ls lang).nullaryLabels = lang.nullaryLabels := by
  rfl

theorem LanguageDef.resolveNullaryPatterns_idem (lang : LanguageDef) :
    lang.resolveNullaryPatterns.resolveNullaryPatterns = lang.resolveNullaryPatterns := by
  simp [LanguageDef.resolveNullaryPatterns, LanguageDef.resolveNullaryWith_idem]

/-! Scope fixtures: `forAll` parameters are named scoped variables, whereas
lambda names are metadata and actual lambda-bound occurrences are `.bvar`. -/
section ResolveNullaryFixtures

-- Ground data use structural applications; `.fvar` remains a metavariable,
-- even when its spelling happens to look like a source token.
#guard (Pattern.apply "wff" []).isGround
#guard !(Pattern.fvar "wff").isGround
#guard (Pattern.lambda (some "x") (.bvar 0)).isGround
#guard !(Pattern.bvar 0).isGround
#guard !(Pattern.collection .hashBag [] (some "rest")).isGround
#guard (Pattern.lambda none (.bvar 0)).hasCanonicalBinderMetadata
#guard !(Pattern.lambda (some "x") (.bvar 0)).hasCanonicalBinderMetadata
#guard (Pattern.multiLambda 2 [] (.bvar 1)).hasCanonicalBinderMetadata
#guard !(Pattern.multiLambda 2 ["x", "y"] (.bvar 1)).hasCanonicalBinderMetadata

private def forAllCapturePremise : Premise :=
  .forAll "K" "x"
    (.freshness
      { varName := "v"
        term := .apply "Pair" [.fvar "x", .fvar "K"] })

-- `forAll` stores (collection, parameter, body): only the parameter shadows.
-- Freshness terms are traversed, so the unshadowed nullary `K` resolves while
-- the parameter occurrence `x` remains a variable even when `x` is a label.
#guard decide
    (forAllCapturePremise.resolveNullary ["K", "x"] [] =
      .forAll "K" "x"
        (.freshness
          { varName := "v"
            term := .apply "Pair" [.fvar "x", .apply "K" []] }))

private def binderToy : LanguageDef :=
  { name := "ShadowToy"
    types := [TypeDecl.plain "T"]
    terms := [{ label := "x", category := "T", params := [],
                syntaxPattern := [.terminal "x"] }]
    equations := []
    rewrites := [{ name := "r", typeContext := [], premises := []
                   left := .lambda (some "x") (.bvar 0)
                   right := .fvar "x" }] }

-- The actual bound occurrence survives; the free RHS occurrence resolves.
#guard decide ((binderToy.resolveNullaryPatterns.rewrites.map (fun r => (r.left, r.right)))
    = [(.lambda (some "x") (.bvar 0), .apply "x" [])])

private def metadataFvarToy : LanguageDef :=
  { binderToy with
      name := "MetadataFvarToy"
      rewrites := [{ name := "r", typeContext := [], premises := []
                     left := .lambda (some "x") (.fvar "x")
                     right := .apply "x" [] }] }

-- A lambda's authored name is metadata, not a scope for `.fvar`; retaining
-- this wildcard would be a false cleanliness result.
#guard metadataFvarToy.resolveNullaryClean = false
#guard decide ((metadataFvarToy.resolveNullaryPatterns.rewrites.map (fun r => r.left))
    = [.lambda (some "x") (.apply "x" [])])
#guard metadataFvarToy.resolveNullaryPatterns.resolveNullaryClean

-- idempotence, executably, on the fixture
#guard decide
    (binderToy.resolveNullaryPatterns.resolveNullaryPatterns.rewrites.map
        (fun r => (r.left, r.right))
      = binderToy.resolveNullaryPatterns.rewrites.map (fun r => (r.left, r.right)))

-- validate-level negative fixtures: each anti-wildcard error class must fire
private def wildToy (rw : RewriteRule) : LanguageDef :=
  { name := "WildToy"
    types := [TypeDecl.plain "T"]
    terms := [{ label := "K", category := "T", params := [],
                syntaxPattern := [.terminal "K"] },
              { label := "F", category := "T",
                params := [.simple "a" (.base "T")],
                syntaxPattern := [.terminal "F", .nonTerminal "a"] }]
    equations := []
    rewrites := [rw] }

-- (f) free pattern variable colliding with an arity-1 label F = silent wildcard
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "K" []) (.fvar "F"))).validate ≠ [])
-- unknown nullary applications are not implicitly accepted as data
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "Ghost" []) (.apply "K" []))).validate ≠ [])
-- declared constructors must be used at their exact grammar arity
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "F" []) (.apply "K" []))).validate ≠ [])
-- locally nameless schemas cannot contain an out-of-scope de Bruijn index
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.bvar 0) (.apply "K" []))).validate ≠ [])
-- constructor validation traverses premise patterns as well as endpoints
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.freshness { varName := "x", term := .apply "Ghost" [] }]
    (.apply "F" [.fvar "x"]) (.fvar "x"))).validate ≠ [])
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.congruence (.apply "F" []) (.fvar "x")]
    (.apply "K" []) (.fvar "x"))).validate ≠ [])
-- (b) binder shadowing a declared label
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.lambda (some "K") (.bvar 0)) (.apply "K" []))).validate ≠ [])
-- (b-forAll) the second field is the scoped parameter and must be checked
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.forAll "items" "K" (.congruence (.fvar "K") (.fvar "K"))]
    (.apply "K" []) (.apply "K" []))).validate ≠ [])
-- (d) typeContext colliding with a declared label
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [("K", .base "T")] []
    (.apply "K" []) (.apply "K" []))).validate ≠ [])
-- (dangling) RHS variable bound nowhere
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "K" []) (.fvar "ghost"))).validate ≠ [])
-- freshness checks do not manufacture bindings for variables in their terms
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.freshness { varName := "v", term := .fvar "ghost" }]
    (.apply "K" []) (.fvar "ghost"))).validate ≠ [])
-- a `forAll` parameter is local to its body and cannot escape to the RHS
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.forAll "items" "x" (.congruence (.fvar "x") (.fvar "x"))]
    (.apply "K" []) (.fvar "x"))).validate ≠ [])
-- congruence target matching may introduce a binding used by the RHS
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" []
    [.congruence (.fvar "x") (.fvar "y")]
    (.apply "F" [.fvar "x"]) (.fvar "y"))).validate = [])
-- and a fully-clean rule validates
#guard decide ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "F" [.fvar "x"]) (.fvar "x"))).validate = [])

private def ioRelationModes : RelationModeTable :=
  [{ relation := "rel", args := [.input, .output] }]

private def modeCheckedFlowToy : LanguageDef :=
  wildToy (RewriteRule.mk (bindings := none) "flow" []
      [.relationQuery "rel" [.fvar "source", .fvar "target"]]
      (.apply "F" [.fvar "source"]) (.fvar "target"))

private def ioRelationSignatures : List LogicRelationDecl :=
  [{ name := "rel", argTypes := [.base "T", .base "T"] }]

private def wrongRelationArityToy : LanguageDef :=
  { modeCheckedFlowToy with
    rewrites := [RewriteRule.mk (bindings := none) "flow" []
      [.relationQuery "rel" [.fvar "source"]]
      (.apply "F" [.fvar "source"]) (.fvar "source")] }

-- Supplied modes are checked against the declared signature, not inferred from
-- the relation spelling.
#guard modeCheckedFlowToy.validate.isEmpty
#guard wrongRelationArityToy.validate.isEmpty
#guard (modeCheckedFlowToy.executionAdmissionErrors
    ioRelationModes ioRelationSignatures).isEmpty
#guard !(modeCheckedFlowToy.executionAdmissionErrors
    (ioRelationModes ++ ioRelationModes) ioRelationSignatures).isEmpty
#guard !(modeCheckedFlowToy.executionAdmissionErrors
    [{ relation := "rel", args := [.input] }] ioRelationSignatures).isEmpty
#guard !(modeCheckedFlowToy.executionAdmissionErrors
    [{ relation := "undeclared", args := [.input, .output] }]
      ioRelationSignatures).isEmpty

private def duplicateRuleNameToy : LanguageDef :=
  let rule := RewriteRule.mk (bindings := none) "duplicate" [] []
    (.apply "F" [.fvar "x"]) (.fvar "x")
  { wildToy rule with rewrites := [rule, rule] }

#guard !duplicateRuleNameToy.validate.isEmpty

-- Freshness subjects and collection rests must be actual matcher bindings.
#guard (wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.freshness
      { varName := "x"
        term := .collection .hashBag [] (some "rest") }]
    (.apply "Pair"
      [.fvar "x", .collection .hashBag [] (some "rest")])
    (.collection .hashBag [] (some "rest")))).executionFlowErrors [] |>.isEmpty

-- Lambda display names are metadata ignored by matching, not binding evidence.
#guard !((wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.freshness
      { varName := "x"
        term := .collection .hashBag [] (some "rest") }]
    (.apply "Pair"
      [.lambda (some "x") (.bvar 0), .collection .hashBag [] (some "rest")])
    (.collection .hashBag [] (some "rest")))).executionFlowErrors []).isEmpty

-- Congruence consumes its source and produces bindings from its target.
#guard (wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.congruence (.fvar "source") (.fvar "target")]
    (.apply "F" [.fvar "source"]) (.fvar "target"))).executionFlowErrors [] |>.isEmpty

-- A mode-declared relation can produce a value that a later freshness check
-- and the RHS consume.
#guard (wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.relationQuery "rel" [.fvar "source", .fvar "target"],
     .freshness { varName := "target", term := .fvar "source" }]
    (.apply "F" [.fvar "source"]) (.fvar "target"))).executionFlowErrors
      ioRelationModes |>.isEmpty

-- Freshness consumes no bindings and cannot use names that are wholly absent.
#guard !((wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.freshness { varName := "ghost", term := .fvar "missing" }]
    (.apply "K" []) (.apply "K" []))).executionFlowErrors []).isEmpty

-- Premise order matters: a later relation output cannot justify an earlier
-- freshness check.
#guard !((wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.freshness { varName := "target", term := .fvar "source" },
     .relationQuery "rel" [.fvar "source", .fvar "target"]]
    (.apply "F" [.fvar "source"]) (.fvar "target"))).executionFlowErrors
      ioRelationModes).isEmpty

-- A congruence source must already be available.
#guard !((wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.congruence (.fvar "source") (.fvar "target")]
    (.apply "K" []) (.fvar "target"))).executionFlowErrors []).isEmpty

-- `forAll` remains an explicit unsupported capability in this flow profile.
#guard !((wildToy (RewriteRule.mk (bindings := none) "flow" []
    [.forAll "items" "x" (.congruence (.fvar "x") (.fvar "x"))]
    (.apply "K" []) (.apply "K" []))).executionFlowErrors []).isEmpty

private def asymmetricFlowEquation : Equation :=
  { name := "asymmetric"
    typeContext := []
    premises := [.relationQuery "rel" [.fvar "source", .fvar "target"]]
    left := .apply "F" [.fvar "source"]
    right := .apply "F" [.fvar "target"] }

-- Equation admission checks both orientations; this mode assignment supports
-- the forward direction but not the reverse one.
#guard !(({ wildToy (RewriteRule.mk (bindings := none) "noop" [] []
      (.apply "K" []) (.apply "K" [])) with
    rewrites := []
    equations := [asymmetricFlowEquation] }).executionFlowErrors
      ioRelationModes).isEmpty

-- The wrapper is fail-closed but intentionally claims only structural and
-- ordered-flow admission, not source adequacy.
#guard ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "F" [.fvar "x"]) (.fvar "x"))).admitExecutionFlow? []).isSome
#guard ((wildToy (RewriteRule.mk (bindings := none) "r" [] []
    (.apply "K" []) (.fvar "ghost"))).admitExecutionFlow? []).isNone

example : binderToy.resolveNullaryPatterns.resolveNullaryPatterns =
    binderToy.resolveNullaryPatterns :=
  LanguageDef.resolveNullaryPatterns_idem binderToy

end ResolveNullaryFixtures

end Mettapedia.OSLF.MeTTaIL.Syntax
