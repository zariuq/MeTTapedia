module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.String.Basic
public meta import Mettapedia.Tools.ExposedRepr
meta import Mettapedia.Tools.ConstructorMatcher

/-!
# Authored sorts and grammar constructors

This layer records type expressions, constructor parameters and the surface
syntax used to declare a grammar. It supplies exact, ordered free-reference
observations for scoped syntax operators.
-/

@[expose] public section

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.CollType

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.CarrierKind

/-- Named type declaration in the authored language definition. -/
structure TypeDecl where
  name : String
  carrier : CarrierKind := .ast
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr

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

/-- Base type names referenced by a type expression. -/
def baseNames : TypeExpr → List String
  | .base name => [name]
  | .arrow dom cod => baseNames dom ++ baseNames cod
  | .multiBinder inner => baseNames inner
  | .collection _ inner => baseNames inner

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.TermParam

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

/-- Rust-style compile-time syntax operators authored inside `terms { ... }`
    syntax patterns. These stay in the single Lean `LanguageDef` rather than
    being hidden in backend text. -/
inductive SyntaxPatternOp where
  | var : String → SyntaxPatternOp
  | sep : String → String → Option SyntaxPatternOp → SyntaxPatternOp
  | zip : String → String → SyntaxPatternOp
  | map : SyntaxPatternOp → List String → List SyntaxItem → SyntaxPatternOp
  | opt : List SyntaxItem → SyntaxPatternOp

end

expose_constructor_matcher SyntaxItem "instReprSyntaxItem.repr_1.match_1"
expose_constructor_matcher SyntaxPatternOp "instReprSyntaxItem.repr_2.match_1"

deriving instance Repr for SyntaxItem
deriving instance Repr for SyntaxPatternOp

/-! ## DecidableEq for SyntaxItem / SyntaxPatternOp

These are mutual because syntax operators can contain nested `List SyntaxItem`
payloads (`map` / `opt`), and syntax items can contain operators via `.op`.
-/

mutual
  def decEqSyntaxItem : (a b : SyntaxItem) → Decidable (a = b)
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

  def decEqSyntaxPatternOp : (a b : SyntaxPatternOp) → Decidable (a = b)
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

  def decEqSyntaxPatternOpOption :
      (a b : Option SyntaxPatternOp) → Decidable (a = b)
    | none, none => isTrue rfl
    | some a, some b =>
        match decEqSyntaxPatternOp a b with
        | isTrue h => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    | none, some _ => isFalse (by intro h; cases h)
    | some _, none => isFalse (by intro h; cases h)

  def decEqSyntaxItemList :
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

section

-- Keep the String membership instance used by the authored traversal.
attribute [local instance 1001] Std.LawfulBEqOrd.lawfulBEq

mutual
  def freeRefsOp : SyntaxPatternOp → List String
    | .var name => [name]
    | .sep collection _ none => [collection]
    | .sep _ _ (some source) => freeRefsOp source
    | .zip left right => [left, right]
    | .map source binders body =>
        freeRefsOp source ++ freeRefsItems binders body
    | .opt inner => freeRefsItems [] inner

  def freeRefsItems (bound : List String) : List SyntaxItem → List String
    | [] => []
    | item :: rest =>
        freeRefsItem bound item ++ freeRefsItems bound rest

  def freeRefsItem (bound : List String) : SyntaxItem → List String
    | .terminal _ => []
    | .nonTerminal name =>
        if name ∈ bound then [] else [name]
    | .separator _ => []
    | .delimiter _ _ => []
    | .op op => freeRefsOpWithBound bound op

  def freeRefsOpWithBound (bound : List String) : SyntaxPatternOp → List String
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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.TermEvalPolicy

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.CollectionAlgebra

/-- A collection-valued constructor may expose the collection node itself or
retain its named application. The latter distinguishes independent operations
that use the same collection carrier. -/
inductive CollectionRepresentation where
  | bare
  | wrapped
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.CollectionRepresentation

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
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule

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

namespace LanguageDef

/-- Decide whether a first-order concrete-syntax item uses only literal
presentation data or a declared constructor parameter. -/
def concreteSyntaxItemAllowed (boundNames : List String) : SyntaxItem → Bool
  | .terminal _ => true
  | .nonTerminal name => boundNames.contains name
  | .separator _ | .delimiter _ _ => true
  | .op _ => false

end LanguageDef

end Mettapedia.OSLF.MeTTaIL.Syntax
