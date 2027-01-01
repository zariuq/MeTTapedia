module

meta import MeTTailCore.Tools.EnumIndex
meta import MeTTailCore.Tools.ReprMatchers
public import MeTTailCore.ArtifactText

public section

namespace MeTTailCore.MeTTaIL.Syntax

open MeTTailCore.ArtifactText (jsonStr jsonNat)

inductive CollType where
  | vec
  | hashBag
  | hashSet
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.CollType
derive_enum_index _root_.MeTTailCore.MeTTaIL.Syntax.CollType
deriving instance @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.CollType

inductive TypeExpr where
  | base : String → TypeExpr
  | arrow : TypeExpr → TypeExpr → TypeExpr
  | multiBinder : TypeExpr → TypeExpr
  | collection : CollType → TypeExpr → TypeExpr
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.TypeExpr
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.TypeExpr

namespace TypeExpr

@[expose] def baseType (name : String) : TypeExpr := .base name

@[expose] def proc : TypeExpr := baseType "Proc"

@[expose] def name : TypeExpr := baseType "Name"

@[expose] def term : TypeExpr := baseType "Term"

@[expose] def funType (dom cod : TypeExpr) : TypeExpr := .arrow dom cod

@[expose] def bag (elem : TypeExpr) : TypeExpr := .collection .hashBag elem

@[expose] def vec (elem : TypeExpr) : TypeExpr := .collection .vec elem

@[expose] def set (elem : TypeExpr) : TypeExpr := .collection .hashSet elem

end TypeExpr

inductive TermParam where
  | simple : String → TypeExpr → TermParam
  | abstraction : String → TypeExpr → TermParam
  | multiAbstraction : String → TypeExpr → TermParam
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.TermParam
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.TermParam

inductive SyntaxItem where
  | terminal : String → SyntaxItem
  | nonTerminal : String → SyntaxItem
  | separator : String → SyntaxItem
  | delimiter : String → String → SyntaxItem
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.SyntaxItem
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.SyntaxItem

structure GrammarRule where
  label : String
  category : String
  params : List TermParam
  syntaxPattern : List SyntaxItem
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.GrammarRule
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.GrammarRule

inductive Pattern where
  | bvar : Nat → Pattern
  | fvar : String → Pattern
  | apply : String → List Pattern → Pattern
  | lambda : Pattern → Pattern
  | multiLambda : Nat → Pattern → Pattern
  | subst : Pattern → Pattern → Pattern
  | collection : CollType → List Pattern → Option String → Pattern
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.Pattern

mutual
  @[expose] def decEqPattern : (a b : Pattern) → Decidable (a = b)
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
    | .lambda b₁, .lambda b₂ =>
      match decEqPattern b₁ b₂ with
      | isTrue hb => isTrue (by subst hb; rfl)
      | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
    | .multiLambda n₁ b₁, .multiLambda n₂ b₂ =>
      if hn : n₁ = n₂ then
        match decEqPattern b₁ b₂ with
        | isTrue hb => isTrue (by subst hn; subst hb; rfl)
        | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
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
    | .bvar _, .fvar _ => isFalse Pattern.noConfusion
    | .bvar _, .apply _ _ => isFalse Pattern.noConfusion
    | .bvar _, .lambda _ => isFalse Pattern.noConfusion
    | .bvar _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .bvar _, .subst _ _ => isFalse Pattern.noConfusion
    | .bvar _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .fvar _, .bvar _ => isFalse Pattern.noConfusion
    | .fvar _, .apply _ _ => isFalse Pattern.noConfusion
    | .fvar _, .lambda _ => isFalse Pattern.noConfusion
    | .fvar _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .fvar _, .subst _ _ => isFalse Pattern.noConfusion
    | .fvar _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .bvar _ => isFalse Pattern.noConfusion
    | .apply _ _, .fvar _ => isFalse Pattern.noConfusion
    | .apply _ _, .lambda _ => isFalse Pattern.noConfusion
    | .apply _ _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .subst _ _ => isFalse Pattern.noConfusion
    | .apply _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .lambda _, .bvar _ => isFalse Pattern.noConfusion
    | .lambda _, .fvar _ => isFalse Pattern.noConfusion
    | .lambda _, .apply _ _ => isFalse Pattern.noConfusion
    | .lambda _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .lambda _, .subst _ _ => isFalse Pattern.noConfusion
    | .lambda _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .bvar _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .fvar _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .lambda _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .subst _ _ => isFalse Pattern.noConfusion
    | .multiLambda _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .bvar _ => isFalse Pattern.noConfusion
    | .subst _ _, .fvar _ => isFalse Pattern.noConfusion
    | .subst _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .lambda _ => isFalse Pattern.noConfusion
    | .subst _ _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .subst _ _, .collection _ _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .bvar _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .fvar _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .apply _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .lambda _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .multiLambda _ _ => isFalse Pattern.noConfusion
    | .collection _ _ _, .subst _ _ => isFalse Pattern.noConfusion

  @[expose] def decEqPatternList : (a b : List Pattern) → Decidable (a = b)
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

namespace Pattern

@[match_pattern] abbrev var (name : String) : Pattern := .fvar name

@[expose] def mkFVar (name : String) : Pattern := .fvar name

@[expose] def mkBVar (n : Nat) : Pattern := .bvar n

@[expose] def mkApp (constructor : String) (args : List Pattern) : Pattern :=
  .apply constructor args

@[expose] def mkBag (elements : List Pattern) (rest : Option String := none) : Pattern :=
  .collection .hashBag elements rest

end Pattern

/-! ## JSON Serialization for Artifact Export

These produce JSON matching the Rust `PatternNode` / `PremiseNode` enums
which use `#[serde(tag = "kind", rename_all = "snake_case")]`.
The format is language-agnostic — any `RuntimeGrammar` can use it. -/

mutual
  @[expose] def Pattern.renderJson : Pattern → String
    | .bvar n => "{\"kind\":\"bvar\",\"index\":" ++ jsonNat n ++ "}"
    | .fvar name => "{\"kind\":\"fvar\",\"name\":" ++ jsonStr name ++ "}"
    | .apply ctor args =>
        "{\"kind\":\"apply\",\"ctor\":" ++ jsonStr ctor
          ++ ",\"args\":[" ++ String.intercalate "," (renderJsonPatternList args) ++ "]}"
    | .lambda body =>
        "{\"kind\":\"lambda\",\"body\":" ++ body.renderJson ++ "}"
    | .multiLambda arity body =>
        "{\"kind\":\"multi_lambda\",\"arity\":" ++ jsonNat arity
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
          | some r => jsonStr r
        "{\"kind\":\"collection\",\"collection_type\":"
          ++ jsonStr ctStr
          ++ ",\"elements\":[" ++ String.intercalate "," (renderJsonPatternList elements)
          ++ "],\"rest\":" ++ restJson ++ "}"
  @[expose] def renderJsonPatternList : List Pattern → List String
    | [] => []
    | p :: ps => p.renderJson :: renderJsonPatternList ps
end

structure FreshnessCondition where
  varName : String
  term : Pattern
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.FreshnessCondition
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.FreshnessCondition

inductive Premise where
  | freshness : FreshnessCondition → Premise
  | congruence : Pattern → Pattern → Premise
  | relationQuery : String → List Pattern → Premise
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.Premise
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.Premise

@[expose] def Premise.renderJson : Premise → String
  | .freshness fc =>
      "{\"kind\":\"freshness\",\"var_name\":" ++ jsonStr fc.varName
        ++ ",\"term\":" ++ fc.term.renderJson ++ "}"
  | .congruence lhs rhs =>
      "{\"kind\":\"congruence\",\"lhs\":" ++ lhs.renderJson
        ++ ",\"rhs\":" ++ rhs.renderJson ++ "}"
  | .relationQuery rel args =>
      "{\"kind\":\"relation_query\",\"relation\":" ++ jsonStr rel
        ++ ",\"args\":[" ++ String.intercalate "," (args.map Pattern.renderJson) ++ "]}"

structure Equation where
  name : String
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.Equation
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.Equation

structure RewriteRule where
  name : String
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.RewriteRule
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.Syntax.RewriteRule

/-- The runtime grammar stores sort names and the rules used by this engine.
A value alone supplies no evidence of binding or type checking. -/
structure RuntimeGrammar where
  name : String
  types : List String
  terms : List GrammarRule
  equations : List Equation
  rewrites : List RewriteRule
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.Syntax.RuntimeGrammar

end MeTTailCore.MeTTaIL.Syntax
