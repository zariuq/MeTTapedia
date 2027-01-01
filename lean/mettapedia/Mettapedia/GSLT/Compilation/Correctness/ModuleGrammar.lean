module

public import Mettapedia.GSLT.Parsing.ClassAwareParserPackOutput
public import Mettapedia.GSLT.Parsing.ClassAwareParserPackHeightPotential
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Whole-input readings of authored module grammars

The grammar and a token stream determine the parse alternatives. A
certificate retains the actual productions selected, including equal
productions at different positions. Its result tree is computed by
replay. Projection consumes syntax nodes, list constructors, coercions
and checked token positions. The ordinary module decoder reads the
projected syntax.

The bounded enumeration is exhaustive in the limit. No global
termination assumption on a grammar is required. A validated height
potential also gives a single sufficient finite bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCorrespondence ClassAwareParserPackCertificate
open ClassAwareParserPackEnumeration ClassAwareParserPackHeightPotential
open ParserProfileSemantics PresentationExprSemantics
open LanguageDefSyntaxCompiler (Binding CompiledRule compileRules?)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (packText packItems)

structure Token where
  code : Nat
  category : String
  value : String
  spelling : String
  deriving DecidableEq, Repr

abbrev Input := List Token
def codes (xs : Input) := xs.map Token.code

inductive Action where
  | constructor (category label : String)
  | emptyList (category : String)
  | singleton (category : String)
  | cons (category : String)
  | pass
  | token (category : String)
  deriving DecidableEq, Repr

def span (a b : Nat) : Atom := .expression [.symbol "LbnfSpanV1", .grounded (.int a), .grounded (.int b)]

def Token.atom (t : Token) (start stop : Nat) : Atom :=
  .expression [.symbol "LbnfAstTokenV1", .grounded (.string t.category),
    .grounded (.string t.category), packText t.value.toList, .symbol "LbnfNoTokenPositionV1",
    span start stop, packText t.spelling.toList]

def node (cat label : String) (start stop : Nat) (children : List Atom) : Atom :=
  .expression [.symbol "LbnfAstNodeV1", .grounded (.string cat), .grounded (.string label),
    span start stop, packItems children]

def sequence (cat : String) (start stop : Nat) (children : List Atom) : Atom :=
  .expression [.symbol "LbnfAstListV1", .grounded (.string cat), span start stop, packItems children]

theorem node_read (cat label : String) (a b : Nat) (xs : List Atom) :
    LbnfDecode.node (node cat label a b xs) = .ok (label,xs) := by
  rw [node, LbnfDecode.node, LbnfDecode.items_packItems]
  rfl

theorem list_read (cat : String) (a b : Nat) (xs : List Atom) :
    LbnfDecode.list (sequence cat a b xs) = .ok xs := LbnfDecode.items_packItems _

theorem scalar_read (t : Token) (a b : Nat) (ordinary : t.category ≠ "QuotedName") :
    LbnfDecode.token (t.atom a b) = .ok t.value := by
  rw [Token.atom, LbnfDecode.token.eq_2]
  · simp [LbnfDecode.text_packText]
  · simp [ordinary]

/-- Flatten exactly one list spine. Nested lists keep their own boundaries. -/
def reduce (start stop : Nat) (children : List Atom) : Action → Option Atom
  | .constructor c label => some (node c label start stop children)
  | .emptyList c => if children.isEmpty then some (sequence c start stop []) else none
  | .singleton c => if children.length == 1 then some (sequence c start stop children) else none
  | .cons c => match children with
    | [head,.expression [.symbol "LbnfAstListV1", .grounded (.string cat), _, tail]] => do
      guard (cat = c)
      let rest ← (LbnfDecode.items tail).toOption
      return sequence c start stop (head :: rest)
    | _ => none
  | .pass => match children with
    | [a] => some a
    | _ => none
  | .token _ => none

theorem reduce_cons (cat : String) (a b i : Nat) (x : Atom) (xs : List Atom) :
    reduce a b [x,sequence cat i b xs] (.cons cat) = some (sequence cat a b (x :: xs)) := by
  simp [reduce,sequence,LbnfDecode.items_packItems,Except.toOption]

/-- Terminals of structural productions have already been checked and
discarded by the syntax compiler. A lexical action must still identify
the exact physical token contributing its value. -/
def project (action : String → Option Action) (xs : Input) : CST → Option Atom
  | .terminal .. => none
  | .node label a b cs => do
    let op ← action label
    match op with
    | .token cat =>
      let tok ← xs[a]?
      guard (tok.category = cat ∧ b = a + 1 ∧ cs = [.terminal [tok.code] a b])
      return tok.atom a b
    | other => reduce a b (← children cs) other
where
  children : List CST → Option (List Atom)
    | [] => some []
    | c :: cs => do return (← project action xs c) :: (← children cs)

structure Grammar where
  syntaxRules : LanguageDef.Source
  binding : Binding
  literal : String → Option (List Nat)
  profile : ParserProfileLayer
  action : String → Option Action

structure Plan (G : Grammar) where
  rules : List CompiledRule
  machine : CompiledParserPackPlan
  translate : compileRules? G.binding G.syntaxRules = some rules
  compiled : compileParserPackPlan? G.literal G.profile rules = some machine

def build (G : Grammar) : Option (Plan G) :=
  match h : compileRules? G.binding G.syntaxRules with
  | none => none
  | some rules =>
    match k : compileParserPackPlan? G.literal G.profile rules with
    | none => none
    | some machine => some ⟨rules,machine,h,k⟩

theorem build_exact {G : Grammar} (p : Plan G) : build G = some p := by
  unfold build
  split
  · rename_i h
    rw [p.translate] at h
    contradiction
  · rename_i rules h
    rw [p.translate] at h
    obtain rfl := Option.some.inj h
    split
    · rename_i h
      rw [p.compiled] at h
      contradiction
    · rename_i m hm
      rw [p.compiled] at hm
      obtain rfl := Option.some.inj hm
      rfl

namespace Plan

variable {G : Grammar} (p : Plan G) (xs : Input)

abbrev Recognizes (t : CST) := SourcePlanRootDerives G.literal G.profile p.rules (codes xs) t

def replay (c : Certificate) : Option CST :=
  (ClassAwareParserPackReplay.replay G.profile p.machine (codes xs)
    p.machine.lexical.startSort 0 (codes xs).length c).map Sigma.fst

theorem replay_iff (c : Certificate) (t : CST) :
    p.replay xs c = some t ↔
      Nonempty (Replays G.profile p.machine (codes xs) c p.machine.lexical.startSort
        0 (codes xs).length t) := by
  constructor
  · intro h
    obtain ⟨⟨tree,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨proof⟩
  · rintro ⟨proof⟩
    exact ClassAwareParserPackOutput.replay_output proof

/-- Every derivation of the authored grammar is represented by a
unique portable parse certificate at this exact tree. -/
noncomputable def certificates (t : CST) :
    p.Recognizes xs t ≃ AdmittedRootCertificate G.profile p.machine (codes xs) t :=
  (sourcePlanRootDerivationEquiv (ParserPackPlanAgreement.of_compilation p.compiled) t).trans
    (rootDerivationCertificateEquiv _ _ _ _)

theorem recognizes_iff (t : CST) :
    Nonempty (p.Recognizes xs t) ↔ ∃ c, p.replay xs c = some t := by
  constructor
  · rintro ⟨d⟩
    let a := p.certificates xs t d
    exact ⟨a.val,(p.replay_iff xs _ t).mpr a.property⟩
  · rintro ⟨c,h⟩
    exact ⟨(p.certificates xs t).symm ⟨c,(p.replay_iff xs c t).mp h⟩⟩

def forest (height : Nat) := rootCatalogueRows height G.profile p.machine (codes xs)

theorem occurs_iff (c : Certificate) (t : CST) :
    (∃ h, (c,t) ∈ p.forest xs h) ↔ p.replay xs c = some t := by
  constructor
  · rintro ⟨_,m⟩
    exact (p.replay_iff xs _ _).mpr (rootCatalogueRows_replay m)
  · intro h
    obtain ⟨r⟩ := (p.replay_iff xs c t).mp h
    refine ⟨r.derivation.height, List.mem_map.mpr ⟨⟨Certificate.ofDerivation r.derivation,t⟩,?_,?_⟩⟩
    · exact ParserPackRootDerives.mem_enumerateRootWithin r.derivation (le_refl _)
    · exact congrArg (fun z => (z,t)) r.certificate_derivation

theorem finite_forest (potential : HeightPotential) (valid : potential.validate p.machine)
    (c : Certificate) (t : CST) :
    (c,t) ∈ p.forest xs (potential.rootFuel p.machine (codes xs)) ↔ p.replay xs c = some t := by
  constructor
  · exact fun h => (p.occurs_iff xs c t).mp ⟨_,h⟩
  · intro h
    obtain ⟨r⟩ := (p.replay_iff xs c t).mp h
    have bound := potential.rootHeightBound (profile := G.profile)
      ((potential.validate_eq_true_iff p.machine).mp valid) (codes xs)
    exact r.certificate_derivation ▸ rootCatalogueRows_complete bound t r.derivation

end Plan

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
