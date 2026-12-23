module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LexicalNames
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback
public import Mettapedia.GSLT.Control.OperatorTemplates

/-!
# Patterns written inside interpretation and notation strings

The start category changes from a document to a pattern. The scanner,
productions, lexical matchers and tree projection come from the reader
of the enclosing module. Candidate spans can overlap. Only completed
parses of the whole token sequence take part in the reading.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EmbeddedPatterns

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCorrespondence ClassAwareParserPackCertificate
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar

abbrev Choice := Nat × Certificate
abbrev Cache := Std.HashMap (String × Nat) (List Choice)
abbrev Step := String → Nat → StateM Cache (List Choice)

def fields (xs : Array Token) (next : Step) (i : Nat) :
    List PackItem → StateM Cache (List (Nat × ItemsCertificate))
  | [] => return [(i,.nil i)]
  | .terminal (.char c) :: rest => do
    if xs[i]?.map (·.code) != some c then return []
    return (← fields xs next (i+1) rest).map fun (j,tail) =>
      (j,.terminal (.char c) i (i+1) tail)
  | .nonterminal sort :: rest => do
    let mut ways := []
    for (j,head) in ← next sort i do
      for (k,tail) in ← fields xs next j rest do
        ways := (k,ItemsCertificate.nonterminal sort i j head tail) :: ways
    return ways.reverse
  | _ => return []

/-- A recursive call in the pattern grammar either consumes a token
or changes category. Mark each (category, position) during its descent. -/
def propose (lex : List CompiledLexicalProduction)
    (rows : ContextualInputs.Guided.Productions) (xs : Array Token) :
    Nat → Step
  | 0,_,_ => return []
  | fuel+1,sort,i => do
    if let some choices := (← get)[(sort,i)]? then return choices
    if let some (p,n) := lex.zipIdx.find? (fun row => row.1.resultSort == sort) then
      if xs[i]?.map (·.category) != some sort then return []
      return [(i+1,.lexical n p.matcher i (i+1))]
    modify fun cache => cache.insert (sort,i) []
    let mut choices := []
    for (n,rhs,_) in rows.getD sort [] do
      for (k,branch) in ← fields xs (propose lex rows xs fuel) i rhs do
        choices := (k,Certificate.structural n i k branch) :: choices
    modify fun cache => cache.insert (sort,i) choices
    return choices

def projection (r : Reader) (input : Input) (c : Certificate) : Option Atom := do
  let checked ← ClassAwareParserPackReplay.replay r.grammar.profile r.plan.machine
    (codes input) "Pattern" 0 (codes input).length c
  project r.grammar.action input checked.1

def proposals (r : Reader) (input : Input) : List Certificate :=
  let rows := ContextualInputs.Guided.table r
  let bound := (rows.size + 1) * (input.length + 1) + 1
  let lex := r.plan.machine.lexical.productions
  let options := (propose lex rows input.toArray bound "Pattern" 0).run' {}
  options.filterMap fun (stop,c) => if stop = input.length then some c else none

def trees (r : Reader) (text : String) : List Atom := Id.run do
  let some input := r.scan text | return []
  return (proposals r input).filterMap (projection r input)

/-- Every returned syntax tree is the projection of a replayed derivation
of the pattern category on exactly these tokens. -/
theorem recognized {r : Reader} {text : String} {a : Atom} (found : a ∈ trees r text) :
    ∃ input c t, r.scan text = some input ∧
      Nonempty (Replays r.grammar.profile r.plan.machine (codes input) c
        "Pattern" 0 (codes input).length t) ∧ project r.grammar.action input t = some a := by
  cases h : r.scan text with
  | none => simp [trees,h] at found
  | some input =>
    simp only [trees,h,Id.run] at found
    obtain ⟨c,_,projected⟩ := List.mem_filterMap.mp found
    obtain ⟨checked,_,ok⟩ := Option.bind_eq_some_iff.mp projected
    exact ⟨input,c,checked.1,rfl,⟨checked.2⟩,ok⟩

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)

/-- A unique reading is required before the application can be used.
The reader of the destination supplies its nullaries. Names introduced
by the template shadow those declarations. Explicit indices cannot refer
to parameters that have only a surface spelling. -/
def body (r : Reader) (visible formals : List String) (s : String) :
    LbnfDecode.Decode Pattern := do
  unless formals.Nodup do throw "duplicate template argument"
  let [tree] := trees r s | throw "expected a unique operation image"
  let parsed ← LbnfDecode.pattern tree
  let resolved := Pattern.resolveNullary visible formals (CoreReduction.bindNames [] parsed)
  unless resolved.isWellScoped do throw "unbound template index"
  return CoreReduction.bindNames (formals.map some) resolved

def operation (r : Reader) (visible formals : List String) (name s : String) :
    LbnfDecode.Decode Rule := do
  let p ← body r visible formals s
  if p.freeFvarNames.isEmpty then
    match Mettapedia.GSLT.Control.OperatorTemplates.rule name formals.length p with
    | none => .error s!"bad scope in the image of {name}"
    | some op => .ok op
  else .error s!"unbound name in the image of {name}"

open Mettapedia.GSLT.Control.OperatorTemplates (slots rule rule_read build_subst lookup)

/-- Instantiation of an operator commutes with substitution into its
arguments, including in arguments copied underneath new binders. -/
theorem application {r : Reader} {visible formals : List String} {name s : String}
    {op : Rule} (ok : operation r visible formals name s = .ok op)
    (xs : List Pattern) (arity : xs.length = formals.length)
    (σ : _root_.Mettapedia.OSLF.MeTTaIL.ContextSubstitution.Assignment) :
    Mettapedia.GSLT.Control.OperatorTemplates.build [op] (Pattern.literalHead name) (xs.map (_root_.Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute σ)) =
      _root_.Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute σ (_root_.Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute (slots xs) op.image) := by
  have shape : op.symbol = Pattern.literalHead name ∧ op.arity = formals.length := by
    unfold operation at ok
    obtain ⟨p,_,image⟩ := SortReadback.bind_ok ok
    split at image <;> try contradiction
    split at image <;> try contradiction
    cases image
    rename_i h
    exact ⟨(rule_read.mp h).1,(rule_read.mp h).2.1⟩
  rw [build_subst]
  simp [Mettapedia.GSLT.Control.OperatorTemplates.build,lookup,shape.1,shape.2,arity]

#print axioms application
#print axioms recognized

end Mettapedia.GSLT.LanguageDef.ModuleSource.EmbeddedPatterns
