module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations

/-!
# Judgment and rule parameters with dependent telescopes

A declaration orders its input and output slots once. A later slot
can use any earlier slot. A bracketed argument has its own local
telescope, whose variables remain local to that argument. Reading
the body of a rule retains named calls, local hypotheses and
ordinary expression syntax, including applications of a section.

The declaration planner chooses the theory before any of the slots
are interpreted. This permits testing an alternate interpretation
without admitting any declaration of an unselected theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr TermParam GrammarRule)
open LbnfDecode (Decode node list token operationParam)
open ContextualOperationDeclarations (Argument Operation)
open InductiveSyntax (Term Family)

structure Header where
  name : String
  inputs : List Argument
  outputs : List Argument
  observation : Judgments.Observation := .ordinary
  afterObjects : Option Nat := none
  /-- A signature inferred from external premises has typed calls but
  takes no slot in the native list of authored modes. -/
  externalRelation : Bool := false

def Header.fields (h : Header) := h.inputs ++ h.outputs

/-- An occurrence in an applied sort refers to its full type term in
the parameter telescope. No new parameter or global sort is introduced. -/
abbrev LocalSorts := List (String × Term)

structure Rule where
  name : String
  arguments : List Argument
  premises : List Judgments.Premise
  conclusion : Judgments.Call
  afterObjects : Option Nat := none
  localSorts : LocalSorts := []

def collTypeName : Mettapedia.OSLF.MeTTaIL.Syntax.CollType → String
  | .hashBag => "HashBag"
  | .hashSet => "HashSet"
  | .vec     => "Vec"

def simple : TypeExpr → Decode Term
  | .base name => return .name name
  | .arrow a b => return .arrow (← simple a) (← simple b)
  | .multiBinder _ => throw "a variadic dependency needs its declared length"
  | .collection k a => return .app (.name (collTypeName k)) (← simple a)

def ordinary (name : String) (s : TypeExpr) : Decode Argument := do
  return ⟨name,[],← simple s⟩

/-- The sort of a whole abstraction of variable width. Its two indices
are the common domain of its binders and the sort of its body. The
declaration of this family is installed only where it is used. -/
def blockName : String := "$$block"

def blockFamily : Operation :=
  ⟨blockName,[⟨"domain",[],.name "Type"⟩,⟨"body",[],.name "Type"⟩],.name "Type"⟩

def blockType (a b : Term) : Term := .app (.app (.name blockName) a) b

theorem blockType_injective {a b c d : Term} :
    blockType a b = blockType c d ↔ a = c ∧ b = d := by
  simp [blockType]

def valueType : TypeExpr → Decode Term
  | .arrow (.multiBinder a) b => return blockType (← simple a) (← simple b)
  | a => simple a

def value (name : String) (s : TypeExpr) : Decode Argument := do
  return ⟨name,[],← valueType s⟩

/-- Each named slot consumes one domain. The type remaining after
the last slot may itself be a function. -/
def binders : List String → TypeExpr → Decode (List InductiveSyntax.Binder × Term)
  | [], t => return ([], ← simple t)
  | x :: xs, .arrow dom body => do
    let (tail,result) ← binders xs body
    return (⟨x, ← simple dom⟩ :: tail, result)
  | _ :: _, _ => throw "a binding field has fewer domains than binders"

theorem binder_names {xs ty bs result} (ok : binders xs ty = .ok (bs,result)) :
    bs.map InductiveSyntax.Binder.name = xs := by
  induction xs generalizing ty bs with
  | nil =>
    simp only [binders,bind,Except.bind] at ok
    split at ok <;> first | contradiction | cases ok; rfl
  | cons x xs ih =>
    cases ty <;> simp only [binders,bind,Except.bind] at ok <;> try contradiction
    split at ok
    · contradiction
    · rename_i h
      split at ok
      · contradiction
      · cases ok
        exact congrArg (List.cons x) (ih h)

def argument : TermParam → Decode Argument
  | .simple name t => value name t
  | .abstractionNamed binder name (.arrow a b) =>
    return ⟨name,[⟨binder.getD "",← simple a⟩],← simple b⟩
  | .abstractionNamed binder name (.base category) =>
    return ⟨name,[⟨binder.getD "",.name category⟩],.name category⟩
  | .multiAbstractionNamed (x::xs) name t => do
    let (locals,body) ← binders (x::xs) t
    return ⟨name,locals,body⟩
  | _ => throw "a contextual field needs a domain and body sort"

def constructor (r : GrammarRule) : Decode Operation := do
  return ⟨r.label,← r.params.mapM argument,.name r.category⟩

def params (xs : Atom) : Decode (List Argument) := do
  (← list xs).mapM operationParam

/-- Turn the scoped sort expression into a dependent argument type.
The parameters will be bound by the initial fields of the telescope. -/
def schemeSort {xs : List String} : ParametricDecode.Scoped xs → Decode Term
  | .param x => return .name x.val
  | .con c args => return (← args.mapM schemeSort).foldl Term.app (.name c)
  | .arrow a b => return .arrow (← schemeSort a) (← schemeSort b)
  | .collection k a => return .app (.name (collTypeName k)) (← schemeSort a)
  | .multiBinder _ => throw "a variadic dependency needs its declared length"

/-- Check the object operands before adding the sort arguments. Two
distinct formal sorts cannot become an equality by specializing a call. -/
def observed (name : String) (op : Judgments.Observation) (vars : List String)
    (inputs outputs : List Argument) : Decode Header := do
  if op != .ordinary then
    let ([x],[y]) := (inputs,outputs) | throw "a computation needs one input and one output"
    if op == .equation && x.result != y.result then throw "an equation needs a common sort"
  let indices := vars.map fun x => Argument.mk x [] (.name "Type")
  return ⟨name,indices ++ inputs,outputs,op,none,false⟩

def header (raw : Atom) : Decode Header := do
  match ← node (← Judgments.Notation.signature raw) with
  | ("JTelescope",[name,xs]) => return ⟨← token name,← params xs,[],.ordinary,none,false⟩
  | ("JTelescopeOutputs",[name,xs,ys]) =>
    return ⟨← token name,← params xs,← params ys,.ordinary,none,false⟩
  | ("JInputsPoly",_) | ("JOutputsPoly",_) | ("JStepPoly",_) | ("JPathPoly",_) | ("JEquationPoly",_) =>
    let j ← ParametricDecode.judgment raw
    let fields := fun (args : List (Parametric.Field (ParametricDecode.Scoped j.names))) =>
      args.mapM fun a => return Argument.mk "" [] (← schemeSort a.body)
    observed j.body.form.label j.body.observation j.names
      (← fields j.body.form.inputs) (← fields j.body.form.outputs)
  | _ =>
    let j ← Judgments.Decode.declaration raw
    observed j.name j.observation [] (← j.inputs.mapM (ordinary "")) (← j.outputs.mapM (ordinary ""))

def rule (raw : Atom) : Decode Rule := do
  match ← node raw with
  | ("ITelescopeConclusion",[name,ctx,goal]) =>
    return ⟨← token name,← params ctx,[],← Judgments.Decode.call goal,none,[]⟩
  | ("ITelescopeConditional",[name,ctx,ps,goal]) =>
    return ⟨← token name,← params ctx,← (← list ps).mapM Judgments.Decode.premise,
      ← Judgments.Decode.call goal,none,[]⟩
  | _ =>
    let i ← Judgments.Decode.inference raw
    return ⟨i.name,← i.context.mapM (fun p => value p.1 p.2),i.premises,i.conclusion,none,[]⟩

inductive Section where
  | objects (b : Block)
  | judgments (js : List Header)
  | inferences (rs : List Rule)

def sectionOf (raw : Atom) : Decode Section := do
  match ← node raw with
  | ("BJudgments",[items]) => return .judgments (← (← list items).mapM header)
  | ("BInferences",[items]) => return .inferences (← (← Judgments.Notation.inferences items).mapM rule)
  | _ => return .objects (← (LbnfDecode.block raw).run' ("",0))

abbrev Library := List (String × Atom)

/-- Imported entries are followed as real applications of the requested
closed theory. An import cycle can only use up the finite list of files,
and is rejected. -/
def layers (library : Library) : Nat → ParametricAssembly.Entry Atom → Decode (List Section)
  | 0,_ => throw "cyclic dependency between theories"
  | n+1,entry => do
    let parts ← entry.layers.mapM fun block => do
      match block with
      | .own xs => xs.mapM sectionOf
      | .imported file name =>
        let some tree := library.lookup file | throw s!"missing dependency {file}"
        let src ← ParametricAssembly.decompose tree
        let selected := {src with spine := {src.spine with entry := some ([name],[])}}
        layers library n (← ParametricAssembly.plan selected)
    return parts.flatten

/-- A new vocabulary is introduced exactly at an object block.
Declarations in the same interval all share its lexical scope. -/
def locate (n : Nat) : List Section → List Section
  | [] => []
  | .objects b :: rest => .objects b :: locate (n+1) rest
  | .judgments js :: rest =>
    .judgments (js.map (fun h => {h with afterObjects := some n})) :: locate n rest
  | .inferences rs :: rest =>
    .inferences (rs.map (fun r => {r with afterObjects := some n})) :: locate n rest

def select (library : Library) (root : Atom) (name : Option String := none) :
    Decode (Path × List Section) := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let src ← ParametricAssembly.decompose root
  let chosen := match name with
    | none => src
    | some t => {src with spine := {src.spine with entry := some ([t],[])}}
  let plan ← ParametricAssembly.plan chosen
  return (plan.target,locate 0 (← layers library (library.length + 1) plan))

def headers : List Section → List Header
  | [] => []
  | .judgments xs :: rest => xs ++ headers rest
  | _ :: rest => headers rest

def inferences : List Section → List Rule
  | [] => []
  | .inferences xs :: rest => xs ++ inferences rest
  | _ :: rest => inferences rest

theorem headers_append (xs ys : List Section) :
    headers (xs ++ ys) = headers xs ++ headers ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [headers,ih]

theorem inferences_append (xs ys : List Section) :
    inferences (xs ++ ys) = inferences xs ++ inferences ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [inferences,ih]

end Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
