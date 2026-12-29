module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
public import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedArguments

/-!
# Term and judgment positions in an authored clause

The constructor reader supplies the telescope and the word order
independently. A printed variable binding a body has no separate
position in the constructed term. An omitted judgment position belongs
to the judgment reader, which also handles its explicit spelling.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TermParam TypeExpr Pattern)
open LbnfDecode (Decode node list token)
open Judgments.Notation (Form)

structure Slot where
  key : String
  sort : String
  bound : List (String × String) := []
  separator : Option Words := none
  deriving BEq, Repr

inductive Place where
  | text (s : String)
  | field (v : Slot)
  | binder (key : String)
  deriving BEq, Repr

structure Shape where
  head : String
  sort : String
  order : Words
  places : List Place
  deriving BEq, Repr

structure Signature where
  head : String
  inputs : Nat
  sorts : Words
  optional : List Bool
  forms : List Form
  deriving Repr

structure Sequence where
  left : Words
  right : Words
  cons : String
  nil : String
  sep : Words
  deriving Repr

/-- The closure of a priority declaration is shared by every chart
cell of the same theory, including local judgment spellings. -/
structure Priorities where
  tighter : List (String × String)
  level : List (String × String)
  fromLeft : List String
  fromRight : List String
  deriving Repr

def Priorities.ofDeclaration (d : PriorityOrder.Declaration String) : Priorities :=
  ⟨PriorityOrder.tighter d, PriorityOrder.levels d,
    PriorityOrder.repeating d .left, PriorityOrder.repeating d .right⟩

def Priorities.taker (p : Priorities) (x y : String) : Option PriorityOrder.Taker :=
  if (x,y) ∈ p.tighter then some .first
  else if (y,x) ∈ p.tighter then some .second
  else if x = y ∨ (x,y) ∈ p.level then
    if x ∈ p.fromLeft then some .first
    else if x ∈ p.fromRight then some .second else none
  else none

theorem Priorities.agree (d : PriorityOrder.Declaration String) (x y : String) :
    (ofDeclaration d).taker x y = PriorityOrder.taker d x y := by
  have pair : x = y ∨ (x,y) ∈ PriorityOrder.levels d ↔ PriorityOrder.Level d x y := by
    constructor
    · rintro (rfl | h)
      · exact .refl x
      · exact Relation.ReflTransGen.mono (fun _ _ => PriorityOrder.mem_together.mp) _ _
          (PriorityOrder.mem_closure.mp h).to_reflTransGen
    · intro h
      rcases Relation.ReflTransGen.cases_head h with e | ⟨z, first, -⟩
      · exact .inl e
      · exact .inr ((PriorityOrder.mem_levels_left first.mentioned.1).mpr h)
  simp only [ofDeclaration, taker, PriorityOrder.taker, pair,
    PriorityOrder.mem_tighter, PriorityOrder.mem_repeating]

structure Vocabulary where
  constructors : List Shape := []
  judgments : List Signature := []
  ranks : PriorityOrder.Declaration String := []
  sequences : List Sequence := []
  priorities : Option {p : Priorities // p = Priorities.ofDeclaration ranks} := none
  deriving Repr

def Vocabulary.taker (v : Vocabulary) (x y : String) :=
  match v.priorities with
  | some p => p.val.taker x y
  | none => PriorityOrder.taker v.ranks x y

theorem Vocabulary.taker_eq (v : Vocabulary) (x y : String) :
    v.taker x y = PriorityOrder.taker v.ranks x y := by
  unfold taker
  split
  · rename_i p _
    rw [p.property,Priorities.agree]
  · rfl

def slotSort : TypeExpr → String
  | .base c => c
  | .arrow _ b => slotSort b
  | .collection _ b => slotSort b
  | other => Printer.type other

def domains : TypeExpr → Words
  | .arrow a b => slotSort a :: domains b
  | _ => []

def slot : TermParam → Slot
  | .simple n ty => ⟨n,slotSort ty,[],none⟩
  | .abstractionNamed x n ty =>
    let ds := domains ty
    ⟨n,slotSort ty,ds.zipIdx.map (fun (t,i) => (if i == 0 then x.getD "" else "",t)),none⟩
  | .multiAbstractionNamed xs n ty =>
    ⟨n,slotSort ty,xs.zip (domains ty),none⟩

def shape (g : GrammarRule) : Decode Shape := do
  let fields := g.params.map slot
  let mut parts := []
  for piece in g.syntaxPattern do
    match piece with
    | .terminal s =>
      for word in ← scan s do parts := Place.text word :: parts
    | .nonTerminal n =>
      match fields.find? (·.key == n) with
      | some p => parts := .field p :: parts
      | none =>
        unless fields.any (fun f => f.bound.any (·.1 == n)) do throw s!"unbound syntax position {n}"
        parts := .binder n :: parts
    | .separator sep =>
      let Place.field p :: tail := parts | throw "separator without a collection"
      parts := .field {p with separator := some (← scan sep)} :: tail
    | _ => throw s!"unresolved syntax operator in {g.label}"
  return ⟨g.label,g.category,fields.map Slot.key,parts.reverse⟩

def signature (row : Atom) : Decode Signature := do
  let d ← Judgments.Handed.entry row
  let (_, _ :: args) ← node (← Judgments.Notation.signature row) | throw "expected a judgment"
  let fields := (← args.mapM list).flatten
  let sorts ← fields.mapM fun x => do
    Judgments.Handed.sortKey (← Judgments.Notation.argumentType x)
  return ⟨d.name,d.inputs.length,sorts,(d.inputs ++ d.outputs).map Option.isSome,d.forms⟩

def Signature.columns (j : Signature) (n : Nat) : Option Words := do
  if n == j.sorts.length then return j.sorts
  let ordinary := (j.sorts.zip j.optional).filterMap fun (s,omitField) => if omitField then none else some s
  guard (ordinary.length == n)
  return ordinary

def Signature.reading (j : Signature) (form : Form) : Decode Shape := do
  let some sorts := j.columns form.arity | throw s!"wrong number of arguments for {j.head}"
  let mut k := 0
  let mut parts := #[]
  for item in form.items do
    match item with
    | .place =>
      let some t := sorts[k]? | throw "missing sort of a judgment position"
      parts := parts.push (Place.field {key := toString k, sort := t})
      k := k+1
    | .word s =>
      for w in ← scan s do parts := parts.push (Place.text w)
  return ⟨j.head,"",(List.range k).map toString,parts.toList⟩

def register (v : Vocabulary) (row : Atom) : Decode Vocabulary := do
  let some (x,form) ← Judgments.Notation.declaration row | throw "expected a judgment spelling"
  let head ← token x
  unless v.judgments.any (·.head == head) do throw s!"no judgment {head}"
  let entries := v.judgments.map fun h =>
    if h.head == head then {h with forms := form :: h.forms} else h
  return {v with judgments := entries}

def sequence (v : Vocabulary) (args : List Atom) : Decode Sequence := do
  let word :: left :: cons :: nil :: rest := args | throw "expected a list declaration"
  unless (← token word) == "lists" do throw "expected lists"
  let c ← LbnfDecode.priorityName cons
  let z ← LbnfDecode.priorityName nil
  let some cons := v.constructors.find? (·.head == c) | throw s!"no list constructor {c}"
  let some nil := v.constructors.find? (·.head == z) | throw s!"no empty list constructor {z}"
  unless cons.order.length == 2 && nil.order.isEmpty do
    throw "the list operators have incompatible signatures"
  let (sep,right) ← match rest with
    | [last] => pure ([],last)
    | [delimiter,last] => pure (← scan (← token delimiter),last)
    | _ => throw "malformed list delimiters"
  return ⟨← scan (← token left),← scan (← token right),c,z,sep⟩

def extend (v : Vocabulary) (sectionData : Atom) : Decode Vocabulary := do
  match ← node sectionData with
  | ("BTerms",[terms]) =>
    let mut current := v
    for term in ← list terms do
      let (tag,args) ← node term
      if tag == "TLists" || tag == "TListsSep" then
        current := {current with sequences := (← sequence current args) :: current.sequences}
      else
        let r ← LbnfDecode.presentationRow term
        if let some g := r.rule? then
          current := {current with constructors := (← shape g) :: current.constructors}
        if let .priorities line := r then current := {current with ranks := line :: current.ranks, priorities := none}
    return current
  | ("BJudgments",[rows]) =>
    return {v with judgments := (← (← list rows).mapM signature) ++ v.judgments}
  | ("BInferences",[rows]) => (← list rows).foldlM register v
  | _ => return v

/-- Each constructor argument is paired with its declared key, so a
permutation in the notation does not permute the telescope. -/
def arguments (s : Shape) (xs : List (String × String)) :=
  s.order.mapM fun key => xs.lookup key

theorem argument_at {s : Shape} {xs : List (String × String)} {args}
    (ok : arguments s xs = some args) :
    List.Forall₂ (fun key arg => xs.lookup key = some arg) s.order args := by
  exact List.mapM_eq_some_iff_forall₂.mp ok

#print axioms argument_at
#print axioms Vocabulary.taker_eq
end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
