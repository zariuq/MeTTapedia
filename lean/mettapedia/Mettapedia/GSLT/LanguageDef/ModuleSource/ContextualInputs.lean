module

public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ModuleTelescope

/-! # Guided readings and selectors of an authored module -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- Keep the original declarations and their spans. Listing the
theory names and locating the last declaration need no elaboration
of a sibling's notation or binding checks. -/
def theoryRows (tree : Atom) : LbnfDecode.Decode (List Atom) := do
  match ← LbnfDecode.node tree with
  | ("MFile",[_,_,theories,_]) | ("MFileAttached",[_,_,theories,_,_,_]) =>
    LbnfDecode.list theories
  | _ => throw "missing theory list"

/-- Use the grammar's theory list. Text inside comments and literal
strings cannot introduce selectors. -/
def selectors (tree : Atom) : LbnfDecode.Decode (List (String × Nat)) := do
  (← theoryRows tree).mapM fun item => do
    match ← LbnfDecode.node item with
    | ("MClosed",[name,_]) => return (← LbnfDecode.token name,0)
    | ("MTheory",[name,params,_]) => return (← LbnfDecode.token name,(← LbnfDecode.list params).length)
    | _ => throw "malformed theory"

namespace Guided

open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCorrespondence ClassAwareParserPackCertificate
open ModuleGrammar

/-- Lists in the surface tree have lost the productions which cons their
members. Keep the remaining elements available without rebuilding a tree. -/
inductive Target
  | tree (raw : Atom)
  | tail (members : List Atom)

def children (a : Action) (wanted : Target) : Option (List Target) := do
  match a with
  | .pass => return [wanted]
  | .constructor _ name =>
    let .tree raw := wanted | none
    let (label,xs) ← (LbnfDecode.node raw).toOption
    guard (label = name)
    return xs.map Target.tree
  | _ =>
    let xs ← match wanted with
      | .tree raw => (LbnfDecode.list raw).toOption
      | .tail xs => some xs
    match a,xs with
    | .emptyList _,[] => return []
    | .singleton _,[x] => return [.tree x]
    | .cons _,x::ys => return [.tree x,.tail ys]
    | _,_ => none

abbrev Step := String → Nat → Target → Option (Nat × Certificate)

def fields (xs : Array Token) (next : Step) (i : Nat) :
    List PackItem → List Target → Option (Nat × ItemsCertificate)
  | [],[] => some (i,.nil i)
  | .terminal (.char c) :: rest,children => do
    guard ((← xs[i]?).code = c)
    let (k,tail) ← fields xs next (i+1) rest children
    return (k,.terminal (.char c) i (i+1) tail)
  | .nonterminal sort :: rest,x::children => do
    let (j,head) ← next sort i x
    let (k,tail) ← fields xs next j rest children
    return (k,.nonterminal sort i j head tail)
  | _,_ => none

abbrev Productions := Std.HashMap String (List (Nat × List PackItem × Action))

def table (r : Reader) : Productions := Id.run do
  let mut bySort : Productions := {}
  for (p,n) in r.plan.machine.structural.zipIdx.reverse do
    if let some action := r.grammar.action p.label then
      let row := (n,p.items,action)
      bySort := bySort.insert p.resultSort (row :: bySort.getD p.resultSort [])
  return bySort

def propose (lex : List CompiledLexicalProduction) (rows : Productions) (xs : Array Token) :
    Nat → Step
  | 0,_,_,_ => none
  | fuel+1,sort,i,wanted => do
    if let some (p,n) := lex.zipIdx.find? (fun row => row.1.resultSort == sort) then
      guard ((← xs[i]?).category = sort)
      return (i+1,.lexical n p.matcher i (i+1))
    (rows.getD sort []).findSome? fun (n,rhs,action) => do
      let args ← children action wanted
      let (k,branch) ← fields xs (propose lex rows xs fuel) i rhs args
      return (k,.structural n i k branch)

def issue (r : Reader) (t : Productions) (text : String) (raw : Atom) :
    LbnfDecode.Decode Certificate := do
  let some xs := r.scan text | throw "unrecognized source token"
  let lex := r.plan.machine.lexical
  let some (endPos,p) := propose lex.productions t xs.toArray (8 * xs.length + 64)
      lex.startSort 0 (.tree raw) | throw "could not reconstruct the named productions"
  unless endPos = xs.length do throw "unconsumed source tokens"
  return p

def agree (x y : Files Atom) :=
  let normalized := fun (z : Files Atom) =>
    (z.library.map fun p => (p.1,ModuleTelescope.syntaxData p.2),ModuleTelescope.syntaxData z.main)
  normalized x == normalized y

/-- The native tree suggests a derivation. Its terminals, productions,
order, and entire input are checked by the Lean grammar. This certifies
one selected reading. The exhaustive chart remains a separate check. -/
def check (r : Reader) (input : Files String) (raw : Files Atom) :
    LbnfDecode.Decode (Reader.Parse × Files Atom) := do
  let t := table r
  let imports ← (input.library.zip raw.library).mapM fun (a,b) => issue r t a.2 b.2
  let p : Reader.Parse := ⟨imports,← issue r t input.main raw.main⟩
  let some docs := r.fileTrees input p | throw "source failed grammar replay"
  unless agree raw docs do throw "different productions or tokens in the selected reading"
  return (p,docs)

theorem replayed (r : Reader) (input : Files String) (raw : Files Atom) {p docs}
    (ok : check r input raw = .ok (p,docs)) :
    r.fileTrees input p = some docs ∧ agree raw docs := by
  unfold check at ok
  obtain ⟨_,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨_,_,ok⟩ := SortReadback.bind_ok ok
  dsimp only at ok
  split at ok
  · rename_i parsed
    split at ok
    · rename_i same
      cases ok
      exact ⟨parsed,same⟩
    · contradiction
  · contradiction

theorem checked (r : Reader) (input : Files String) (raw : Files Atom) {p docs}
    (ok : check r input raw = .ok (p,docs)) :
    r.Parses input docs ∧ agree raw docs := by
  obtain ⟨seen,same⟩ := replayed r input raw ok
  exact And.intro ((r.fileTrees_iff ..).mp (Exists.intro p seen)) same

end Guided

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
