module

public import Mettapedia.GSLT.Compilation.Correctness.MemberJudgments
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardSource
public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Indexed proofs for every member of an authored collection

A movement and a dependent judgment family share one instance of a
point theory. Two distinct inferences justify A, one justifies B and
none justifies C. Every application of the enclosing inference uses a
fresh point and its local hypothesis. Proof order follows the chosen
presentation, including repeated positions of a bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedMembers

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards
open MemberPresentations (Visit)
open Mettapedia.Validation.GSLT.DependentJudgments (chosen literal allowance node)
open AuthoredSteps (atom steps)

def text := include_str "../../../../../metta/gslt/examples/IndexedMembers.module"

def citation (l : DependentJudgments.Language) (point reason : String) : Decode (CitationFor l) := do
  let mark ← chosen l "Mark" .nil [literal point]
  let proof ← chosen l reason .nil []
  let [_,child] := (DependentJudgments.activate l mark.citation).obligations.children
    | throw "the local hypothesis has no scope"
  let some hyp :=
    if h : 0 < child.assumptions.length then
      DependentJudgments.suggest l (allowance l.entry) (.hypothesis child.context child.assumptions ⟨0,h⟩)
    else none | throw "no typed local hypothesis"
  return ⟨⟨"marked",[atom point],[atom point]⟩,node l mark [proof,hyp]⟩

structure Names where
  point : String := "Point"
  first : String := "A"
  ticket : String := "Ticket"
  answer : String := "Answer"
  done : String := "Done"

/-- Each child receives its own value. Neither a missing proof nor an
extra proof is hidden by truncating the two inputs to a common length. -/
def invoke {l : DependentJudgments.Language} (names : Names) (d : AuthoredCompilation.Declaration)
    (position : Nat) (head : String) (k : CollType) (written observed : List Pattern)
    (cs : List (CitationFor l)) : Bool :=
  let v : Visit := ⟨.apply head [] .hole [],k,written,observed⟩
  let bs := [("xs",Pattern.collection k observed none)]
  let bind := fun c : CitationFor l => do
    let [x] := c.use.result | none
    return Member.mk c (bindParameter bs "x" x)
  match cs.mapM bind with
  | none => false
  | some children =>
    let record : RecordAt l := ⟨position,bs,[],children,[]⟩
    let sort := TypeExpr.base names.answer
    let j : ContextualReduction.Judgment := ⟨.empty,[],sort,sort⟩
    record.check (Caller.empty l) .empty v j (atom names.done) d (steps sort [position] d.installation) 0

/-- Re-express the selected application while retaining all declaration
blocks byte for byte. The expected indices are issued before the
corresponding bodies run. They need not be consecutive. -/
def variant (expr : String) (extra : String := "") : String :=
  text.replace "Theory Main() { Shared(Points()) }" (extra ++ " Theory Main() { " ++ expr ++ " }")

def examples : List (String × List Nat) :=
  let reordered :=
    "Theory Extra() { Types { Key; } } " ++
    "Theory J(x:Points,y:Extra) { Badges(x) \\/ Batches(x) } "
  [(variant "let p = Points() in (Badges(p) \\/ Batches(p))",[1,2,3,0]),
   (variant "let p = Points() in (Batches(p) \\/ Badges(p))",[1,2,3,0]),
   (variant "let p = Points() in Shared(p)",[1,3,4,2,0]),
   (variant "J(Points(),Extra())" reordered,[1,4,5,3,0]),
   (variant "Other(Extra(),Points())" (reordered ++
      "Theory Other(a:Extra,b:Points) { J(b,a) }"),[2,5,6,4,3,0])]

def edits : List (String × Names) :=
  let global := fun body => variant ("Shared(Points()) " ++ body)
  [(global "Exports { Point => Vertex; }",{point := "Vertex"}),
   (global "Exports { Point => Vertex; Answer => End; }",{point := "Vertex", answer := "End"}),
   (global "Exports { Ticket => Badge; }",{ticket := "Badge"}),
   (global "Replacements { A => Alpha. |- \"alpha\" : Point; }",{first := "Alpha"}),
   (global "Replacements { Done => Final. |- \"final\" : Answer; }",{done := "Final"})]

def independent : List String :=
  [variant "Shared(Points()) Types { Ticket; }",
   variant "Shared(Points()) Terms { Issue. |- \"new\" : Point; }",
   variant "Badges(Points()) \\/ Batches(Points())",
   variant "D() \\/ E()" "Theory D() { Badges(Points()) } Theory E() { Batches(Points()) }",
   variant "J(Points(),Points())"
     "Theory J(x:Points,y:Points) { Badges(x) \\/ Batches(y) }"]

def shared {files : ModuleGrammar.Files Atom} (r : Reading files) : Bool :=
  match r.layout.occurrences.map Prod.fst with
  | source :: left :: right :: _ =>
    left.parents == [source.id] && right.parents == [source.id]
  | _ => false

def checks (files : ModuleGrammar.Files Atom) (order : List Nat) (names : Names) : Decode (List (String × Bool)) := do
  let r ← read files
  let l := r.conditions
  let e := r.movement
  let submitted ← (AuthoredCompilation.Selection.source r.relations).tryAt e none
  let some d := AuthoredCompilation.admit submitted | throw "cannot install the movement"
  let first ← citation l names.first "First"
  let second ← citation l names.first "Second"
  let other ← citation l "B" "Other"
  let wrong ← citation l names.first "Other"
  let a := atom names.first
  let b := atom "B"
  let source := [a,b,a]
  let bag := invoke (l := l) names d 0 "Collect" .hashBag source
  let set := invoke (l := l) names d 1 "Distinguish" .hashSet source
  let vec := invoke (l := l) names d 2 "Visit" .vec source
  let alternatives := [first,second]
  let pairs := alternatives.flatMap fun p => alternatives.map fun q => [p,other,q]
  let wrap := fun x => Pattern.apply "Wrap" [.lambda (some x) (.bvar 0)]
  let u := wrap "u"
  let v := wrap "v"
  let w := atom "AA"
  let check := MemberPresentations.check
  return [
    ("original application order",r.layout.occurrences.map (·.1.id) == order),
    ("same theory arguments",shared r),
    ("resolved ordinary names",e.language.types == [names.point,names.answer,"Bag","Distinct","Tape"]),
    ("resolved indexed names",l.entry.symbols.map (·.label) ==
      [names.point,names.first,"B","C",names.ticket,"Issue"]),
    ("rule order",d.language.rewrites.map (·.name) == ["Each","Unique","Ordered"]),
    ("inference order",l.instructions.map (·.label) == ["First","Second","Other","Mark"]),
    ("wrong ticket index",!(verified (Caller.empty l) wrong)),
    ("bag proofs",pairs.length == 4 && pairs.all (bag source)),
    ("vector proofs",pairs.length == 4 && pairs.all (vec source)),
    ("set proofs",alternatives.all fun p => set [a,b] [p,other]),
    ("bag sorted",bag [a,a,b] [first,second,other]),
    ("bag omits occurrence",!bag [a,b] [first,other]),
    ("set counts duplicate",!set source [first,other,second]),
    ("set permuted",set [b,a] [other,second]),
    ("vector moved",!vec [a,a,b] [first,second,other]),
    ("missing member citation",!bag source [first,other]),
    ("extra member citation",!set [a,b] [first,other,second]),
    ("right pool, wrong citation order",!bag source [other,first,second]),
    ("wrong dependent proof",!vec source [first,other,wrong]),
    ("missing support",!invoke names d 1 "Distinguish" .hashSet [atom "C"] [atom "C"] [other]),
    ("empty carrier",invoke (l := l) names d 1 "Distinguish" .hashSet [] [] []),
    ("alphabetic order",check .hashSet [w,b,w] [w,b]),
    ("length order",check .hashSet [w,b,w] [b,w]),
    ("one binding class",check .hashSet [u,b,v] [v,b]),
    ("two binding occurrences",!check .hashSet [u,b,v] [u,b,v]),
    ("all bag occurrences",check .hashBag [u,b,v] [b,v,u]),
    ("no vector permutation",!check .vec [u,b,v] [b,v,u])]

def inspect (files : ModuleGrammar.Files Atom) (order : List Nat := [1,3,4,2,0])
    (names : Names := {}) : Decode Nat := do
  let tests ← checks files order names
  let errors := (tests.filter (!·.2)).map Prod.fst
  unless errors.isEmpty do throw s!"member proof disagreements {errors}"
  return tests.length

def chart : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "missing module grammar"
  let some trees := reader.packed ⟨[],text⟩ 8192 some | throw "incomplete member chart"
  if trees.isEmpty then throw "missing parse"
  return (← trees.mapM (inspect ·.2)).sum

end Mettapedia.Validation.GSLT.IndexedMembers
