module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSources
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# An indexed judgment justified by a heterogeneous path

An inference receives an arbitrary element of the fiber at n.
Under a local assumption it must convert an input, step to an
element of that fiber, and step to an output. A second theory
contains a declaration at a different index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentMovement

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
  (Entry Context Term Call)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)

def text := include_str "../../../../../metta/gslt/examples/IndexedRoutes.module"

def selected (files : Files Atom) (name : String) : Decode Theory :=
  read files.library files.main (some name) infer

def casesOf (files : Files Atom) : Decode (Theory × Theory) := do
  let T ← selected files "Main"
  let wrong ← selected files "Bad"
  unless (DependentJudgments.propose T.entry (allowance T.entry) T.declarations).isSome do
    throw "the dependent movement theory has no proposed formation"
  unless refuted wrong do throw "the off-index declaration was not refuted"
  return (T,wrong)

variable {n : Nat} (T : Theory)

def literal (name : String) : Term n := .const (Lean.Name.mkSimple name)
def tag (n : Term 1) : Term 1 := .app (literal "Tag") n

def chosen (name : String) (Γ : Context n) (hs : List (Call T.judgments n))
    (xs : List (Term n)) : Decode (Ticket T) := do
  let [t] := named T (allowance T.entry) name Γ hs xs
    | throw s!"no unique checked application of {name}"
  return t

def goal (t : Ticket T) := (activate T t.citation).result

def children (t : Ticket T) := (activate T t.citation).obligations.children

def sourceProof (t : Ticket T) (ps : Record T := []) : Record T :=
  .enter (.inl (.inl t)) :: .test :: ps ++ [.yield ()]

def call (q : Query T) (proof : Record T) : Record T :=
  .push q :: proof ++ [.pop ()]

def accepted (q : Query T) (proof : Record T) : Bool :=
  match DependentJudgments.propose T.entry (allowance T.entry) (T.declarations ++ q.requirements) with
  | none => false
  | some h => accept T q h proof

def controls : Decode (List (String × Bool)) := do
  let Γ : Context 1 := .snoc .nil (literal "Nat")
  let x : Term 1 := .var 0
  let next : Term 1 := .app (literal "Succ") x
  let some fact := DependentJudgments.readCall T.entry T.judgments
    (n := 1) (fun _ => none) ⟨"mark",[.bvar 0,.apply "Tag" [.bvar 0]]⟩
    | throw "no assumed mark"
  let hs := [fact]
  let some hyp := suggest T (allowance T.entry) (.assumption Γ hs ⟨0,by simp [hs]⟩)
    | throw "invalid local mark"
  let root ← chosen T "Go" .nil [] []
  let showAt ← chosen T "Display" Γ hs [x,tag x]
  let eqAt ← chosen T "Compare" Γ hs [x]
  let rep ← chosen T "Represent" Γ hs [x]
  let left ← chosen T "Enter" Γ hs [x]
  let right ← chosen T "Exit" Γ hs [x]
  let loop ← chosen T "Loop" Γ hs [x]
  let altered ← chosen T "Exit" Γ hs [next]
  let outside ← chosen T "Exit" Γ [] [x]
  let [visit,equality] := children T root | throw "wrong children of the outer rule"
  let [route] := children T showAt | throw "wrong path arity"
  let [reverse] := children T eqAt | throw "missing reverse equality"
  let [circular] := children T loop | throw "no cyclic premise"
  let input : Endpoint 1 := ⟨literal "Input",.app (literal "Begin") x⟩
  let middle : Endpoint 1 := ⟨.app (literal "TagValue") x,tag x⟩
  let finish : Endpoint 1 := ⟨literal "Output",.app (literal "Finish") x⟩
  let start : Query T := ⟨1,Γ,hs,.step input middle⟩
  let change := fun (i : Term 1) => Endpoint.mk (.app (literal "TagValue") i) (tag x)
  let wrong : Query T := ⟨1,Γ,hs,.step input (change next)⟩
  let badRefl : Query T := ⟨1,Γ,hs,.path (change next) (change next)⟩
  let goodRefl : Query T := ⟨1,Γ,hs,.path middle middle⟩
  let identity : Record T := [.enter (.inr []),.yield ()]
  let assumed := call T (goal T hyp) (sourceProof T hyp)
  let useEq := call T (goal T rep) (sourceProof T rep assumed)
  let opening := fun (flip : Bool) => PathConversion.Use.mk
    [(goal T rep,flip)] (goal T left) []
  let via (flip : Bool) : Record T :=
    .enter (.inl (.inr (opening flip,left))) :: useEq ++ .test :: assumed ++ [.yield ()]
  let seen (q : Query T) (t : Ticket T) (flip : Bool) : Record T :=
    .enter (.inr [q,goal T t]) :: call T q (via flip) ++
      call T (goal T t) (sourceProof T t) ++ [.yield ()]
  let proof := seen start right false
  let some back := suggest T (allowance T.entry)
    (.conversion Γ hs (literal "Input") (.app (literal "Alias") x) input.value [(goal T rep,true)])
    | throw "the declared input equation did not reverse"
  let compareProof := sourceProof T eqAt (call T reverse (sourceProof T back useEq))
  let top (p : Record T) :=
    sourceProof T root (call T visit (sourceProof T showAt (call T route p)) ++
      call T equality compareProof)
  let invalid := sourceProof T loop (call T circular
    [.enter (.inr [goal T loop]),.push (goal T loop),.yield (),.pop (),.yield ()])
  return [
    ("issuing application",T.source.sites.all (·.origin.instanceIndex == 2)),
    ("original clause owners",T.source.sites.all (·.origin.owner == "Routes")),
    ("source order",T.source.sites.map (·.statement.name) ==
      ["Represent","Enter","Exit","Loop","Display","Compare","Go"]),
    ("clause ordinals",T.source.sites.map (·.origin.position) == [0,0,1,2,0,1,2]),
    ("indexed intermediate",decide (goal T right = ⟨1,Γ,hs,.step middle finish⟩)),
    ("wrong assignment",(named T (allowance T.entry) "Display" Γ hs [x,tag next]).isEmpty),
    ("assumption",check T (goal T hyp) (sourceProof T hyp)),
    ("conditional equation",check T (goal T rep) (sourceProof T rep assumed)),
    ("missing assumption",!check T (goal T rep) (sourceProof T rep)),
    ("reverse equation",check T equality compareProof),
    ("transport",check T start (via false)),
    ("backwards transport",!check T start (via true)),
    ("typed path identity",accepted T goodRefl identity),
    ("wrong fiber at path identity",!accepted T badRefl identity),
    ("heterogeneous path",accepted T route proof),
    ("inference under a local hypothesis",accepted T (goal T root) (top proof)),
    ("invented middle",!check T route (seen start altered false)),
    ("type changed at the middle",!check T route (seen wrong right false)),
    ("dropped hypothesis",!check T route (seen start outside false)),
    ("wrong orientation at depth",!check T (goal T root) (top (seen start right true))),
    ("short path",!check T route [.enter (.inr [start]),.yield ()]),
    ("cyclic attempt",!check T (goal T loop) invalid)]

def inspect (files : Files Atom) : Decode Nat := do
  let (t,_) ← casesOf files
  let checks ← controls t
  let failed := checks.filter (!·.2)
  unless failed.isEmpty do throw s!"failed {failed.map Prod.fst}"
  return checks.length + 2

def verify : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no module grammar"
  let some docs := reader.packed ⟨[],text⟩ 4096 some | throw "incomplete packed chart"
  if docs.isEmpty then throw "no syntax reading"
  let counts ← docs.mapM (fun d => inspect d.2)
  return counts.sum

end Mettapedia.Validation.GSLT.DependentMovement
