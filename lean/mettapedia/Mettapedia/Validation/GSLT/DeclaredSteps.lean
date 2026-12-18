module

public import Mettapedia.GSLT.Compilation.Correctness.Authoring
public import Mettapedia.Validation.GSLT.AuthoredSteps

/-!
# An exchanged response from a relation call

ReadBody consumes a relation tuple whose body is stored as
νy.νx.q. The result is νx.νy.q. A reply referring to the inner
binder must now refer to the outer one. The example uses the receipt
of the emitted program, with an independent check of the raw syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DeclaredSteps

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredCompilation ModuleGrammar
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open AuthoredSteps (atom steps)

def under (name : String) (p : Pattern) := Pattern.apply "Nu" [.lambda (some name) p]

def provider (index : Nat) : RelationEnv where
  tuples key _ :=
    if key = "pick" then [[atom "A",under "y" (under "x" (.bvar index))]] else []

def seed := Pattern.apply "Read" [atom "A"]
def result (index : Nat) := under "x" (under "y" (.bvar index))
def witness (index : Nat) := Witness.rule 1 [("s",atom "A")] [
  .base [("q",.bvar index),("s",atom "A")]]

def read (index : Nat) (input : Files String) (rounds : Nat) :=
  packedAt (provider index) Notation.source input .nominal Declaration.language
    (declarations infer) rounds

def judgment : ContextualReduction.Judgment where
  free := .empty
  ambient := []
  input := .base "T"
  output := .base "T"

def accepts (d : Declaration) (index expected : Nat) (occurrences : List Nat) : Bool :=
  replayAt (provider index) judgment seed (witness index) (result expected)
    d (steps judgment.input occurrences d.installation) 0

theorem accepted {index expected rounds : Nat} {input : Files String}
    {batch : List DeclaredImage} {t : DeclaredImage} (order : Nat → Bool)
    (parsed : read index input rounds = some batch) (member : t ∈ batch)
    (ok : accepts t.entry index expected [1]) :
    ScopedContexts.fires .presentation order t.program seed (witness index) (result expected) ∧
      StepValid (provider index) t.entry.language seed (witness index) (result expected) := by
  have issued : Compiled (provider index) Notation.source input .nominal infer t :=
    (packed_at _ _ _ _ _ _ parsed t).mp member
  have seen := checked_step (provider index) Notation.source input .nominal infer judgment
    seed (witness index) (result expected) t issued order ok
  exact ⟨seen.1,seen.2.1⟩

def checks (d : Declaration) (index : Nat) : Decode Unit := do
  let actual := 1-index
  let before := checkStep (provider index) d.source.language seed (witness index)
  unless before == some (result index) do
    throw s!"unexpected direct reading {repr before}"
  let after := checkStep (provider index) d.language seed (witness index)
  unless after == some (result actual) do
    throw s!"the installed declaration gave {repr after}"
  unless accepts d index actual [1] do throw "the typed receipt missed the exchange"
  if accepts d index index [1] then throw "the receipt retained a position instead of its binder"
  if accepts d index actual [2] then throw "the receipt accepted the neighboring source occurrence"

/-- Reuse one completed chart when observing both relation answers. -/
theorem shared_chart {R : Reader} {files : Files String} {rounds : Nat}
    {items : List (Reader.Parse × Entry)}
    (grammar : Notation.readGrammar Notation.source = some R)
    (parsed : R.entries rounds files .nominal = some items) (i : Nat) :
    read i files rounds =
      some (images (provider i) Declaration.language (declarations infer) items) := by
  simp [read,packedAt,grammar,parsed]

/-- Closed asks about the support of the captured function itself.
Applied supplies the forbidden name as the first argument and asks about the value of the written application. -/
def supports (d : Declaration) : Decode Unit := do
  let free := Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.ofList
    [("n",.base "T"),("m",.base "T")]
  let typed := {judgment with free}
  let n := Pattern.fvar "n"
  let m := Pattern.fvar "m"
  let closed := fun p => Pattern.apply "Close" [n,.lambda (some "x") p]
  let applied := fun p => Pattern.apply "Avoid" [n,m,.lambda (some "x") (.lambda (some "y") p)]
  for (i,key,source,ok) in [(5,"Closed",closed (.bvar 0),true),
      (5,"Closed",closed n,false),(5,"Closed",closed m,true),
      (6,"Applied",applied (.bvar 0),false),(6,"Applied",applied (.bvar 1),true),
      (6,"Applied",applied n,false),(6,"Applied",applied m,true)] do
    let some r := d.language.rewrites[i]? | throw s!"missing {key}"
    unless r.name == key do throw s!"expected {key}"
    let [args] := Inputs.schematic.matchLeft r source | throw s!"unexpected match for {key}"
    let run := fun premises => replayAt .empty typed source (.rule i args premises) (atom "Yes")
      d (steps judgment.input [i] d.installation) 0
    unless run [.base args] == ok && !run [] do throw s!"wrong guard in {key} {reprStr source}"

/-- Compare the independent syntax tree with every admitted parse.
The two tests use opposite choices of the relation answer. -/
def compare (independent : Entry) (input : Files String) (rounds : Nat) : Decode Nat := do
  let some reader := Notation.readGrammar Notation.source | throw "missing module grammar"
  let some entries := reader.entries rounds input .nominal | throw "incomplete packed chart"
  if entries.isEmpty then throw "missing application"
  for i in [0,1] do
    let compiled := images (provider i) Declaration.language (declarations infer) entries
    unless compiled.length == entries.length do throw "rejected declaration"
    for t in compiled do
      unless independent.language == t.entry.source.language &&
          independent.labelled == t.entry.source.labelled do throw "source readers disagree"
      unless t.program.image.rules.toArray.size == independent.language.rewrites.length &&
          t.program.laws.length == independent.language.equations.length do throw "changed declarations"
      checks t.entry i
      if i == 0 then supports t.entry
  return entries.length

/-- A receipt chooses the two endpoint sorts of a particular occurrence. -/
def occurrence (d : Declaration) (i : Nat) (a b : TypeExpr) :
    Option (ModuleReplay.Offer d.installation.receiver) := do
  let r := d.installation.receiver
  if valid : i < d.language.rewrites.length then
    let typed := FormationChoices.authored r d.source ⟨i,valid⟩ 0
    let choice ← typed.find? fun (s : r.Selection) =>
      s.result.formation.input == a && s.result.formation.output == b
    return ModuleReplay.record r choice
  else none

/-- An untyped occurrence of parallel congruence can always quote
this communication. A typed occurrence can use it exactly when the
two exposed members are processes. -/
def wrapped (d : Declaration) (comm : AuthoredSteps.Sample) (a b : TypeExpr)
    (allowed : Bool) : Decode Unit := do
  let x := Pattern.collection .hashBag [comm.argument] none
  let y := Pattern.collection .hashBag [comm.expected] none
  let some par := d.language.rewrites[1]? | throw "missing parallel congruence"
  let some initial := (Inputs.schematic.matchLeft par x).find? fun values =>
      Match.Bindings.lookup values "S" == some comm.argument
    | throw "no matching component"
  let returned := [("T",comm.expected)]
  let some final := Inputs.schematic.combine initial returned | throw "inconsistent reply"
  let proof := Witness.rule 1 initial [.premiseStep comm.proof comm.expected returned final]
  unless checkStep .empty d.language x proof == some y do throw "the untyped occurrence changed"
  let some top := occurrence d 1 a b | throw "the congruence lost its profile"
  let some child := occurrence d 0 (.base "Proc") (.base "Proc") | throw "missing communication"
  let kind := {judgment with input := a,output := b}
  let run := replayAt .empty kind x proof y d
  unless run [top,child] 0 == allowed do throw "the child was checked at the wrong sort"
  if run [child,top] 0 then throw "two distinct source positions were exchanged"

/-- With inferred process annotations either end of each rule can
use the process sort or its underlying bag. Without these annotations,
the unlabelled congruence also has a bag-of-names formation. -/
def profiles (e : Entry) (mode : Selection) (n : Nat) (includeNames : Bool) : Decode Nat := do
  let forms := declarations (proposalsAt (signatures [mode]) n) e
  let proc := TypeExpr.base "Proc"
  let names := TypeExpr.collection .hashBag (.base "Name")
  let sorts := [proc,TypeExpr.collection .hashBag proc]
  let pairs := sorts.product sorts
  let alternatives := if includeNames then (names,names) :: pairs else pairs
  let expected := pairs.flatMap fun p => alternatives.map (fun q => [p,q])
  let actual := forms.map fun d => d.installation.chosen.rules.map fun rule =>
    let f := rule.selection.result.formation
    (f.input,f.output)
  unless actual.length == expected.length && expected.all actual.contains do
    throw "the independent collection views were not all retained"
  let (_,step,_) :: _ ← AuthoredSteps.imported e | throw "missing communication"
  for d in forms do
    let broken := {d.submitted with choices := {d.submitted.choices with laws := []}}
    if (admit broken).isSome then throw "the defining equation was lost"
    let [first,second] := d.installation.chosen.rules | throw "the two source positions changed"
    let f := first.selection.result.formation
    let g := second.selection.result.formation
    let some item := occurrence d 0 f.input f.output | throw "the communication lost its endpoint sorts"
    let kind := {judgment with input := f.input,output := f.output}
    let run := replayAt .empty kind step.argument step.proof step.expected d
    unless run [item] 0 do throw "the typed communication was lost"
    if run [{item with position := d.language.rewrites.length}] 0 then
      throw "a nonexistent source occurrence was accepted"
    if f.input == proc && f.output == proc then wrapped d step g.input g.output (g.input != names)
  return forms.length

def carriers (e : Entry) : Decode (Nat × Nat) := do
  return (← profiles e (.application .inferred) 0 false,← profiles e (.source []) 1 true)

end Mettapedia.Validation.GSLT.DeclaredSteps

#print axioms Mettapedia.Validation.GSLT.DeclaredSteps.accepted
