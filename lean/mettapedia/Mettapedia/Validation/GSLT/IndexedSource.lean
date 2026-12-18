module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRecursors
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceBoundaries

/-!
# Checking the selected indexed inventories

Read each declaration, rewrite, equation and guard at its ordinal.
At each rule issue the open instance in its own telescope. Replay
unconditional cases and check that conditional cases cannot return
without their children. Additional tests supply concrete children.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndexedOperations.Corpus (Backend)
open ModuleSource (ModuleData)

abbrev Result := Except String

def verifySites (p : Program) (k : Kind) : Result Unit := do
  for i in List.finRange (p.sites k).length do
    let r := (p.sites k).get i
    let row := r.written.name
    unless (p.written k)[i.val]? == some r.written do
      throw s!"{row} moved from ordinal {i.val}"
    let c : Citation p r.clause.frame.slots.length := ⟨k,i,ids⟩
    let Γ := c.frame.context
    let some t := request p Γ p.fuel c | throw s!"missing open instance at {row}"
    unless c.children.length == r.written.premises.length do throw s!"lost guard at {row}"
    unless check p Γ c.result (record t []) == c.children.isEmpty do
      throw s!"unexpected return without premises at {row}"
    if check p Γ c.result [.enter (.inl (.inl t)),.yield ()] then
      throw s!"omitted a typing guard at {row}"

def inventory (p : Program) (decls : List String) (steps laws : List String)
    (expected : List Backend := []) : Result Unit := do
  unless p.entry.registration.profiles.map Prod.fst == decls.map Lean.Name.mkSimple do
    throw s!"unexpected operations of {p.entry.owner}: {p.entry.operations.map (·.name)}"
  unless p.rewrites.map (·.written.name) == steps do
    throw s!"unexpected rewrites of {p.entry.owner}: {p.rewrites.map (·.written.name)}"
  unless p.equations.map (·.written.name) == laws do
    throw s!"unexpected equations of {p.entry.owner}: {p.equations.map (·.written.name)}"
  let actual := [Backend.append,.searchTree,.vectorTree].filter (fun b => (link p b).isSome)
  unless actual == expected do throw s!"unexpected registered components of {p.entry.owner}"
  verifySites p .step
  verifySites p .equation

variable {n : Nat}

def lit (s : String) : Expr n := .const (Lean.Name.mkSimple s)
def app (s : String) (xs : List (Expr n)) := applyTerms (lit s) xs

def chosen (p : Program) (Γ : Tower.Ctx n) (label : String) (xs : List (Expr n))
    (k : Kind := .step) : Result (Ticket p (n := n)) := do
  let [t] := named p Γ p.fuel k label xs | throw s!"missing unique citation of {label}"
  return t

def closed (p : Program) (label : String) (xs : List (Expr 0)) (k : Kind := .step) :=
  chosen p .nil label xs k

def run {p : Program} (Γ : Tower.Ctx n) (t : Ticket p (n := n)) (x y : Point n)
    (children : List (Query n × Record p (n := n)) := []) : Result Unit := do
  let log := record t children
  let some h := submit p Γ p.fuel t.citation.result log x y
    | throw s!"failed boundary replay at {t.citation.row.written.name}"
  unless fires p Γ x y h do throw "the proposed firing did not replay"

def noStep {p : Program} (Γ : Tower.Ctx n) (t : Ticket p (n := n)) (x y : Point n) :
    Result Unit := do
  if (submit p Γ p.fuel t.citation.result (record t []) x y).isSome then
    throw s!"unexpected boundary replay at {t.citation.row.written.name}"

def refuses (lib : Library) (m : ModuleData) : Result Unit := do
  let .error .requiresIndexedAdmission := select lib m none .staticInclusion
    | throw "the invalid block passed structural selection"
  if (prepare lib m).toOption.isSome then throw "an ill-scoped block produced a program"

def append (lib : Library) (m : ModuleData) : Result Unit := do
  let decls := ["Nat","Zero","Succ","Vec","Nil","Cons","Add","Append"]
  let steps := ["AddZero","AddSucc","AppendNil","AppendCons"]
  let typed ← prepareAt lib m "Typed"
  inventory typed decls steps [] [.append]
  let p ← prepare lib m
  inventory p decls steps ["LengthZero@4","LengthSucc@4"] [.append]
  let z : Expr 0 := lit "Zero"
  let nat : Expr 0 := lit "Nat"
  let empty := app "Nil" [nat]
  let t ← closed p "AppendNil" [nat,z,empty]
  let input := app "Append" [nat,z,z,empty,empty]
  run .nil t ⟨input,app "Vec" [nat,app "Add" [z,z]]⟩ ⟨empty,app "Vec" [nat,z]⟩
  let length ← closed p "LengthZero@4" [z] .equation
  unless check p .nil (.law ⟨app "Add" [z,z],nat⟩ ⟨z,nat⟩) (record length []) do
    throw "the index equation did not replay"
  if (named p .nil p.fuel .step "AppendNil" [nat,app "Succ" [z],empty]).isEmpty == false then
    throw "a vector of the wrong length filled the right operand"

def lists := ["List","lnil","lcons","MapList"]
def listSteps := ["MapListNil","MapListCons","ListHead","ListTail"]
def vectors := ["Nat","Zero","Succ","Vector","vnil","vcons","MapVector"]
def vectorSteps := ["MapVectorNil","MapVectorCons","VectorHead","VectorTail"]

def traversal (lib : Library) (m : ModuleData) : Result Unit := do
  inventory (← prepare lib m) lists listSteps []
  inventory (← prepareAt lib m "Vectors") vectors vectorSteps []
  let .error (.collision _) := select lib m (some (["Independent"],[])) .staticInclusion
    | throw "independent universes were silently identified"

end Mettapedia.Validation.GSLT.IndexedSource
