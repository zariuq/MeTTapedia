module

public import Mettapedia.GSLT.Compilation.Correctness.DependentJudgmentSources
public import Mettapedia.GSLT.Compilation.Correctness.DependentData

/-!
# Dependent judgment controls

The receiving checker reconstructs each child and all of its arguments.
A repeated hypothesis can therefore reuse its first checked proof. An
application of a section is checked in the fiber of the selected index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentJudgments

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay (Move)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (depth)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)

variable (L : Language) {n : Nat}

def allowance (e : Entry) := 1 + 4 * (e.registration.profiles.map fun p => depth p.2.type).sum

def literal (name : String) : Term n := .const (Lean.Name.mkSimple name)
def tag (n : Term 0) : Term 0 := .app (literal "Tag") n

def chosen (name : String) (Γ : Context n) (xs : List (Term n)) : Decode (Ticket L) := do
  let [t] := named L (allowance L.entry) name Γ [] xs
    | throw s!"no unique checked application of {name}"
  return t

def result (t : Ticket L) := (activate L t.citation).result

def leaf (t : Ticket L) : Record L := [.enter t,.test,.yield ()]

def node (t : Ticket L) (children : List (Ticket L)) : Record L :=
  .enter t :: .test :: children.flatMap (fun x =>
    .push (result L x) :: leaf L x ++ [.pop ()]) ++ [.yield ()]

def cite (t child : Ticket L) (n : Nat) : Record L :=
  let q := result L child
  let use : Record L := [.push q,.cite 0 q (),.pop ()]
  .enter t :: .test :: (List.replicate n use).flatten ++ [.yield ()]

def supplied (qs : List Check) := (propose L.entry (allowance L.entry) qs).isSome

def admitted := supplied L L.declarations

def report (body : String) (checks : List (String × Bool)) : Decode Nat := do
  let failures := (checks.filter (!·.2)).map Prod.fst
  unless failures.isEmpty do throw s!"{body} failed {String.intercalate ", " failures}"
  return checks.length

def arguments (q : Request L.judgments) : Option (List (Term 0)) := do
  if e : q.depth = 0 then return e ▸ forward q.goal.values
  none


def observed (q : Request L.judgments) (is : List Nat) : Option (List (Term 0)) := do
  let k := (L.judgments.get q.goal.index).count
  let slots ← is.mapM fun i => if h : i < k then some (⟨i,h⟩ : Fin k) else none
  if e : q.depth = 0 then return e ▸ observe L q slots
  none

def displaysAt (q : Request L.judgments) (xs : List (Term 0)) : Bool :=
  if depth : 0 = q.depth then
    let d := L.judgments.get q.goal.index
    match vector d.count (depth ▸ xs : List (Term q.depth)) with
    | none => false
    | some shown => (proposeConversion L.entry d.telescope q.context q.goal.values shown
        (allowance L.entry)).isSome
  else false

def applications (zeroName := "Zero") (natName := "Nat") : Decode Nat := do
  let zero := literal (n := 0) zeroName
  let one : Term 0 := .app (literal "Succ") zero
  let payload := tag one
  let proof := Tm.app (.app (literal "Cert") one) payload
  let wrong : Term 0 := .app (literal "OtherTag") one
  let make ← chosen L "Make" .nil [one]
  let copy ← chosen L "Copy" .nil [one,payload,proof]
  let plain ← chosen L "ApplySection" .nil [one,literal "Tag"]
  let sectionArg : Term 0 := .lam (.app (literal "Tag") (.var 0))
  let namedBody := expression L.entry (n := 0) (fun _ => none)
  let some grouped := namedBody (.multiLambda 1 ["i"] (.apply "Tag" [.fvar "i"]))
    | throw "the section did not bind its index"
  let applied ← chosen L "ApplySection" .nil [one,grouped]
  let rooted ← chosen L "Scoped" .nil []
  let localMake ← chosen L "Make" (.snoc .nil (literal natName)) [.var 0]
  let assumed ← chosen L "Assumed" .nil []
  let [child] := (activate L assumed.citation).obligations.children
    | throw "expected a single hypothetical child"
  let some assumedProof :=
    if h : 0 < child.assumptions.length then
      suggest L (allowance L.entry) (.hypothesis child.context child.assumptions ⟨0,h⟩)
    else none | throw "missing local proof"
  let some formation := propose L.entry (allowance L.entry) L.declarations
    | throw "the declaration proof was rejected"
  let first := (result L make,leaf L make)
  let some book := submit L formation [first] | throw "the first proof was rejected"
  let sectionResult := arguments L (result L plain)
  let copied := result L copy
  let expected := arguments L copied
  let form (n : String) (xs : List (Term 0)) := named L (allowance L.entry) n .nil [] xs
  report "dependent judgments" [
    ("declarations",admitted L),
    ("declaration order",expected == some [one,payload,proof]),
    ("backward mode",observed L copied [2,0] == some [proof,one]),
    ("duplicate selection",observed L copied [2,2] == some [proof,proof]),
    ("unknown position",(observed L copied [3]).isNone),
    ("shared proof",(submit L formation [first,(copied,cite L copy make 2)]).isSome),
    ("future citation",(submit L formation [(copied,cite L copy make 2),first]).isNone),
    ("apply section",review L #[] (result L plain) (leaf L plain)),
    ("lambda section",review L #[] (result L applied) (leaf L applied)),
    ("one grouped binder",grouped == sectionArg),
    ("named telescope", namedBody (.multiLambda 2 ["earlier","later"] (.fvar "earlier")) ==
      some (.lam (.lam (.var 1)))),
    ("lexical shadow",namedBody (.multiLambda 2 ["i","i"] (.fvar "i")) ==
      some (.lam (.lam (.var 0)))),
    ("anonymous shift",namedBody (.multiLambda 2 [] (.bvar 1)) == some (.lam (.lam (.var 1)))),
    ("incomplete label list",(namedBody (.multiLambda 2 ["i"] (.fvar "i"))).isNone),
    ("missing slot",(namedBody (.multiLambda 2 [] (.bvar 2))).isNone),
    ("lambda result",displaysAt L (result L applied) [one,sectionArg,payload]),
    ("section result",sectionResult == some [one,literal "Tag",payload]),
    ("wrong displayed result",!displaysAt L (result L applied) [one,sectionArg,wrong]),
    ("wrong section", (form "ApplySection" [one,.lam (tag zero |> rename wk)]).isEmpty),
    ("two premises",review L #[] copied (node L copy [make,make])),
    ("two references",review L book copied (cite L copy make 2)),
    ("missing reference",!review L book copied (cite L copy make 1)),
    ("missing proof",!review L #[] copied (cite L copy make 2)),
    ("wrong fiber",(form "Copy" [one,wrong,proof]).isEmpty),
    ("wrong index",(form "Copy" [zero,payload,proof]).isEmpty),
    ("fresh parameter",review L #[] (result L rooted) (node L rooted [localMake])),
    ("escaped parameter",!review L #[] (result L rooted) (node L rooted [make])),
    ("local hypothesis",review L #[] (result L assumed) (node L assumed [assumedProof])),
    ("escaped hypothesis",!review L #[] (result L rooted) (node L rooted [assumedProof]))]

def relocation : Decode Nat := do
  let before ← chosen L "Before" .nil []
  let [child] := (activate L before.citation).obligations.children
    | throw "before has no assumption"
  let some assumedProof :=
    if h : 0 < child.assumptions.length then
      suggest L (allowance L.entry) (.hypothesis child.context child.assumptions ⟨0,h⟩)
    else none | throw "before lost its local proof"
  let available ← chosen L "Available" .nil []
  let earlier := fun (name : String) => do
    let d ← L.judgments.find? (fun j => j.header.name == name)
    L.entry.atPosition d.header.afterObjects
  let some data := earlier "view" | throw "missing Data vocabulary"
  let some prelude := earlier "available" | throw "missing Prelude vocabulary"
  report "relocated names" [
    ("seven selected rules", L.instructions.length == 7),
    ("exported index",types data "Nat" == some (literal "Index")),
    ("exported family",types data "TagValue" == some (literal "Payload")),
    ("same spelling at a type",types prelude "Notice" == some (literal "Message")),
    ("same spelling at a term",globals prelude "Notice" == some (literal "Notice")),
    ("replaced constructor",globals data "Zero" == some (literal "Origin")),
    ("final index",types L.entry "Index" == some (literal "Index")),
    ("final family",types L.entry "Payload" == some (literal "Payload")),
    ("final constructor",globals L.entry "Origin" == some (literal "Origin")),
    ("stale index",(types L.entry "Nat").isNone),
    ("stale family",(types L.entry "TagValue").isNone),
    ("stale constructor",(globals L.entry "Zero").isNone),
    ("stale homonym",(ConstructorNames.lookup L.entry.view .family "Notice").isNone),
    ("live homonym",globals L.entry "Notice" == some (literal "Notice")),
    ("constructor in an ordinary rule",review L #[] (result L available) (leaf L available)),
    ("ordinary local hypothesis",review L #[] (result L before) (node L before [assumedProof]))]

def controls (tree : Atom) : Decode Nat := do
  let data ← read [] tree
  let wrong ← read [] tree (some "WrongIndex")
  let relocated ← read [] tree (some "Relocated")
  let n ← applications data
  let moved ← applications relocated "Origin" "Index"
  let names ← relocation relocated
  let extra ← report "source selection" [
    ("all source sites",data.instructions.map (·.label) ==
      ["Make","Copy","ApplySection","Scoped","Assumed"]),
    ("wrong inference reached",wrong.instructions.map (·.label) ==
      ["Make","Copy","ApplySection","Scoped","Assumed","Wrong"]),
    ("wrong inference rejected",!admitted wrong)]
  return n + moved + names + extra

end Mettapedia.Validation.GSLT.DependentJudgments
