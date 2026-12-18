module

public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSearch

/-!
# Finite type choices in the indexed movement example

The middle point is Tag(n) at the dependent type TagValue(n). A
correct finite table is enough to reconstruct every movement and
inference. The same term with a different context, a proposal from
another declaration or the wrong index cannot justify that reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentMovementChoices

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
  (Context Term propose replay)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes (Selection)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open DependentMovement (literal tag)

def scope : Context 1 := .snoc .nil (literal "Nat")
def index : Term 1 := .var 0
def middle : Term 1 := .app (literal "TagValue") index
def wrong : Term 1 := .app (literal "TagValue") (.app (literal "Succ") index)

def field (Γ : Context 1) (head : String) (type : Term 1) :
    Σ q : Advice.Question, Advice.Reply q :=
  ⟨⟨1,Γ,.app (literal head) index⟩,some type⟩

def hints (Γ : Context 1) (payload : Term 1) : Advice.Table :=
  [field Γ "Begin" (literal "Input"),field Γ "Alias" (literal "Input"),
    field Γ "Tag" payload,field Γ "Finish" (literal "Output"),
    field Γ "Blocked" (literal "Output")]

def tables (src : Selection) (answers : Advice.Table) (omitLabel : Option String := none) :
    Advice.Tables :=
  src.sites.filterMap fun site =>
    if some site.statement.name = omitLabel then none
    else some (site.origin,answers)

def works (t : Theory) := (propose t.entry (allowance t.entry) t.declarations).isSome

def guess (s : Selection) (answers : Advice.Table) (omitLabel : Option String := none) :=
  compile s (Advice.read (tables s answers omitLabel))

def inspect (files : Files Atom) : Decode Nat := do
  let src ← Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes.select
    files.library files.main (some "Main")
  let correct ← guess src (hints scope middle)
  unless works correct do throw "the actual dependent reading did not form"
  let checks ← DependentMovement.controls correct
  let changed ← guess src (hints scope wrong)
  let unrelated : Context 1 := .snoc .nil (literal "Input")
  let vacant := guess src []
  let borrowed := guess src (hints scope middle) (some "Enter")
  let extra := field scope "unused" wrong :: hints scope middle
  let expanded ← guess src extra
  let tests : List (String × Bool) := [
    ("empty table",!vacant.isOk),
    ("source position",!borrowed.isOk),
    ("context",!(guess src (hints unrelated middle)).isOk),
    ("unconsulted answer",works expanded),
    ("wrong index refused",refuted changed),
    ("wrong index has no proposal",!works changed),
    ("scoped table answer",Advice.answer (hints scope middle) scope (tag index) == some middle),
    ("context mismatch",(Advice.answer (hints scope middle) unrelated (tag index)).isNone)]
  let failures := (checks ++ tests).filter (!·.2)
  unless failures.isEmpty do throw s!"failed {failures.map Prod.fst}"
  return tests.length + checks.length

def stage (parser : Reader) (input : Files String) (p : Reader.Parse)
    (ts : Advice.Tables) : Option Consequences.Stage :=
  Consequences.Stage.verify parser input (some "Main") ts p fun t =>
    propose t.entry (allowance t.entry) t.declarations

def charts : Decode (Nat × Nat) := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let input : Files String := ⟨[],DependentMovement.text⟩
  let some choices := reader.packed input 4096 some | throw "incomplete chart"
  if choices.isEmpty then throw "missing syntax choices"
  let results ← choices.mapM fun (p,docs) => do
    let original ← DependentMovement.inspect docs
    let count ← inspect docs
    let src ← Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes.select
      docs.library docs.main (some "Main")
    let some A := stage reader input p (tables src (hints scope middle))
      | throw "the checked receiving stage was missing"
    unless A.theory.sites.length == 7 do throw "the stage lost a declaration"
    unless (stage reader input p (tables src (hints scope wrong))).isNone do
      throw "a receiving stage admitted a wrong fiber"
    unless (stage reader input p []).isNone do throw "a receiving stage guessed a missing type"
    return (original,count + 3)
  return ((results.map Prod.fst).sum,(results.map Prod.snd).sum)

end Mettapedia.Validation.GSLT.DependentMovementChoices
