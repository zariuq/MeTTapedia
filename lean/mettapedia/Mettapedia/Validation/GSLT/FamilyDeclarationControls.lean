module

public import Mettapedia.Validation.GSLT.FamilyDeclarations
meta import Mettapedia.Validation.GSLT.FamilyDeclarations

/-!
# Controls for parametric declaration positions and native fields
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FamilyDeclarations.Controls

open Lean (Json)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open ParametricDecode (Family Rule Judgment heads)

def families : List Family :=
  [⟨.plain "Object",[]⟩,⟨.plain "Index",[]⟩,⟨.plain "Container",["A"]⟩]

abbrev H := heads families

def obj {xs : List String} : Ty H (Parameter xs) := .con "Object" [] rfl
def idx {xs : List String} : Ty H (Parameter xs) := .con "Index" [] rfl

def scope (reversed : Bool) : Scheme H Constructor :=
  let v : Ty H (Parameter ["A"]) := .param ⟨"A",by simp⟩
  let bs := [(some "new",v),(none,obj)]
  Scheme.mk ["A"] (by decide) ⟨"Wrap",[⟨"body",if reversed then bs.reverse else bs,v⟩],
    .con "Container" [v] rfl,[]⟩

def mode : Scheme H Judgment :=
  ⟨[],.nil,⟨⟨"accept",[⟨"x",[],obj⟩],[⟨"i",[],idx⟩]⟩,.step⟩⟩

def step : Scheme H Rule :=
  Scheme.mk [] .nil {
    label := "Read"
    context := [("x",obj)]
    hypotheses := [.call ⟨"licensed",[.fvar "x"]⟩]
    goal := .rewriting (.fvar "x") (.fvar "x") }

def exampleSource : ParametricAssembly.Export :=
  ⟨["Client"],⟨families,⟨[scope false],[mode],[step]⟩⟩⟩

def check : Except String Unit := do
  let c ← ParametricRelations.supply exampleSource.declarations
  let atSite := entry "family" exampleSource c
  let want ← Json.parse r#"["Wrap",["A"],[["body",[["new","$A"],[null,"Object"]],"$A"]],["Container","$A"]]"#
  unless atSite "operators" 0 == some want do throw "changed binder or type parameter"
  if atSite "operators" 0 == some (operator (scope true)) then throw "lost binder order"
  let observed ← Json.parse r#"["accept",[],"step",[["x",[],"Object"]],[["i",[],"Index"]],false]"#
  unless atSite "judgments" 0 == some observed do throw "changed declared mode"
  let external ← Json.parse r#"["licensed",[],"ordinary",[["argument:0",[],"Object"]],[],true]"#
  unless atSite "judgments" 1 == some external do throw "missing provider"
  unless (atSite "judgments" 2).isNone do throw "unexpected further provider"
  let [i] := List.finRange c.signature.rules.length | throw "wrong rule count"
  let [v] := ParametricVisits.atLevel c.families c.signature i 0 | throw "missing checked site"
  let _ ← v.replay
  unless atSite "rules" v.site.position.val == some (rule step) do throw "changed rule context"

#guard check.isOk

/-- Two negative calls use one local input signature. The positive call
still requires the external signature at the following position. -/
def checkDenials (name : String) : Except String Unit := do
  let demand := ParametricDecode.Hypothesis.call (S := Ty H (Parameter []))
    ⟨Judgments.Notation.denialName name,[.fvar "x"]⟩
  let requested := {step with body := {step.body with
    hypotheses := demand :: demand :: step.body.hypotheses}}
  let source : ParametricAssembly.Export :=
    ⟨["Client"],⟨families,⟨[scope false],[mode],[requested]⟩⟩⟩
  let c ← ParametricRelations.supply source.declarations
  let read := entry "family" source c "judgments"
  unless read 0 == some (judgment false mode) do throw "changed local judgment"
  let negative ← Json.parse r#"["not:accept",[],"ordinary",[["x",[],"Object"]],[],false]"#
  unless read 1 == some negative do throw "expected a local negative judgment"
  let provider ← Json.parse r#"["licensed",[],"ordinary",[["argument:0",[],"Object"]],[],true]"#
  unless read 2 == some provider && (read 3).isNone do throw "wrong provider boundary"

#guard (checkDenials "accept").isOk
#guard (checkDenials "missing").toOption.isNone

end Mettapedia.Validation.GSLT.FamilyDeclarations.Controls
