import Mettapedia.GSLT.Compilation.Correctness.LawTableRecovery
import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import Mettapedia.Validation.GSLT.DependentJudgments
import Mettapedia.Validation.GSLT.DeclarationRecord

/-!
# An authored result supplied by an inference

Read both input modules with the packed grammar. Check their proof
supplies independently, then report each chosen rule, its returned
value and the resulting term. The indirect module adds a premise.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ResultVariables

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax Match
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar ModuleGrammar.Notation
open SharedJudgments.Reading.ObjectProgram
open DependentJudgments (allowance chosen leaf node literal)

def checks (files : Files Atom) (via : Bool) : Decode (List String) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let caller := r.empty
  let give := DependentJudgments.propose l.entry (allowance l.entry)
  let some e := give caller.requirements | throw "no scope"
  let first ← chosen l "First" .nil []
  let second ← chosen l "Second" .nil []
  let a := Pattern.apply "A" []
  let b := Pattern.apply "B" []
  let (pred,variableName) := if via then ("offer","r") else ("value","w")
  let use (p : Pattern) := RelationReads.Use.mk pred [.fvar variableName] [p]
  let (left,right) ← if via then do
    let x ← chosen l "Return" .nil [literal "A"]
    let y ← chosen l "Return" .nil [literal "B"]
    pure (node l x [first],node l y [second])
  else pure (leaf l first,leaf l second)
  let one : r.Reply := ⟨use a,left⟩
  let two : r.Reply := ⟨use b,right⟩
  let some v := r.submit caller e [one,two] | throw "unverified claims"
  if (r.submit caller e [⟨use a,right⟩]).isSome then throw "crossed evidence"
  let host ← r.objects
  let obj : DependentJudgments.Term caller.depth := .const (Lean.Name.mkSimple "T")
  let some q := r.boundary caller obj obj | throw "no boundaries"
  let source := Pattern.apply "Next" [a]
  let some input := DependentJudgments.Objects.admitWith l.entry caller.context source obj give
    | throw "unformed request"
  let hints := input.advice obj (allowance l.entry)
  let domain : DependentJudgments.Objects.Domain := DependentJudgments.Objects.ordinary l.entry
  let signal : DependentJudgments.Term caller.depth := .const (Lean.Name.mkSimple "Signal")
  let some bound := r.boundary caller signal signal | throw "no signal boundary"
  let on := Pattern.apply "On" []
  let off := Pattern.apply "Off" []
  let some formed := DependentJudgments.Objects.admitWith l.entry caller.context on signal give
    | throw "unformed signal"
  let some ended := DependentJudgments.Objects.admitWith l.entry caller.context off signal give
    | throw "unformed result"
  let advice := formed.advice signal (allowance l.entry)
  let B := ResolvedEquations.level r.entry.literals host.reading 0
  let some i := (List.finRange B.language.equations.length).head? | throw "no equation"
  let check (supply : r.Supply caller) (val : Pattern) :=
    let endMap : Bindings := [(variableName,val)]
    let reply : TypedConversion.Query := ⟨use val,[val],endMap,[val]⟩
    let children : List (TypedConversion.Tree B.rules.Site) := [.query reply endMap]
    let receipt := ResolvedEquations.Use.Receipt.rule [] endMap
    let provider := supply.provider .empty
    let inspect := DependentJudgments.Objects.inspect l.entry caller.context domain host.signature advice
    let convert := TypedConversion.conditional provider B.language [on,off]
    let test := TypedConversion.Law.replay (B.visit i) .forward .all bound.context.reverse on off
      receipt provider B.rules children inspect convert
    if ok : test.run 0 then
      if cat : (ResolvedEquations.Use.endpoint (B.visit i)).toOption = some bound.input then
        let hit := test.sound 0 ok
        let event : Law.PortEvent host bound B i .forward .empty domain on off receipt children :=
          ⟨⟨supply,formed,ended,cat,TypedConversion.Law.projects _ _ _ _ _ _ _ _ _ _ _ _
            (fun _ => rfl) hit⟩,hit⟩
        let D := B.duplicate i
        let moved (f : B.Reindex D) (expected : Nat) :=
          let dst := Law.carry f event
          let code := dst.val.supply.provider .empty
          (f.law i).val == expected &&
            (TypedConversion.Law.replay (D.visit (f.law i)) .forward .all bound.context.reverse
              on off receipt code D.rules (TypedConversion.Tree.relabelList f.rule children)
              inspect (TypedConversion.conditional code D.language [on,off])).run 0
        moved (ResolvedEquations.Tables.shift i) (i.val + 1) &&
          moved (ResolvedEquations.Tables.front i) 0
      else false
    else false
  let some only := r.submit caller e [one] | throw "missing first supply"
  if !(check v a && check v b && check only a && !(check only b)) then
    throw s!"unexpected equation receipts {check v a} {check v b} {check only a} {check only b}"
  let results := host.moves q .empty domain v hints input give 1
  results.mapM fun event => do
    let .rule i _ [.base bs] := event.proof | throw "expected a rule with one predicate answer"
    let some val := bs.lookup variableName | throw "missing result binding"
    let some rule := host.signature.rewrites[i]? | throw "unknown rule position"
    return "[" ++ String.intercalate "," [jsonStrSyntax rule.name,
      DeclarationRecord.term val,DeclarationRecord.term event.target] ++ "]"

def run (text : String) (via : Bool) : Decode (List String) := do
  let some R := moduleReader | throw "no reader"
  let some [(_,atoms)] := R.packed ⟨[],text⟩ 1024 some | throw "ambiguous or missing document"
  checks atoms via

end Mettapedia.Validation.GSLT.ResultVariables

open Mettapedia.Validation.GSLT.ResultVariables

def main (args : List String) : IO Unit := do
  let [direct, indirect] := args | throw (IO.userError "expected the direct and indirect modules")
  for (file,via) in [(direct,false),(indirect,true)] do
    let source ← IO.FS.readFile file
    match run source via with
    | .error msg => throw (IO.userError msg)
    | .ok xs => IO.println ("[" ++ String.intercalate "," xs ++ "]")
