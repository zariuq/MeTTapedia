import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import Mettapedia.GSLT.Compilation.EvaluationLocalWordFrames
import Mettapedia.GSLT.Compilation.EvaluationNativeHistoryComparison
import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! Read the guarded table emitted by CeTTa, check the installed service and
produce ordered replay cases using the independent authored evaluator. -/
open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../examples/evaluation/PremiseValueRoots.module" as Guest

private def expectOk {α} : Except String α → IO α
  | .error msg => throw (IO.userError msg)
  | .ok x => pure x

mutual
private def ruleKey : Witness → Option Lean.Json
  | .rule i _ ps => do
    let children ← premiseKeys ps
    return Lean.Json.mkObj [("ordinal",Lean.toJson i),("children",Lean.toJson children)]
  | _ => none
private def premiseKeys : List Witness → Option (List Lean.Json)
  | [] => some []
  | .premiseStep child .. :: ps => return (← ruleKey child) :: (← premiseKeys ps)
  | _ => none
end

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

mutual
private def registers : Atom → Atom
  | .expression [.symbol "var",.grounded (.string x)] => .var ("name/" ++ x)
  | .expression [.symbol "var",.grounded (.int i)] => .var ("index/" ++ toString i)
  | .expression xs => .expression (registerList xs)
  | a => a
private def registerList : List Atom → List Atom
  | [] => []
  | a :: xs => registers a :: registerList xs
end

private def checkPrinted (packet : ClosedPremises.Wire.Packet) (program : String) : Except String Nat := do
  let ast ← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource program
  let directives := ast.filter fun a => match a with
    | .expression (.symbol key :: _) => key == "store" || key == "step"
    | _ => false
  let set := Atom.expression [.symbol "store",.symbol "set"]
  let every := Atom.expression [.symbol "step",.symbol "every"]
  unless directives.Perm [set,every] do throw "export changed the store or scheduler"
  let expected ← packet.service.mapM fun r => do
    let body ← LanguageDef.ModuleSource.LbnfDecode.items r.body
    return Compilation.EvaluationLocalWords.Frames.canonical (.expression (.symbol "rule" :: .symbol r.name :: registerList body))
  let actual := ast.filterMap fun a => match a with
    | .expression (.symbol "rule" :: .symbol n :: _) =>
      if n.startsWith "cek.raw." then some (Compilation.EvaluationLocalWords.Frames.canonical a) else none
    | _ => none
  unless actual.Perm expected do throw "printed read, absence or make clauses differ from the qualified service"
  return actual.length

private def serviceControls (p : Compilation.EvaluationLocalWords.Program) (text program : String) : IO Unit := do
  let packet ← expectOk (ClosedPremises.Wire.readText text)
  let printed ← expectOk (checkPrinted packet program)
  IO.println s!"read back {printed} service clauses from the executable Transform text"
  for (what,before,after_) in [("early read","(cek-raw-closed (ap \"Join\"","(cek-raw-ready (ap \"Join\""),
      ("different scheduler","(step every)","(step one)"),("missing join","(rule cek.raw.rule.7 ","(rule replaced ")] do
    let changed := program.replace before after_
    if changed == program || (checkPrinted packet changed).isOk then throw (IO.userError s!"failed to detect printed {what}")
  let checked := ClosedPremises.Installation.qualify p "Inspect" "Proofs"
  let installed ← expectOk (checked packet)
  let service := installed.service
  IO.println s!"qualified {service.program.arms.length} source rules, {service.links.length} guarded constructors and {service.physical.length} emitted service rules"
  let refuse := fun (what : String) (s : ClosedPremises.Wire.Packet) => do
    if (checked s).isOk then throw (IO.userError s!"accepted {what}")
    IO.println s!"  rejected {what}"
  refuse "missing close rule" {packet with service := packet.service.filter (fun r => r.name != "cek.raw.close")}
  refuse "missing shared-output join" {packet with service := packet.service.filter (fun r => r.name != "cek.raw.rule.7")}
  refuse "missing guarded constructor" {packet with guards := packet.guards.drop 1}
  refuse "duplicated physical rule" {packet with service := packet.service ++ packet.service.take 1}
  let omitRow := fun key => {packet with table := {packet.table with rows := packet.table.rows.filter (fun r => r.name != key)}}
  refuse "missing raw proof ordinal" (omitRow "CekGuest/1")
  refuse "missing unguarded competitor" (omitRow "Literal")
  refuse "missing guarded fallback" (omitRow "Join/cekClosedMiss")
  let change := fun key f => {packet with table := {packet.table with rows := packet.table.rows.map (fun r => if r.name == key then f r else r)}}
  refuse "raw guest proof uses a different result" (change "CekGuest/1" (fun r => {r with right := .apply "Leaf" []}))
  refuse "wrong child declaration context" (change "CekGuest/7" (fun r => {r with typeContext := []}))
  refuse "private step claims an opaque guest name" (change "CekGuest/0" (fun r => {r with «name» := "First"}))
  refuse "successful root loses its child premises" (change "Agree" (fun r => {r with premises := []}))
  refuse "fallback bypasses closure" (change "Join/cekClosedMiss" (fun r => {r with premises := []}))
  refuse "fallback discards its continuation" (change "Join/cekClosedMiss" (fun r => {r with right := r.left}))
  let changes := [
    ("single firing instead of every","closed-step-table set every","closed-step-table set one"),
    ("bag instead of set","closed-step-table set every","closed-step-table bag every"),
    ("absence tested before closure","(cek-raw-closed (ap \"Join\"","(cek-raw-ready (ap \"Join\""),
    ("sibling proofs use independent outputs","(cek-raw-answer (var \"z\") (var \"y\"))","(cek-raw-answer (var \"z\") (var \"zAnswer\"))"),
    ("positive result omits the hit marker","(cek-raw-hit (ap \"Leaf\" nil))","(cek-raw-ready (ap \"Leaf\" nil))")]
  for (what,before,after_) in changes do
    let changed := text.replace before after_
    if changed == text then throw (IO.userError s!"mutation did not change {what}")
    match ClosedPremises.Wire.readText changed with
    | .error _ => IO.println s!"  refused {what} in the packet reader"
    | .ok s => refuse what s

private def subjects : List Pattern := Id.run do
  let atom := fun h => Pattern.apply h []
  let one := fun h t => Pattern.apply h [t]
  let seeds := ["Leaf","OnlyL","OnlyR"].map atom ++ ["L","R"].map (fun h => one "Value" (atom h))
  let xs := seeds ++ seeds.map (one "Box") ++ [one "Box" (one "Box" (atom "Leaf"))]
  return xs.flatMap (fun x => xs.map (fun y => .apply "Join" [x,y])) ++
    xs.flatMap (fun x => ["Run","Nested","Pick"].map (fun h => one h x))

def main : List String → IO Unit
  | [file,emitted,dest] => do
    let p ← expectOk (Compilation.EvaluationLocalWords.compileLocal Guest.library Guest.document "Inspect" (some "Proofs"))
    serviceControls p (← IO.FS.readFile file) (← IO.FS.readFile emitted)
    let cases ← subjects.mapM fun t => do
      let result := Compilation.NativeRootFallback.Histories.sourceWith id p "Inspect" t 100
      unless result.status == .exhausted do throw (IO.userError s!"source budget exhausted on {repr t}")
      let answers ← result.answers.mapM fun (word,v) => do
        let some keys := word.mapM ruleKey | throw (IO.userError "unexpected source proof constructor")
        return Lean.Json.mkObj [("word",Lean.toJson keys),("value",Lean.toJson (toString (Compilation.EvaluationLocalWords.Payload.publicObject v)))]
      return Lean.Json.mkObj [("input",Lean.toJson (LanguageDef.ModuleSource.Printer.pattern [] t)),("answers",Lean.toJson answers)]
    IO.FS.writeFile dest (Lean.toJson cases).compress
    IO.println s!"{cases.length} closed source queries, with full nested proof keys"
  | _ => throw (IO.userError "expected the emitted packet, Transform program and a destination for source receipts")
