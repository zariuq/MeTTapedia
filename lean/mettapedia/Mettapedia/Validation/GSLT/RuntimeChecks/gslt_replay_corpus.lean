import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
import Mettapedia.Tools.Formats.GSLT.SourceFiles
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.Validation.GSLT.JudgmentAnswers
import Mettapedia.Validation.GSLT.ReceiptFrontier
import Mettapedia.Validation.GSLT.MovementAnswers
import Mettapedia.Validation.GSLT.SharedProofTable

/-! Replay captured Transform outputs on their original source application.
Every input line receives its own status, including failed source readings.
A refusal of an open search does not certify a negative answer. -/

set_option autoImplicit false

open Mettapedia.Validation.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open IndCompiler.Contextual (Program)
open LbnfDecode (Decode)
open Mettapedia.Tools.Formats.GSLT.SourceFiles (sourceFiles readNotation)
open Lean (Json)

private def status (tag answer : String) : Atom → Decode Unit
  | .expression [.symbol op,.symbol verdict,.expression [.symbol "work",n]] => do
    unless op == tag && verdict == answer do throw s!"unexpected verdict {op} {verdict}"
    let _ ← MovementReceipt.natural n
  | _ => throw "malformed result status"

private def atom (s : String) : Decode Atom := do
  let [a] ← MovementReceipt.parse s | throw "expected a single form"
  return a

private def movement (p : Program) (tables : List Atom) (q w : Atom) : Decode Nat := do
  let checked ← ReceiptGraph.checkMovement p tables q w
  return checked.lines.length

private def proofBody : Atom → Decode (Atom × Atom)
  | .expression [.symbol "prove",a,s,m,t,w] =>
    return (.expression [.symbol "prove",a,s,m,t],w)
  | .expression [.symbol "under",hs,.expression [.symbol "prove",a,s,m,t,w]] =>
    return (.expression [.symbol "under",hs,.expression [.symbol "prove",a,s,m,t]],w)
  | _ => throw "expected a proof with its requested endpoints"

private def proofTag : Atom → String
  | .expression [.symbol "under",_,_] => "conditional-proof"
  | _ => "proof"

private def positive (p : Program) (tables : List Atom) (q : Atom) (trace : List Atom) :
    Decode (String × Nat) := do
  if SharedFirings.closed q then
    let [v] := trace | throw "wrong number of proof verdicts"
    status "proof" "checked" v
    let (_,n) ← SharedFirings.root p.root q
    return ("shared-firing",n)
  match q,trace with
  | .expression [.symbol "canonical",_,_],[answer,v] =>
    status "canonical" "checked" v
    MovementParameters.canonical p q answer
    return ("formation",1)
  | .expression [.symbol "prove",_,_,_,_],[proof,v]
  | .expression [.symbol "under",_,.expression [.symbol "prove",_,_,_,_]],[proof,v] =>
    status (proofTag q) "proved" v
    return ("movement",← movement p tables q proof)
  | .expression [.symbol "prove",_,_,_,_,_],[v]
  | .expression [.symbol "under",_,.expression [.symbol "prove",_,_,_,_,_]],[v] =>
    status (proofTag q) "checked" v
    let (goal,w) ← proofBody q
    return ("witness",← movement p tables goal w)
  | .expression (.symbol "read-sequent" :: _),_ =>
    let checked ← ReceiptGraph.shownSequent p q trace
    return ("sequent",checked.lines.length)
  | .expression (.symbol "read-judgment" :: _),_ =>
    let checked ← ReceiptGraph.replay p q trace
    return ("judgment-replay",checked.lines.length)
  | .expression (.symbol "derive" :: _),_ =>
    let results ← ReceiptGraph.derive p q trace
    if results.isEmpty then throw "no checked derivations"
    return ("derivation",(results.map (·.lines.length)).sum)
  | .expression (.symbol head :: _),_ => do
    let (_,body) := ReceiptFrontier.premise q
    let .expression (.symbol operation :: _) := body | throw s!"malformed {head} request"
    if ["outgoing","successors","derivations","reachable"].contains operation then
      let answers ← MovementAnswers.listed p tables q trace
      if answers.proofs.isEmpty then throw "an empty list still needs independent evidence"
      return (if answers.complete then "listing" else "prefix",
        (answers.proofs.map (·.lines.length)).sum)
    if ["check-proof","read-proof"].contains operation then
      let reply ← MovementAnswers.replay p tables q trace
      return ("submitted",reply.lines.length)
    throw s!"no checker for {operation}"
  | _,_ => throw "no checker for this observation"

/-- Reject a changed citation at the submitted endpoint. Running the
original check on its own first separates missing checker support from
a rejected mutation. A search failure is never a negative proof here. -/
private def checkAlteration (p : Program) (tables : List Atom) (reference q : Atom)
    (verdict : Atom) : Decode (String × Nat) := do
  match reference,q with
  | .expression (.symbol "read-judgment" :: _),.expression (.symbol "read-judgment" :: _) =>
    unless verdict == .expression [.symbol "judgment-proof",.symbol "invalid"] do
      throw "unexpected judgment replay result"
    let _ ← ReceiptGraph.recheck p reference
    if reference == q || (ReceiptGraph.recheck p q).isOk then throw "changed judgment accepted"
    return ("rejected-citation",0)
  | .expression [.symbol "canonical",_,_],
    .expression [.symbol "canonical",_,x] =>
    status "canonical" "refused" verdict
    if reference == q then throw "unchanged formation request"
    if (MovementParameters.canonical p q (.expression [.symbol "canonical-value",x])).isOk then
      throw "altered object still forms"
    return ("rejected-formation",0)
  | _,_ =>
    status (proofTag q) "invalid-witness" verdict
    let (goal,w) ← proofBody reference
    let (altered,w') ← proofBody q
    unless goal == altered && w != w' do throw "changed the question instead of the citation"
    let _ ← movement p tables goal w
    if (movement p tables goal w').isOk then throw "changed proof still accepted"
    return ("rejected-citation",0)

private def readEvent (p : Program) (tables : List Atom) (j : Json) (accepted : List (Nat × String × Atom)) : Decode (String × Nat) := do
  let q ← atom (← j.getObjValAs? String "question")
  let trace ← (← j.getObjValAs? (List String) "trace").mapM atom
  let kind ← j.getObjValAs? String "kind"
  if let [v@(.expression [.symbol op,.symbol "refused",_])] := trace then
    if op == proofTag q then
      status op "refused" v
      let edges ← (← j.getObjValAs? (List String) "outgoing").mapM atom
      let successors ← (← j.getObjValAs? (List String) "successors").mapM atom
      let f ← ReceiptFrontier.check p tables q edges successors
      return (if f.mismatch.isSome then "refuted-type" else "excluded",
              (f.rows.map fun a => a.issued.lines.length).sum)
  if kind == "missing-hypothesis" then
    let i ← j.getObjValAs? Nat "case"
    let some (_,_,.expression [.symbol "read-sequent",scope,proof]) :=
      accepted.find? fun r => r.1 == i && r.2.1 == "sequent"
      | throw "positive sequent has not checked"
    let .expression [.symbol "read-sequent",altered,submitted] := q
      | throw "expected a sequent"
    unless submitted == proof && altered != scope &&
        trace == [.expression [.symbol "sequent-proof",.symbol "invalid"]] do
      throw "the negative control changed something other than the context"
    if (ReceiptGraph.readSequent p q).isOk then throw "unsupported sequent accepted"
    return ("rejected-sequent",0)
  if kind == "wrong-citation" || kind == "wrong-sort" || kind == "wrong-hypothesis" then
    let i ← j.getObjValAs? Nat "case"
    let key := if kind == "wrong-citation" then "replay" else "question"
    let some (_,_,previous) := accepted.find? fun r => r.1 == i && r.2.1 == key
      | throw "positive control has not checked"
    let [v] := trace | throw "expected a single replay status"
    return ← checkAlteration p tables previous q v
  positive p tables q trace

private def report (i : Nat) (result : Decode (String × Nat)) : IO Unit := do
  let (kind,n,reason) := match result with
    | .ok (k,n) => (k,n,"")
    | .error msg => ("open",0,msg)
  IO.println (Json.mkObj [("entry",Lean.toJson i), ("result",Lean.toJson kind),
    ("lines",Lean.toJson n),("reason",Lean.toJson reason)]).compress
  (← IO.getStdout).flush

/-- Separate reusable declarations from the caller's table rows. In a
batch, two events may use different providers for the very same syntax. -/
private def providers (env : Atom) (j : Json) : Decode (List Atom × List Atom) := do
  let stage ← match env with
    | .symbol "relations" => pure []
    | .expression (.symbol "relations" :: rows) => pure rows
    | _ => throw "malformed provider list"
  let supplied ← MovementReceipt.parse (← j.getObjValAs? String "facts")
  let rows := stage ++ supplied
  let mode := (j.getObjValAs? String "profile").toOption.getD ""
  let internal := (mode.splitOn ",").filter fun part => part.startsWith "internal="
  let equational := internal == ["internal=equational"]
  let installed := rows.filter fun r => !MovementParameters.isTable r ||
    (equational && MovementParameters.installedProvider r)
  return (installed,rows.filter MovementParameters.isTable)

/-- Read the caller's question against the selected installation without
consulting a native verdict. An invalid source, a missing conclusion
and an error reading the packet itself are distinct from a refused proof. -/
private def judge (p : Program) (j : Json) : Decode (String × Nat) := do
  let q ← atom (← j.getObjValAs? String "question")
  let .expression [.symbol "read-judgment",.expression (.symbol "derivation" :: _),
        .expression [.symbol "conclusion",.expression (.symbol _ :: _)]] := q
    | throw "a receiving check requires a proof and a separate conclusion"
  match ReceiptGraph.recheck p q with
  | .ok answer => return ("verified",answer.lines.length)
  | .error msg => return ("refused " ++ msg,0)

private def batch (root : System.FilePath) (reader : ModuleGrammar.Reader)
    (independent : Bool) (request : Json) : IO Nat := do
  let file ← IO.ofExcept (request.getObjValAs? String "file")
  let name ← IO.ofExcept (request.getObjValAs? String "theory")
  let roots ← IO.ofExcept (request.getObjValAs? (List String) "library")
  let events ← IO.ofExcept (request.getObjValAs? (List Json) "events")
  let env ← IO.ofExcept (atom (← IO.ofExcept (request.getObjValAs? String "providers")))
  let notationText ← IO.ofExcept (request.getObjValAs? String "notation")
  let pick := if name.isEmpty then none else some name
  let load : List Atom → Decode Program ← try
    let (src,raw) ← sourceFiles root file (roots.map System.FilePath.mk)
    let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check reader src raw)
    let forms ← IO.ofExcept (readNotation notationText)
    pure fun rows =>
      let services := Atom.expression (.symbol "relations" :: rows)
      match forms with
      | none => (ContextualMovement.install reader src pick p services).map (·.program)
      | some spec => (IndexedApplications.install reader src pick p services spec).map (·.program)
  catch e => pure fun _ => .error e.toString
  -- Keep the original question only when the batch also supplies a
  -- deliberate alteration. Unrelated proofs can be released immediately.
  let mut controls : Std.HashSet Nat := {}
  for j in events do
    let tag ← IO.ofExcept (j.getObjValAs? String "kind")
    if ["wrong-citation","wrong-sort","wrong-hypothesis","missing-hypothesis"].contains tag then
      controls := controls.insert (← IO.ofExcept (j.getObjValAs? Nat "case"))
  let mut failed := 0
  let mut accepted : List ((List Atom × List Atom) × (Nat × String × Atom)) := []
  let mut installed : List (List Atom × Decode Program) := []
  for j in events do
    let i ← IO.ofExcept (j.getObjValAs? Nat "entry")
    let .ok scope := providers env j | do
      failed := failed+1
      report i (.error "malformed event providers")
      continue
    let (services,tables) := scope
    let loaded ← match installed.lookup services with
      | some result => pure result
      | none => do
        let result := load services
        installed := (services,result) :: installed
        pure result
    let result := match loaded with
      | .error msg => .error ("installation: " ++ msg)
      | .ok p => do
        MovementParameters.validateTables p tables
        let previous := accepted.filterMap fun (k,r) => if k == scope then some r else none
        if independent then
          unless tables.isEmpty do throw "unexpected caller tables in a closed judgment"
          judge p j
        else readEvent p tables j previous
    match result with
    | .error _ => failed := failed+1
    | .ok _ =>
      let id ← IO.ofExcept (j.getObjValAs? Nat "case")
      if !controls.contains id then
        report i result
        continue
      let kind ← IO.ofExcept (j.getObjValAs? String "kind")
      let q ← IO.ofExcept (atom (← IO.ofExcept (j.getObjValAs? String "question")))
      let submitted := match q,kind with
        | .expression [.symbol "under",hs,.expression (.symbol "prove" :: fields)],"question" =>
          match (j.getObjValAs? (List String) "trace").toOption.bind List.head? with
          | some w =>
            match atom w with
            | .ok proof => .expression [.symbol "under",hs,
                .expression (.symbol "prove" :: (fields ++ [proof]))]
            | _ => q
          | none => q
        | _,_ => q
      accepted := (scope,id,kind,submitted) :: accepted
    report i result
  return failed

def main (args : List String) : IO UInt32 := do
  let (file,independent) ← match args with
    | [file] => pure (file,false)
    | ["--judge",file] => pure (file,true)
    | _ => throw (IO.userError "usage: gsltReplayCorpus [--judge] REQUESTS.jsonl")
  let some base ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let root ← IO.FS.realPath base
  let some reader := ContextualLexer.reader | throw (IO.userError "invalid module grammar")
  IO.FS.withFile file .read fun requests => do
    let mut count := 0
    let mut failed := 0
    repeat
      let line ← requests.getLine
      if line.isEmpty then break
      count := count + 1
      failed := failed + (← batch root reader independent (← IO.ofExcept (Json.parse line)))
    if count == 0 then throw (IO.userError "empty input")
    return if failed == 0 then 0 else 1
