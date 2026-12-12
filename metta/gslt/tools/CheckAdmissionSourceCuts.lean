import Mettapedia.Machines.VersionedValidation.ReadReceipts
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper

set_option autoImplicit false

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (hoSW)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Compilation.Hosting.EngineStep

private abbrev Stamp := Nat × Nat
private abbrev Read := ReadReceipts.Admission.Read String Stamp

private def asStamp : Term → Except String (Option Stamp)
  | .app "missing" [] => .ok none
  | .app "stamp" [.code binding, .code view] =>
    if binding < 0 || view < 0 then throw "a source stamp must be nonnegative" else
      return some (binding.toNat, view.toNat)
  | _ => throw "invalid source stamp"

private def asRead (paper : AuthoredPaper.Paper) : Term → Except String Read
  | .app "read" [.app name [], entry, live] => do
    unless (paper.stores.lookup name).isSome || (paper.hostIndex name).isSome do
      throw s!"unknown source {name}"
    return ⟨name, ← asStamp entry, ← asStamp live⟩
  | _ => throw "invalid read observation"

private structure Case where
  name : String
  outcome : String
  reads : List Read
  firing : Option Term := none

private def asCase (paper : AuthoredPaper.Paper) : Term → Except String Case
  | .app "cut" (.app name [] :: .app outcome [] :: parts) => do
    match parts with
    | firing@(.app "firing" _) :: reads =>
      return ⟨name, outcome, ← reads.mapM (asRead paper), some firing⟩
    | reads => return ⟨name, outcome, ← reads.mapM (asRead paper), none⟩
  | _ => throw "invalid publication cut"

private def verify (sample : Case) : Except String Unit := do
  unless (sample.reads.map (·.source)).Nodup do throw "a source has two first observations"
  let observed := ReadReceipts.Admission.verify sample.reads
  let expected : Except ReadAuthority.Failure Unit ← match sample.outcome with
    | "admitted" | "refused" | "exhausted" => .ok (.ok ())
    | "stale" => .ok (.error .stale)
    | "unavailable" => .ok (.error .unavailable)
    | _ => throw "invalid publication outcome"
  unless observed == expected do throw s!"source stamps do not justify {sample.name}'s outcome"

private def verifyProjection (paper : AuthoredPaper.Paper) (sample : Term) : Except String Unit := do
  let .app "firing" [.app label [], .app command [], .app "arguments" input,
      .app "projected" projected] := sample | throw "invalid retained firing"
  let some (.admit raw) := paper.commands.find? (fun
      | .admit raw => raw.name == label
      | .step .. => false) | throw "unknown rule in retained firing"
  let triggers := raw.prems.flatMap fun
    | .app "read" atoms => atoms.filterMap fun
      | .app head fields => if head == command then some fields else none
      | _ => none
    | _ => []
  let [writtenInput] := triggers | throw "no unique authored command"
  let visible := raw.concls.filter fun
    | .app head _ => paper.projected.contains head
    | _ => false
  let (fields, indexed) := RuleFileReader.resolveTermList [] {} writtenInput
  let (makes, indexed) := RuleFileReader.resolveTermList [] indexed visible
  let pattern := Term.app "arguments" fields
  let observed := Term.app "arguments" input
  let some bindings := AuthoredGrounding.constrain pattern observed [] | throw "command did not match"
  let some solution := AuthoredGrounding.checkedSolution ⟨.admit, label, indexed.names, [], makes⟩ bindings
    | throw "the projection needs a binding outside the command"
  unless (hoSW solution.val 0 pattern).beq observed do throw "the solution changed the command"
  unless Term.beqList (makes.map (hoSW solution.val 0)) projected do
    throw "the projected makes differ from the authored rule"

def main (args : List String) : IO Unit := do
  let [source, journal] := args | throw (IO.userError "expected the authored program and native publication cuts")
  let paper ← IO.ofExcept (AuthoredPaper.read (← IO.FS.readFile source))
  let .ok [.form (.app "publication-cuts" cuts)] := TCalcSpec.Text.readFile (← IO.FS.readFile journal)
    | throw (IO.userError "invalid publication journal")
  let cases ← IO.ofExcept (cuts.mapM (asCase paper))
  IO.ofExcept (cases.forM verify)
  let [sample] := cases.filter (·.firing.isSome) | throw (IO.userError "expected one retained firing")
  let some firing := sample.firing | throw (IO.userError "missing retained firing")
  unless sample.outcome == "admitted" do throw (IO.userError "the retained firing did not commit")
  IO.ofExcept (verifyProjection paper firing)
  let .app "firing" [label, command, input, .app "projected" [.app head [key, .code value]]] := firing
    | throw (IO.userError "the fixture should project one authored output")
  let omitted := Term.app "firing" [label, command, input, .app "projected" []]
  let changedOutput := Term.app "firing" [label, command, input, .app "projected" [.app head [key, .code (value + 1)]]]
  for other in [omitted, changedOutput] do
    unless verifyProjection paper other == .error "the projected makes differ from the authored rule" do
      throw (IO.userError "the projection checker accepted different authored output")
  let find (name : String) : IO Case := do
    let some sample := cases.find? (·.name == name) | throw (IO.userError s!"missing case {name}")
    return sample
  let stable ← find "stable"
  let unrelated ← find "unrelated"
  let memo ← find "memoized-premise"
  let destination ← find "write-only-destination"
  let lexical ← find "lexical-proof"
  let set ← find "set-provider"
  let changedSet ← find "changed-set-provider"
  let rebound ← find "provider-rebound"
  let staleMemoFill ← find "no-stale-memo-fill"
  let order := ["tickets", "published", "permissions", "backing", "late"]
  unless stable.reads.map (·.source) = order ∧ memo.reads.map (·.source) = order ∧ stable.reads = unrelated.reads do
    throw (IO.userError "the native route lost a source or observed an unrelated write")
  unless (destination.reads.map (·.source)) == ["tickets", "permissions", "backing", "late", "published"] do
    throw (IO.userError "write authority was not observed at the destination")
  unless lexical.outcome == "admitted" && !(lexical.reads.any (·.source == "backing")) do
    throw (IO.userError "the local assumption should supply a proof within its authored scope")
  unless set.reads.map (·.source) = ["set-of", "published"] ∧ changedSet.outcome = "stale" do
    throw (IO.userError "the collection provider lost its read authority")
  let some reboundSource := rebound.reads.find? (·.source == "backing")
    | throw (IO.userError "the rebound provider has no receipt")
  unless reboundSource.captured = some (1, 1) ∧ reboundSource.checked = some (2, 1) ∧ rebound.outcome = "stale" do
    throw (IO.userError "the receipt lost the provider binding revision")
  unless staleMemoFill.outcome == "stale" && staleMemoFill.reads.map (·.source) == ["revise-primary", "primary"] do
    throw (IO.userError "the stale memo attempt lost the changed source")
  let changed := {memo with outcome := "admitted"}
  if let .ok _ := verify changed then throw (IO.userError "a changed memo source licensed publication")
  let repeated := {stable with reads := stable.reads ++ stable.reads.take 1}
  if let .ok _ := verify repeated then throw (IO.userError "accepted two first observations of one source")
  IO.println s!"Checked {cases.length} publication cuts and the retained command projection."

#print axioms ReadReceipts.Admission.read_eq_at_publication
#print axioms ReadReceipts.Admission.licensed_run
