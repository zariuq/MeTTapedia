import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredMapKeys
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage

set_option autoImplicit false

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (hoSW)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep
open AuthoredPaper (Paper Command)
open KeyedCommandCuts (Written)

private structure Cell where
  id : Nat
  space : Nat
  atom : Term

private def asNat : Term → Except String Nat
  | .code word => if word < 0 then throw "negative occurrence or revision" else return word.toNat
  | _ => throw "expected an occurrence or revision"

private def readCell : Term → Except String Cell
  | .app "occ" [id, space, atom] => return ⟨← asNat id, ← asNat space, atom⟩
  | _ => throw "expected a placed atom"

private def readSource (paper : Paper) (name : String) (input : List Term) (reads : List Term) :
    Except String (List Term) := do
  let some (.admit raw) := paper.commands.find? (fun
      | .admit raw => raw.name == name
      | .step .. => false) | throw "no written command"
  let .app "read" [.app trigger fields] :: side := raw.prems | throw "expected one authored trigger"
  unless trigger == name do throw "the command does not cite its written trigger"
  let readPatterns ← side.flatMapM (fun
    | .app "read" atoms => .ok atoms
    | _ => throw "expected an entry read in this command")
  let (triggerFields, indexed) := RuleFileReader.resolveTermList [] {} fields
  let (keeps, indexed) := RuleFileReader.resolveTermList [] indexed readPatterns
  let (outputs, indexed) := RuleFileReader.resolveTermList [] indexed raw.concls
  let pattern := Term.app "premises" [.app "arguments" triggerFields, .app "keeps" keeps]
  let observed := Term.app "premises" [.app "arguments" input, .app "keeps" reads]
  let some bindings := AuthoredGrounding.constrain pattern observed [] | throw "the written entry does not match the capture"
  let some τ := AuthoredGrounding.checkedSolution ⟨.admit, raw.name, indexed.names, [], outputs⟩ bindings
    | throw "incomplete command bindings"
  unless (hoSW τ.val 0 pattern).beq observed do throw "the proposed bindings changed the entry"
  outputs.mapM fun out => do
    let some lowered := AuthoredMapKeys.lowerStoreAtom paper (hoSW τ.val 0 out)
      | throw "an output has no declared store key"
    return lowered

private def compare (paper : Paper) (forms : List Term) : Except String Unit := do
  let [.app "captured-cut" [atEntry], .app "entry" entryAtoms,
      .app "published-cut" [before, after], .app "command" [.app command [], .app "arguments" input],
      .app "reads" readIds, .app "proposal" [.app "arguments" proposal], .app "replaced" displacedIds,
      .app "made" madeAtoms, .app "exit" exitAtoms] := forms | throw "invalid command journal"
  let captured ← asNat atEntry
  let stamp ← asNat before
  let revision ← asNat after
  unless stamp < revision do throw "the reported commit did not advance the revision"
  let entry ← entryAtoms.mapM readCell
  let made ← madeAtoms.mapM readCell
  let afterCells ← exitAtoms.mapM readCell
  let reads ← readIds.mapM asNat
  let displaced ← displacedIds.mapM asNat
  let cited ← reads.mapM fun id => do
    let some cell := entry.find? (·.id == id) | throw "the read has no entry occurrence"
    return cell.atom
  let seen ← readSource paper command input cited
  unless Term.beqList seen proposal do throw "the proposed writes differ from the authored outputs"

  let beforeIds := entry.map Cell.id
  let newIds := made.map Cell.id
  unless (beforeIds ++ newIds).Nodup do throw "the commit reused an occurrence id"
  let fresh := ((beforeIds ++ newIds).foldr max 0) + 1
  let writes := proposal.zipIdx.map fun (atom, i) => (⟨fresh + i, 0, atom⟩ : Cell)
  let cells := entry ++ writes
  let label id := ((cells.find? (·.id == id)).map Cell.atom).getD (.app "()" [])
  let space id := ((cells.find? (·.id == id)).map Cell.space).getD 0
  let key id := AuthoredMapKeys.occurrenceKey paper (space id) (label id)
  let intent : Written Nat Term := ⟨[], reads, writes.map Cell.id, []⟩
  let live := beforeIds.toFinset
  let .ok _ := KeyedCommandCuts.check label key space (fun _ => some captured)
    (fun _ => some stamp) live [] intent | throw "the command cut has no authority for the occurrence firing"
  unless (KeyedCommandCuts.displaced key live intent) = displaced.toFinset ∧ displaced.Nodup do
    throw "the commit displaced a different live occurrence"
  let outputs := (KeyedCommandCuts.lastMakes key intent.makes).map fun id => (space id, label id)
  unless outputs == made.map (fun cell => (cell.space, cell.atom)) do
    throw "the physical makes differ from the resolved authored writes"
  let physical := (entry.filter fun cell => !displaced.contains cell.id) ++ made
  let summarize := List.map fun (cell : Cell) => (cell.id, cell.space, cell.atom)
  unless (summarize physical).Perm (summarize afterCells) do throw "the exit state is not the committed firing"

def main (args : List String) : IO Unit := do
  let [source, journal] := args | throw (IO.userError "expected the authored program and command journal")
  let installed ← IO.ofExcept (AuthoredPortCoverage.install (← IO.FS.readFile source))
  let .ok forms := TCalcSpec.Text.readFile (← IO.FS.readFile journal) | throw (IO.userError "invalid journal text")
  let packet : List Term ← IO.ofExcept (forms.mapM fun
    | .form value => .ok value
    | _ => .error "unexpected notation in command journal")
  IO.ofExcept (compare installed.val packet)
  let stale := packet.map fun
    | .app "captured-cut" [.code word] => .app "captured-cut" [.code (word - 1)]
    | other => other
  unless compare installed.val stale == .error "the command cut has no authority for the occurrence firing" do
    throw (IO.userError "an earlier capture did not fail its authority check")
  let some (Term.app "entry" entryAtoms) := packet[1]? | throw (IO.userError "missing entry cells")
  let some neighbour := entryAtoms.findSome? (fun
      | .app "occ" [id, .code 7, .app "slot" _] => some id
      | _ => none) | throw (IO.userError "missing the same key in the other space")
  let wrongSpace := packet.map fun
    | .app "replaced" _ => .app "replaced" [neighbour]
    | other => other
  unless compare installed.val wrongSpace == .error "the commit displaced a different live occurrence" do
    throw (IO.userError "the replacement checker did not detect the other space")
  IO.println "Checked the command's written bindings, same-cut reads, displaced occurrence, and physical makes."
