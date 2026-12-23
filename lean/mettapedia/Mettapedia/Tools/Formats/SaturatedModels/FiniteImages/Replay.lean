import Mettapedia.Tools.Formats.SaturatedModels.FiniteImages.CertDecoder

open Lean Mettapedia.Tools.Formats.SaturatedModels.FiniteImages

private def loadJSON (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected unpacked replay directory")
  let root : System.FilePath := dir
  let mut count := 0
  for entry in ← (root / "discovered_certs").readDir do
    let proposal ← loadJSON entry.path
    let task ← loadJSON (root / "producer_inputs" / entry.fileName.replace "cert_" "task_")
    let _ ← IO.ofExcept (verifyForTask task proposal)
    let goals ← IO.ofExcept (getField task "goal_distinctions")
    let pair := (← IO.ofExcept goals.getArr?)[0]!
    let l := (← IO.ofExcept pair.getArr?)[0]!
    let fake := task.setObjVal! "goal_distinctions" (.arr #[.arr #[l, l]])
    if (verifyForTask fake proposal).isOk then throw (IO.userError "accepted changed question")
    let forged := proposal.setObjVal! "goal_distinctions" (.arr #[.arr #[l, l]])
    if (verifyForTask fake forged).isOk then throw (IO.userError "accepted reflexive disequality")
    count := count + 1
  if count == 0 then throw (IO.userError "empty input")
  IO.println s!"{count} accepted, {count} changed questions and {count} impossible goals refused"
