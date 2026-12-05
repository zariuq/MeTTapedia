import Mettapedia.Logic.TierZero.DependencyPublication

/-! Compare the retained live CeTTa program with the finite occurrence and
per-space publication models on read, absence, and competing writes. -/
open Mettapedia.Logic.TierZero.TransactionalControl
open Resumable Resumable.DependencyPublication

private def ports : Finset Nat := {0,1}
private abbrev R := Row ports Bool
private def src : ↥ports := ⟨0, by decide⟩
private def dst : ↥ports := ⟨1, by decide⟩

private def order (s : Store R) : List (Nat × R) :=
  ((List.range ((s.image Prod.fst).sup id + 1)).flatMap fun n =>
    [(n,src,false),(n,src,true),(n,dst,false),(n,dst,true)]).filter (· ∈ s)

private def initial (mark : Bool) : World Nat Bool := fun i =>
  ⟨⟨i+1, 0, 0⟩, if i == 0 && mark then {(0,false),(1,true)} else {(0,false)}⟩

private def later (w : World Nat Bool) (intervention : Nat) : World Nat Bool :=
  if intervention == 0 then w else
    let i := if intervention == 4 then 0 else intervention - 1
    let out := if intervention == 4 then (w i).rows else insert (vacant (w i).rows true) (w i).rows
    Function.update w i (updateCell (w i) (some (.write out)))

private def plan (positive : Bool) : Plan R Unit :=
  let test := fun r : R => r == (src,true)
  .act (if positive then .read test else .absent test) fun _ =>
    .act (.make (dst,true)) fun _ => .yield ()

private def model (positive mark : Bool) (intervention : Nat) : List String := Id.run do
  let base := initial mark
  let run := advance order 10 (advance order 1 (start (plan positive) (project ports base)))
  let (status,next) := DependencyPublication.publish ports base (later base intervention) run
  let label := match status with
    | .paused _ => "paused"
    | .stale => "TCalc:Stale"
    | .exhausted => "TCalc:Exhausted"
    | .committed _ => "(TCalc:Committed won)"
  let counts := [0,1,2].flatMap fun i =>
    [false,true].map fun b => toString (((next i).rows.filter fun row => row.2 == b).card)
  return [s!"(result {label})","(counts " ++ String.intercalate " " counts ++ ")"]

private def source (positive marked : Bool) (intervention : Nat) : String := Id.run do
  let mut lines := ["!(import! &self (library lib_tcalc_control))"]
  for s in ["&input","&sink","&outside"] do
    lines := lines ++ [s!"!(bind! {s} (new-space))", s!"!(add-atom {s} seed)"]
  if marked then lines := lines ++ ["!(add-atom &input mark)"]
  let action := if positive then "read" else "absent"
  lines := lines ++ [s!"!(let $h (tcalc:prepare-work (&input &sink) (({action} &input mark) (make &sink mark)) won) (add-atom &self (held $h)))",
    "!(match &self (held $h) (case (tcalc:resume-work $h 1) (((TCalc:Paused $k) cut) ($r $r))))"]
  let edit := match intervention with
    | 1 => ["!(add-atom &input mark)"]
    | 2 => ["!(add-atom &sink mark)"]
    | 3 => ["!(add-atom &outside mark)"]
    | 4 => ["!(remove-atom &input seed)","!(add-atom &input seed)"]
    | _ => []
  let counts := ["&input","&sink","&outside"].flatMap fun s =>
    ["seed","mark"].map fun b => s!"(size-atom (collapse (match {s} {b} found)))"
  return String.intercalate "\n" (lines ++ edit ++
    ["!(result (match &self (held $h) (tcalc:resume-work $h 100000)))",
     "!(counts " ++ String.intercalate " " counts ++ ")"])

def main (args : List String) : IO Unit := do
  let [cetta] := args | throw (IO.userError "expected the CeTTa executable")
  let exe ← IO.FS.realPath cetta
  IO.FS.withTempDir fun dir => do
    let file := dir / "work.metta"
    for positive in [false,true] do
      for mark in [false,true] do
        for intervention in List.range 5 do
          IO.FS.writeFile file (source positive mark intervention)
          let result ← IO.Process.output {cmd := exe.toString, args := #["--lang","petta",file.toString]}
          let lines := result.stdout.splitOn "\n"
          let actual := lines.filter fun line => line.startsWith "(result " || line.startsWith "(counts "
          let expected := model positive mark intervention
          unless result.exitCode == 0 && lines.contains "cut" && actual == expected do
            throw (IO.userError s!"read={positive}, mark={mark}, change={intervention}: expected {expected}, observed {lines}; {result.stderr}")
    IO.println "20 interrupted live searches agree with Lean on publication, refusal and all six store multiplicities"
