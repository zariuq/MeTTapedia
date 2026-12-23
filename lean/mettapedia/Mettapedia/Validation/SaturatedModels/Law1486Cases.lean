import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Cases

/-!
# Checking the cases of Law 1486

    law1486 list cover|plain N          the cases with N vertices
    law1486 cnf cover|plain N B…        one case in DIMACS format
    law1486 check cover|plain N B… FILE check a textual LRAT proof for one case
    law1486 all cover|plain N SOLVER DIR
                                        produce and check a proof for every case with N vertices

For `cover` the numbers `B…` are the block sizes, for `plain` there is one number, the number of squares.
The cases and formulas are those in the hypotheses of `eighteen_le_card` and `eleven_le_card`, and a proof
is accepted by `refutes`, which is correct by `unsat_of_refutes`. The solver is not trusted. `all` ends
with exit code 0 only if every case was accepted.
-/

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

namespace Mettapedia.Validation.SaturatedModels.Law1486Cases

/-- The cases with `n` vertices. -/
def cases (cover : Bool) (n : Nat) : List (List Nat) :=
  if cover then coverCases n else (List.range (n - 1)).map fun k => [k + 1]

theorem mem_cases_plain {n k : Nat} (h : 0 < k) (h' : k < n) : [k] ∈ cases false n :=
  List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel h]⟩

def blocksOf (cover : Bool) (bs : List Nat) : List Nat :=
  if cover then expand 0 bs else List.replicate (bs.headD 0) 0

def coverSize (cover : Bool) (bs : List Nat) : Nat := if cover then bs.length else 0

theorem cnf_cover (n : Nat) (bs : List Nat) :
    cnf n (blocksOf true bs) (coverSize true bs) = coverCnf n bs := rfl

theorem cnf_plain (n k : Nat) : cnf n (blocksOf false [k]) (coverSize false [k]) = plainCnf n k := rfl

def dimacs (F : Std.Sat.CNF Nat) : String := Id.run do
  let mut top := 0
  let mut out := ""
  for c in F.clauses do
    for l in c.literals do
      top := max top (l.1 + 1)
      out := out ++ (if l.2 then "" else "-") ++ toString (l.1 + 1) ++ " "
    out := out ++ "0\n"
  return s!"p cnf {top} {F.clauses.size}\n" ++ out

def show' (bs : List Nat) : String := " ".intercalate (bs.map toString)

def all (cover : Bool) (n : Nat) (solver dir : String) : IO UInt32 := do
  let cs := cases cover n
  let name := s!"{dir}/{if cover then "cover" else "plain"}-{n}"
  let mut ok := 0
  for bs in cs do
    let F := cnf n (blocksOf cover bs) (coverSize cover bs)
    IO.FS.writeFile (name ++ ".cnf") (dimacs F)
    let t0 ← IO.monoMsNow
    let r ← IO.Process.output { cmd := solver, args := #["-q", "--lrat", "--no-binary", name ++ ".cnf", name ++ ".lrat"] }
    let t1 ← IO.monoMsNow
    let proof ← IO.FS.readBinFile (name ++ ".lrat")
    let good := r.exitCode == 20 && refutes n (blocksOf cover bs) (coverSize cover bs) proof
    let t2 ← IO.monoMsNow
    if good then ok := ok + 1
    IO.println s!"{if cover then "cover" else "plain"} {n} [{show' bs}] clauses {F.clauses.size} solver {t1 - t0} ms proof {proof.size} bytes check {t2 - t1} ms {if good then "ACCEPTED" else "NOT ACCEPTED"}"
    (← IO.getStdout).flush
  IO.FS.removeFile (name ++ ".cnf")
  IO.FS.removeFile (name ++ ".lrat")
  IO.println s!"{if cover then "cover" else "plain"} {n}: {ok} of {cs.length} cases accepted"
  return if ok == cs.length then 0 else 1

end Mettapedia.Validation.SaturatedModels.Law1486Cases

open Mettapedia.Validation.SaturatedModels.Law1486Cases in
def main (args : List String) : IO UInt32 := do
  match args with
  | cmd :: kind :: n :: rest =>
    let cover := kind == "cover"
    unless cover || kind == "plain" do throw (IO.userError "cover or plain expected")
    let some n := n.toNat? | throw (IO.userError "number of vertices expected")
    match cmd, rest with
    | "list", [] =>
      for bs in cases cover n do IO.println (show' bs)
      return 0
    | "all", [solver, dir] => all cover n solver dir
    | "cnf", bs =>
      let bs := bs.filterMap String.toNat?
      IO.print (dimacs (cnf n (blocksOf cover bs) (coverSize cover bs)))
      return 0
    | "check", _ =>
      let some file := rest.getLast? | throw (IO.userError "proof file expected")
      let bs := rest.dropLast.filterMap String.toNat?
      let good := refutes n (blocksOf cover bs) (coverSize cover bs) (← IO.FS.readBinFile file)
      IO.println (if good then "ACCEPTED" else "NOT ACCEPTED")
      return if good then 0 else 1
    | _, _ => throw (IO.userError "list, cnf, check or all expected")
  | _ => throw (IO.userError "usage: law1486 list|cnf|check|all cover|plain N …")
