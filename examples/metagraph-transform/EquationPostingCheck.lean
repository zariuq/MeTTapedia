import Mettapedia.Languages.MeTTa.SpaceTheory.IndexedEquationReplay
import Mettapedia.Languages.MeTTa.SpaceTheory.EquationOperandKeys

/-! Indexed and full equation selection on the same captured declarations.
Counts below measure matcher candidates, not elapsed time or instructions. -/
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SpaceTheory
open Mettapedia.Languages.MeTTa.HE (Bindings Space)
open Mettapedia.Util.StableCandidatePostings (probe)
namespace Checks
abbrev H := Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.EquationWork

def sym := Atom.symbol
def var_ := Atom.var
def call (s : String) (xs : List Atom) := Atom.expression (sym s :: xs)
def eqn (s : String) (xs : List Atom) (b : Atom) := call "=" [call s xs,b]
def atoms := [
  eqn "f" [sym "a"] (sym "first"),
  eqn "f" [var_ "x"] (var_ "x"),
  sym "other",
  eqn "f" [sym "b"] (sym "b-body"),
  eqn "f" [sym "a"] (sym "first"),
  eqn "g" [sym "a"] (sym "other-head"),
  eqn "f" [call "cons" [var_ "x",var_ "xs"]] (var_ "xs"),
  eqn "f" [call "pair" [var_ "x",var_ "x"]] (var_ "x"),
  eqn "f" [var_ "x",var_ "x"] (var_ "x"),
  eqn "f" [] (sym "nullary"),
  eqn "f" [call "callable" []] (sym "body")]
def queries := [[],[sym "a"],[sym "b"],[sym "c"],[var_ "caller"],
  [call "pair" [sym "a",sym "a"]],[call "pair" [sym "a",sym "b"]],[call "pair" []],
  [.expression []],[.expression [var_ "h",sym "a"]],[.grounded (.int 0)],
  [sym "a",sym "b"],[sym "a",sym "a"],[sym "a",sym "a",sym "a"]]

def expect (name : String) (b : Bool) : IO Unit := unless b do throw (IO.userError name)
def key (s : String) : Fin 64 := ⟨(hash s).toNat % 64,by omega⟩
def fields (w : H) := (w.position,w.left,w.right,w.pattern,w.body,w.bindings)

open Mettapedia.Languages.MeTTa.HE in
def runHE : IO Nat := do
  let mut count := 0
  for source in [atoms,atoms.reverse,[]] do
    let s : Space := ⟨source⟩
    for collide in [false,true] do
      let code := fun v : IndexedEquationFrontier.Shape =>
        if collide then (0 : Fin 64) else key (v.1 ++ toString v.2.1 ++ v.2.2)
      let t := IndexedEquationFrontier.compile code s
      for args in queries do
        for d in [0,1,3,4,5,16] do
          for name in ["f","missing"] do
            let q := call name args
            let opened := fun i v => s!"frame/{i}/{v}"
            let a := IndexedEquationFrontier.scanWith t opened q Bindings.empty d
            let b := CheckedEquationFrontier.scan (fun i => Spec.Type.RuntimeRefinement.renameTypeVars (opened i))
              s q Bindings.empty d
            expect "HE: frontier (including declines, physical ID, body, constraint record)" <|
              a.map (List.map fields) == b.map (List.map fields)
            count := count+1
  let s : Space := ⟨(List.range 64).map (fun i => eqn "f" [sym (toString i)] (var_ "out"))⟩
  let code := fun (x : IndexedEquationFrontier.Shape) => Fin.ofNat 64 (x.2.2.toNat?.getD 0)
  let t := IndexedEquationFrontier.compile code s
  for d in [3,4] do
    let n := (probe Prod.snd t.table (IndexedEquationFrontier.queryKey code (call "f" [sym "17"]) d)).length
    expect "HE budget gate" (n == (if d=3 then 64 else 1))
    IO.println s!"HE: 64 declarations, matcher depth {d}: {n} candidate(s)"
  let w := eqn "f" [var_ "x"] (var_ "x")
  let b := eqn "f" [sym "1"] (sym "b")
  let c := eqn "f" [sym "2"] (sym "c")
  for (decls,visited) in [([w,b,c],1),([b,c,w],3)] do
    let s : Space := ⟨decls⟩
    let q := call "f" [sym "17"]
    let plan := IndexedEquationFrontier.compile code s
    let shortlist := probe Prod.snd plan.table (IndexedEquationFrontier.queryKey code q 4)
    let one := CheckedEquationFrontier.scanRow (fun _ x => x) q Bindings.empty 4
    let full := Mettapedia.Util.StableCandidateWork.walk one (IndexedEquationFrontier.equations s)
    let idx := Mettapedia.Util.StableCandidateWork.walk one shortlist
    expect "retained wildcard decline and actual visited prefix" <|
      full.2.isNone && idx.2.isNone && full.1.length == visited && idx.1.length == 1
    IO.println s!"HE: three declarations, one retained decline: scan visited {visited}, index visited 1"
  return count

open Mettapedia.Languages.MeTTa.PeTTa in
def runPeTTa : IO Nat := do
  let mut count := 0
  for source in [atoms,atoms.reverse,[]] do
    for collide in [false,true] do
      let code : PeTTaFirstArgumentPostings.Shape → Fin 64 := fun k =>
        if collide then 0 else match k with
        | .symbol s => key s | .call h n => key (h ++ toString n)
      for name in ["f","g","missing"] do
        for log in [(fun _ _ => some PeTTaHeadReplayAdmission.HeadUse.data),
          (fun _ h => if h="callable" then some .goal else some .data),
          (fun _ _ => none)] do
          let t := PeTTaFirstArgumentPostings.compile code log source name
          for args in queries do
            let a := PeTTaFirstArgumentPostings.checked t args
            let b := PeTTaHeadReplayAdmission.checked log source name args
            expect "PeTTa: ordered control or decline" <|
              a.map ConfigurationEncoding.controlData == b.map ConfigurationEncoding.controlData
            let encodeHit := fun (h : PeTTaStoredApplication.Hit) =>
              (h.id,h.equation.head,h.equation.arguments,h.equation.body,h.bindings)
            if t.passive then
              expect "PeTTa: occurrence word and bindings" <|
                (PeTTaFirstArgumentPostings.selected t.encode t.entries args).map encodeHit ==
                  (PeTTaStoredApplication.hits source name args).map encodeHit
            else
              expect "declined heads do not build postings" t.entries.isEmpty
            count := count+1
  let code := fun (_ : PeTTaFirstArgumentPostings.Shape) => (0 : Fin 1)
  let t := PeTTaFirstArgumentPostings.compile code (fun _ _ => some .data) atoms "f"
  expect "identity of duplicate and wildcard" <|
    (PeTTaFirstArgumentPostings.selected t.encode t.entries [sym "a"]).map (·.id) == [0,1,4]
  return count

end Checks

def main : IO Unit := do
  let he ← Checks.runHE
  let pe ← Checks.runPeTTa
  IO.println s!"{he} HE and {pe} PeTTa scan/posting comparisons passed"

