import Mettapedia.Validation.GSLT.ModalDifferentialStages
import Mettapedia.Validation.GSLT.IndFiringDescentControls

/-!
Run from the Lean package with CETTA_ROOT set to the checkout supplying
the source, parser and guest library. CETTA_BIN selects the binary.
STAGE_INPUT additionally enables the dependent-collection growth test.
-/

set_option autoImplicit false

namespace CheckModalReceipts

open Mettapedia.Validation.GSLT ModalDifferential
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core (Formula)
open CheckJudgmentSources (runCeTTa readTree)

def quoteString (s : String) := (Lean.toJson s).compress

mutual
def display : Atom → Decode String
  | .symbol s => return s
  | .grounded (.string s) => return quoteString s
  | .grounded (.int i) => return toString i
  | .expression xs => do
    let body ← displayArgs xs
    return "(" ++ String.intercalate " " body ++ ")"
  | _ => throw "unexpected atom in a modal request"
termination_by structural a => a

def displayArgs : List Atom → Decode (List String)
  | [] => return []
  | a :: xs => return (← display a) :: (← displayArgs xs)
termination_by structural xs => xs
end

structure Probe where
  name : String
  query : Request
  check : Bool → Atom → Decode Unit

def Probe.command (p : Probe) (proof : Option String) : IO String := do
  let endpoint ← IO.ofExcept (display p.query.endpoint)
  let formula ← IO.ofExcept (display p.query.formula)
  let args := "declared " ++ endpoint ++ " " ++ formula
  match proof with
  | none => return "!(gslt:observe-transform-modal " ++ args ++ " LNil 10000)"
  | some raw => return "!(gslt:check-transform-modal " ++ args ++ " " ++ raw ++ " LNil 20000)"

def batch (root : System.FilePath) (library : String) (commands : List String) : IO (List String) := do
  let code := "!(import! &self " ++ quoteString ("lib/" ++ library ++ ".metta") ++ ")\n" ++
    String.intercalate "\n" commands
  let "true" :: lines := (← runCeTTa root #["-e",code]).trimAscii.toString.splitOn "\n"
    | throw (IO.userError s!"could not load {library}")
  unless lines.length = commands.length do throw (IO.userError "unexpected number of native results")
  return lines

def Probe.read (p : Probe) (raw : String) : Decode Bool := do
  let [row] ← MovementReceipt.parse raw | throw "expected one signed answer"
  let (sign,proof) ← p.query.answer row
  p.check sign proof
  return sign

/-- A fresh native replay uses the receiver's request and a different
allowance. Independently decode the very same branch in Lean. -/
def compare (root : System.FilePath) (rows : List (Probe × String)) (accept : Bool) : IO Unit := do
  let commands ← rows.mapM fun (probe,raw) => probe.command (some raw)
  let results ← batch root "tcalc_gslt_modal" commands
  for (p,raw) in rows, answer in results do
    match p.read raw with
    | .error msg =>
      if accept then throw (IO.userError s!"{p.name} failed Lean replay with {msg}")
      unless answer.startsWith "(gslt:refused " do throw (IO.userError s!"{p.name} expected native refusal")
    | .ok sign =>
      unless accept do throw (IO.userError s!"{p.name} accepted malformed evidence in Lean")
      let word := if sign then "yes" else "no"
      unless answer == s!"(modal-checked {word})" do
        throw (IO.userError s!"{p.name} failed independent native replay")

def ask (root : System.FilePath) (queries : List Probe) : IO (List (Probe × String)) := do
  let commands ← queries.mapM (·.command none)
  let results ← batch root "tcalc_gslt_modal" commands
  let rows := queries.zip results
  compare root rows true
  return rows

def queries : List (String × String × Formula Pattern) :=
  let isAnswer := Formula.atom (constant "Answer")
  let loop := Formula.possibility (.atom (constant "Spin"))
  [("cover","Start",.outgoingUniversal .top),
   ("nested all","Start",.outgoingUniversal (.disj isAnswer loop)),
   ("nested counterexample","Start",.outgoingUniversal (.conj isAnswer (.neg loop))),
   ("nested witness","Start",.possibility (.conj isAnswer (.neg loop))),
   ("nested absence","Start",.possibility (.conj isAnswer loop)),
   ("terminal","Other",.conj (.outgoingUniversal .bottom) (.neg (.possibility .top))),
   ("forced","Finish",.conj (.possibility .top) (.outgoingUniversal isAnswer))]

/-- Rebuild the same header with a changed order or number of rows. -/
def coverRows (raw : String) : Decode (String × String × String) := do
  let [.expression [.symbol "modal",sign,header,.expression [.symbol "coverage",table]]] ←
    MovementReceipt.parse raw | throw "expected a coverage receipt"
  let [first,second] ← Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode.items table
    | throw "expected exactly two target rows"
  let replace := fun xs => display (.expression [.symbol "modal",sign,header,
    .expression [.symbol "coverage",Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode.packItems xs]])
  return (← replace [second,first],← replace [first],← replace [first,first])

def ordinary (root : System.FilePath) : IO Unit := do
  let file ← IO.FS.realPath (root / "tests/tcalc/modules/must/Search.module")
  let s ← IO.ofExcept (select (← readTree root file) "Goal")
  let probes ← queries.mapM fun (name,src,φ) => do
    let x := constant src
    let q ← IO.ofExcept (do request s.node file.toString "Search" s.sort (← s.node x) φ)
    return Probe.mk name q (fun b p => (s.confirm φ x b p).map (fun _ => ()))
  let (cover,raw) :: _ ← ask root probes | throw (IO.userError "missing coverage response")
  let choices := (s.issued (constant "Start")).filterMap fun (label,target) =>
    if target = constant "Answer" then some (quoteString label) else none
  let [a,b] := choices | throw (IO.userError "expected two derivations of Answer")
  let (chosen,other) := if raw.contains a then (a,b) else (b,a)
  unless chosen != other && raw.contains chosen && !(raw.contains other) do
    throw (IO.userError "the frontier did not select one of the two answers")
  let (reverse,missing,repeated) ← IO.ofExcept (coverRows raw)
  compare root [(cover,raw.replace chosen other),(cover,reverse)] true
  compare root [(cover,raw.replace chosen (quoteString "Wait")),
    (cover,raw.replace "(modal yes " "(modal no "),(cover,missing),(cover,repeated)] false
  let starts := ["Other","Finish"]
  let goals := starts.map fun src =>
    "!(tcalc:gslt-observe (observe (target (term " ++ quoteString (quoteString "Answer") ++
      ")) (modality must)) " ++ quoteString file.toString ++ " \"Search\" LNil \"Goal\" " ++
      quoteString (quoteString src) ++ " LNil)"
  for src in starts, observed in ← batch root "tcalc_gslt_observe" goals do
    let sign ← match observed with
      | "(observed yes)" => pure true
      | "(observed no)" => pure false
      | _ => throw (IO.userError "missing must verdict")
    let _ ← IO.ofExcept (s.checkMust (constant src) (constant "Answer") sign)
  IO.println s!"Search checked {probes.length} receipts, two alternatives, four refusals and two must claims"

open Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

def otherRefutation (q : Probe) (raw : String) : Decode String := do
  let [.expression [.symbol "modal",_,_,.expression [.symbol "witness",edge,_]]] ←
    MovementReceipt.parse raw | throw "expected a witness of the new exit"
  let witness := Atom.expression [.symbol "witness",edge,.symbol "top"]
  let right := Atom.expression [.symbol "from-right",.expression [.symbol "negated",witness]]
  display (.expression [.symbol "modal",.symbol "no",q.query.header,right])

def growth (root folder : System.FilePath) : IO Unit := do
  let before ← IO.FS.realPath (folder / "JoinStage1.module")
  let after ← IO.FS.realPath (folder / "JoinStage2.module")
  let ⟨c,ok⟩ ← IO.ofExcept (S7ThreeStage.readExit
    ⟨[],← readTree root (folder / "Stage1NoZeroEq.module")⟩
    ⟨[],← readTree root before⟩ ⟨[],← readTree root after⟩)
  let _ ← IO.ofExcept c.readPair
  let pair ← IO.ofExcept (Stages.operand c.start.term)
  let make := fun (file : System.FilePath) φ =>
    IO.ofExcept (request Stages.operand file.toString "Extended" "Answer" pair φ)
  let old : Probe := ⟨"old terminal",← make before Stages.terminalTest,
    fun b p => (Stages.early c b p).map (fun _ => ())⟩
  let new : Probe := ⟨"new counterexample",← make after Stages.terminalTest,
    fun b p => (Stages.late c ok b p).map (fun _ => ())⟩
  let exit : Probe := ⟨"new exit",← make after (Stages.exitTest c),
    fun b p => (Stages.leaving c ok b p).map (fun _ => ())⟩
  let [(_,earlier),_,(_,later)] ← ask root [old,new,exit]
    | throw (IO.userError "missing stage response")
  compare root [(new,← IO.ofExcept (otherRefutation new later))] true
  -- Retarget the header deliberately so refusal tests the old evidence.
  let stale := earlier.replace (quoteString before.toString) (quoteString after.toString)
  let [packet] ← IO.ofExcept (MovementReceipt.parse stale) | throw (IO.userError "bad old receipt")
  let _ ← IO.ofExcept (new.query.answer packet)
  compare root [(new,stale),(exit,later.replace "(at 1 1)" "(at 1 0)"),
    (exit,later.replace "(judgment 1)" "(judgment 2)")] false
  IO.println "Growth checked the two typed operands, three receipts, another refutation and three refusals"

end CheckModalReceipts

def main : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let path ← IO.FS.realPath root
  if let some dir ← IO.getEnv "STAGE_INPUT" then CheckModalReceipts.growth path dir
  CheckModalReceipts.ordinary path
