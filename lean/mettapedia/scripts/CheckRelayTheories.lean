import Mettapedia.Validation.GSLT.InferenceReceiptControls
import Mettapedia.Validation.MeTTa.Relay.StockReview
import Mettapedia.Validation.MeTTa.Relay.LayerReview
import Mettapedia.Validation.MeTTa.Relay.OccurrenceReview

/-! Replay Relay's Transform articles in the inference system recovered
from the selected module. Neither a Relay verdict nor a generated list of
inference labels serves as the premise of the check. -/

set_option autoImplicit false

open Mettapedia.Validation.GSLT.InferenceReceipt
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr)
open CheckJudgmentSources (readTree runCeTTa)

private def relay (root : System.FilePath) (script : String) : IO (List String) := do
  let out ← runCeTTa root #["--lang","relay","--quiet","-e",
      "!(import! &self theory)\n" ++ script]
  out.trimAscii.toString.splitOn "\n" |>.mapM fun line => do
    unless line.startsWith "[" && line.endsWith "]" do
      throw (IO.userError s!"unexpected Relay result: {line.take 120}")
    return ((line.drop 1).dropEnd 1).toString

private def presentation (root : System.FilePath) (profile : String) : IO Table := do
  let (file, entry) := match profile with
    | "Dependent" => ("Dependent", "Core")
    | "CubicalPaths" => ("Dependent", "CubicalPaths")
    | "SimpleFunctions" => ("Dependent", "SimpleFunctions")
    | _ => ("Material", profile)
  let tree ← readTree root (root / "langdef" / "relay" / (file ++ ".module"))
  let [raw] ← relay root s!"!(theory:text {profile})" | throw (IO.userError "expected one program")
  let program ← IO.ofExcept (Lean.Json.parse raw >>= Lean.Json.getStr?)
  IO.ofExcept (table ⟨[], tree⟩ entry program)

open Mettapedia.Tools.Formats.MeTTa

private def steps (t : Table) (profile : String) (limit : Nat) (request data : Atom) :
    Except String (List (Bool × Nat)) := do
  let .expr [.sym "Evidence",.sym label,goal,proof,sub] := data
    | throw "missing article"
  unless label == profile do throw "different profile"
  let (head,args) ← TheoryQuestion.read limit request
  let c ← call t.theory.program goal
  unless c.head == head && c.args.map (·.eraseBinderMetadata) == args do
    throw "the published question differs from the original"
  let result ← if profile == "Compact" && (head == "denotes" || head == "positive") then
      Prod.fst <$> Mettapedia.Validation.MeTTa.Relay.Compact.replay
        t.theory t.order 1 head args proof sub
    else Keyed.replay t.theory t.order 1 head args proof sub
  return Mettapedia.Validation.GSLT.FormationActions.Inventory.word result.proof

private def validate (t : Table) (profile request data : String) : Except String Nat := do
  return (← steps t profile data.utf8ByteSize (← parseSExpr request) (← parseSExpr data)).length

private def exercise (t : Table) (profile data : String) : Except String (Nat × Nat) := do
  let .expr rows ← parseSExpr data | throw "expected a batch"
  let mut seen := []
  let mut total := 0
  for (row,i) in rows.zipIdx do
    let .expr [q,proof] := row | throw s!"missing question {i+1}"
    let used ← (steps t profile data.utf8ByteSize q proof).mapError fun e => s!"question {i+1}: {e}"
    seen := used.foldl (fun acc (r,k) => if r then k :: acc else acc) seen
    total := total + used.length
  let uncovered := t.theory.rules.zipIdx.filterMap fun (r,i) =>
    if seen.contains i then none else some r.name
  unless uncovered.isEmpty do throw s!"unused inferences {uncovered}"
  return (rows.length,total)

open Mettapedia.Validation.MeTTa.Relay.Compact

private def decision (t : Table) (limit : Nat) (q data : Atom) (flip swap : Bool) :
    Except String Unit := do
  let (op,[x,y]) ← TheoryQuestion.read limit q | throw "bad comparison"
  let .expr [.sym "Decision",.sym label,.gnd (.bool bit),proof,sub] := data
    | throw "missing comparison evidence"
  unless label == op do throw "different operation"
  let kind : Comparison ← match op with
    | "Member" => pure .member
    | "Equal" => pure .equal
    | "Subset" => pure .included
    | _ => throw "unrecognized comparison"
  let _ ← kind.review t.theory t.order 1 (if swap then y else x) (if swap then x else y)
    proof sub (if flip then !bit else bit)
  return ()

private def comparisons (t : Table) (data : String) : Except String Nat := do
  let .expr rows ← parseSExpr data | throw "expected a comparison batch"
  unless rows.length == 33 do throw "missing comparison"
  for (row,i) in rows.zipIdx do
    let .expr [q,proof] := row | throw s!"missing comparison {i+1}"
    let run := decision t data.utf8ByteSize q proof
    (run false false).mapError fun e => s!"comparison {i+1}: {e}"
    if (run true false).isOk then throw s!"comparison {i+1} accepted both answers"
    let (_,[x,y]) ← TheoryQuestion.read data.utf8ByteSize q | throw "bad operands"
    unless (run false true).isOk == (x == y) do
      throw s!"comparison {i+1} mishandled the order of its operands"
  return rows.length

open Mettapedia.Validation.MeTTa.Relay
open Mettapedia.Data

private def key (names : List String) (s : String) : Except String (StockReview.Key names) :=
  if h : s ∈ names then .ok ⟨s,h⟩ else .error s!"unlisted source: {s}"

private def family (names : List String) : Atom → Except String (PositiveTest (StockReview.Key names))
  | .expr [.sym "Given",.sym a] => return .atom (← key names a)
  | .expr [.sym "Via",.sym edge,p] => return .both (.atom (← key names edge)) (← family names p)
  | .expr [.sym "Either",p,q] => return .either (← family names p) (← family names q)
  | .expr [.sym "Both",p,q] => return .both (← family names p) (← family names q)
  | _ => throw "not a positive evidence expression with symbol keys"
termination_by structural x => x

private def stock (t : Table) (query : String) (data : Atom) (flip : Bool) : Except String Bool := do
  let .expr [.sym "ComparisonAt",.expr keys,
      .expr [.sym "Decision",.sym "Subset",.gnd (.bool bit),proof,sub]] := data
    | throw "missing stock evidence"
  let names ← keys.mapM fun k => match k with
    | .sym s => pure s
    | _ => throw "expected a symbol key"
  unless names.Nodup do throw "repeated key"
  let .expr [left,right] ← parseSExpr query | throw "expected two explanations"
  let _ ← StockReview.review t.theory t.order 1 (← family names left) (← family names right)
    proof sub (if flip then !bit else bit)
  return bit

private def stockExamples (root : System.FilePath) (t : Table) : IO Unit := do
  let ab := "(Both (Given a) (Given b))"
  let cd := "(Both (Given c) (Given d))"
  let p := s!"(Either {ab} {cd})"
  let q := "(Either (Both (Given a) (Given c)) (Both (Given b) (Given d)))"
  let examples := [(p,q,false), (p,s!"(Either {p} {p})",true),
    (ab,s!"(Via calibration {ab})",false), (s!"(Via calibration {ab})",ab,true)]
  for (left,right,want) in examples do
    let [msg] ← relay root ("!(import! &self stock)\n" ++
        s!"!(stock:publish (quote {left}) (quote {right}) 60000)")
      | throw (IO.userError "expected one stock result")
    let original := s!"({left} {right})"
    let received ← IO.ofExcept (parseSExpr msg)
    let checked ← IO.ofExcept (stock t original received false)
    unless checked == want do throw (IO.userError "unexpected implication")
    for damaged in [original.replace "(Given b)" "(Given a)",
        original.replace "(Given b)" "(Given missing)", s!"({right} {left})"] do
      if (stock t damaged received false).isOk then throw (IO.userError "changed source accepted")
    if (stock t original received true).isOk then throw (IO.userError "changed implication accepted")
  IO.println s!"Compact: {examples.length} source-level stock comparisons and four controls each"

private def changes : String → List (String × String)
  | "Common" => [("\"EmptySet\"", "\"Infinity\"")]
  | "Aczel" => [("(parents 3 3 6)", "(parents 3 6 3)"), ("(parents 3 3 6)", "(parents 3 6)")]
  | "Compact" => [("^0", "^1")]
  | "SimpleFunctions" => [("(parents 1 2)", "(parents 2 1)"), ("^0", "^1")]
  | "CubicalPaths" => [("\"IZero\"", "\"IOne\""), ("\"FromId\"", "\"Backwards\"")]
  | "HOTG" => [("\"ClosedPower\"", "\"ClosedUnion\""), ("(binding @", "(binding @9")]
  | "Foundation" => [("))) 1) (inference", "))) 2) (inference"), ("^2", "^1")]
  | "Dependent" => [("))) 1) (inference", "))) 2) (inference"), ("^1", "^0"),
      ("(parents 11 14 14)", "(parents 11 11 14)")]
  | _ => [("(instance 1", "(instance 2")]

private def controls (t : Table) (profile q data : String) : Except String Nat := do
  let tests := changes profile
  for (before,after) in tests do
    let bad := data.replace before after
    if data == bad || (validate t profile q bad).isOk then
      throw s!"ineffective control: {before} to {after}"
  if (validate t profile "(has zero Nat)" data).isOk then
    throw "the proof changed its target"
  return tests.length + 1

private def question : String → String
  | "Common" => "(quote (proves Initial (In EmptySet Infinity)))"
  | "Foundation" => "(set:no-self-members)"
  | "Aczel" => "(set:loop-claim EmptySet)"
  | "Compact" => "(set:universal-claim)"
  | "HOTG" => "(hotg:power-claim)"
  | "Dependent" => "(identity:walk)"
  | "SimpleFunctions" => "(quote (simpleHas (fn x Nat x) (Pi n Nat Nat)))"
  | "CubicalPaths" => "(quote (endpoint (FromId Nat zero zero (Refl zero)) IZero zero))"
  | _ => "(quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet)))"

private def readings (root : System.FilePath) (t : Table) (profile : String) : IO Unit := do
  let cases ← IO.FS.readFile (root / "tests" / "relay" / "reading_cases.metta")
  let inputs := if profile == "HOTG" then "reading:requests" else "reading:goals"
  let [batch] ← relay root (cases ++
      s!"\n!(map-atom ({inputs}) $q ($q (theory:explain {profile} $q 500000)))")
    | throw (IO.userError "expected one reading batch")
  let .expr rows ← IO.ofExcept (parseSExpr batch) | throw (IO.userError "expected readings")
  unless rows.length == 4 do throw (IO.userError "missing reading")
  let mut total := 0
  for row in rows do
    let .expr [q,proof] := row | throw (IO.userError "expected a question and its evidence")
    let word ← IO.ofExcept (steps t profile batch.utf8ByteSize q proof)
    total := total + word.length
  IO.println s!"{profile}: {rows.length} set readings, {total} steps"

open Mettapedia.Validation.MeTTa.Relay.ConstructorReview (Failure)


private def numericBudget (formation expansion visits : Nat) (exposure := 0) :
    Mettapedia.Validation.MeTTa.Relay.ConstructorReview.Budget :=
  ⟨⟨formation,⟨.const 0,.const 0,.const 0⟩⟩,expansion,visits,exposure⟩

private inductive ReadingKind where
  | numerical
  | catalogue
  | occurrence (position : Nat)

private def namedFamily (t : Table) (limit : Nat) (request reply : Atom)
    (budget := numericBudget 512 4096 4096) (kind : ReadingKind := .numerical) :
    Except Failure (List (Bool × Nat)) := do
  let .expr [.sym "Request",ds,names,w,T] := request | throw (.unresolved "bad family request")
  let .expr [.sym "FamilyRead",labels,.expr [.sym "Readings",q,article,
    .expr [.sym "Judged",.gnd (.str _),.expr [.sym "type:check",x,A],.expr [.sym "Checked",B]]]] :=
    reply | throw (.unresolved "missing native reading")
  unless names == labels && w == x && T == A && T == B do throw (.unresolved "different source judgment")
  let c ← match kind with
    | .numerical => do
      let asked ← (FamilyQuestion.request ds names w T).mapError .unresolved
      Mettapedia.Validation.MeTTa.Relay.ConstructorReview.receive t.theory t.order 1
        budget asked limit q article
    | .catalogue => do
      let asked ← (CatalogueQuestion.request ds names w T).mapError .unresolved
      Mettapedia.Validation.MeTTa.Relay.CatalogueReview.receive t.theory t.order 1
        budget asked limit q article
    | .occurrence i => do
      let asked ← (CatalogueQuestion.request ds names w T).mapError .unresolved
      Mettapedia.Validation.MeTTa.Relay.OccurrenceReview.receive t.theory t.order 1
        budget asked i limit q article
  return Mettapedia.Validation.GSLT.FormationActions.Inventory.word c.proof

private def familyExamples (root : System.FilePath) (t : Table) : IO Unit := do
  let cases ← IO.FS.readFile (root / "tests" / "relay" / "family_cases.metta")
  let base ← relay root cases
  unless base.length == 3 do throw (IO.userError "missing family reading")
  let program ← IO.FS.readFile (root / "examples" / "relay" / "measurement_revision.metta")
  let probes ← IO.FS.readFile (root / "tests" / "relay" / "measurement_cases.metta")
  let scales := (← relay root (program ++ "\n" ++ probes)).drop 4
  let [low,high] := scales | throw (IO.userError "missing measurements")
  let batch := base ++ scales
  let mut total := 0
  for line in batch do
    let .expr [q,reply] ← IO.ofExcept (parseSExpr line) | throw (IO.userError "bad family example")
    let bound := line.utf8ByteSize
    let evidence ← IO.ofExcept ((namedFamily t bound q reply).mapError reprStr)
    total := total + evidence.length
    -- Neither control alters the purported derivation. At input two
    -- both projections even give the same number. On Reading both
    -- constructors have precisely the same type.
    let moved := (line.replace
      "(north (Pi Nat (Reading (idx 0)))) (south (Pi Nat (Reading (idx 0))))"
      "(south (Pi Nat (Reading (idx 0)))) (north (Pi Nat (Reading (idx 0))))").replace
      "(Fst (Ref depth::halves (idx 0)))" "(Snd (Ref depth::halves (idx 0)))"
    let changed := if line == low then high else if line == high then low else moved
    let .expr [other,_] ← IO.ofExcept (parseSExpr changed) | throw (IO.userError "bad change")
    if q == other || (namedFamily t bound other reply).isOk then
      throw (IO.userError "family reading ignored the changed source")
  IO.println s!"Dependent: {batch.length} named family articles, {total} steps and source changes checked"

private def layerReading (packet : Atom) : Except String (LayerQuestion.Reading × Atom × Atom) := do
  let .expr [.sym "Layer",.gnd (.int level),.expr [.sym "Request",ds,ids,x,T],
      .expr [.sym "Opened",old,value,q,article]] := packet | throw "bad layer"
  unless level ≥ 0 && x == old do throw "different elimination"
  return (← LayerQuestion.read ds ids level.toNat x value T,q,article)

private def layerAt (t : Table) (limit : Nat) (packet : Atom)
    (budget := numericBudget 512 4096 4096) : Except Failure (List (Bool × Nat)) := do
  let (r,q,article) ← (layerReading packet).mapError .unresolved
  let c ← Mettapedia.Validation.MeTTa.Relay.LayerReview.receive t.theory t.order 1 budget r limit q article
  return Mettapedia.Validation.GSLT.FormationActions.Inventory.word c.proof

private def layerExamples (root : System.FilePath) (t : Table) : IO Unit := do
  let program ← IO.FS.readFile (root / "examples" / "relay" / "one_layer.metta")
  let probes ← IO.FS.readFile (root / "tests" / "relay" / "layer_cases.metta")
  let batch := (← relay root (program ++ "\n" ++ probes)).drop 8
  unless batch.length == 3 do throw (IO.userError "missing layer examples")
  let mut total := 0
  for line in batch do
    let packet ← IO.ofExcept (parseSExpr line)
    let proof ← IO.ofExcept ((layerAt t line.utf8ByteSize packet).mapError reprStr)
    total := total + proof.length
    let .expr [tag,level,request,.expr [opened,src,value,q,receipt]] := packet
      | throw (IO.userError "incomplete opening")
    let .expr [_,_,_,_,T] := request | throw (IO.userError "missing target")
    let id := Atom.expr [.sym "Lam",T,.expr [.sym "idx",.gnd (.int 0)]]
    let converted := Atom.expr [.sym "App",id,value]
    let altered := Atom.expr [tag,level,request,.expr [opened,src,converted,q,receipt]]
    let (other,_,_) ← IO.ofExcept (layerReading altered)
    match Mettapedia.Validation.MeTTa.Relay.LayerReview.check (numericBudget 512 4096 4096) other with
    | .error .differentResidual => pure ()
    | _ => throw (IO.userError "a convertible result was mistaken for this residual")
  IO.println s!"Dependent: {batch.length} openings, {total} steps and convertible residual controls"

private def lineVerdict (t : Table) (text : String) : String := Id.run do
  let .ok j := Lean.Json.parse text | return "Outside"
  let size := text.utf8ByteSize
  let some (.expr (.sym tag :: .expr (.sym "Budget" :: .gnd (.int f) :: .gnd (.int s) :: .gnd (.int v) :: rest) :: body))
      := FamilyQuestion.wire size j | return "Outside"
  let nodes ← match rest with
    | [] => pure 0
    | [.gnd (.int (.ofNat count))] => pure count
    | _ => return "Outside"
  let budget := numericBudget f.toNat s.toNat v.toNat nodes
  let (success,answer) ← match tag,body with
    | "Constructor",[q,r] => pure ("ConstructorChecked",namedFamily t size q r budget)
    | "Catalogue",[q,r] => pure ("CatalogueChecked",namedFamily t size q r budget .catalogue)
    | "Occurrence",[.gnd (.int (.ofNat i)),q,r] =>
      pure ("OccurrenceChecked",namedFamily t size q r budget (.occurrence i))
    | "Opening",[packet] => pure ("LayerChecked",layerAt t size packet budget)
    | _,_ => return "Outside"
  match answer with
  | .ok _ => return success
  | .error .exposureLimit => return "ExposureLimit"
  | .error .indexLimit => return "IndexLimit"
  | .error .expansionLimit => return "ExpansionLimit"
  | .error .differentResidual => return "DifferentResidual"
  | .error _ => return "Unresolved"

private def reviewLines (t : Table) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (lineVerdict t line)
    (← IO.getStdout).flush


private def compareShared (t : Table) (profile : String) (q original compact : Atom) :
    Except String Nat := do
  let .expr [.sym "Evidence",n,g,proof,sub] := original | throw "no ordinary article"
  let .expr [.sym "Evidence",m,h,packed,assignments] := compact | throw "no shared article"
  unless m == n && h == g do throw "different output judgment"
  let p ← Mettapedia.Tools.Formats.GSLT.SharedArticles.read packed assignments
  let room := original.size * 2
  let (tree,instances) ← (Mettapedia.Tools.Formats.GSLT.SharedArticles.expose room p).mapError reprStr
  unless proof == tree && sub == instances do throw "different derivation or rule assignment"
  let batch := Atom.expr [.sym "Evidence",m,h,tree,instances]
  return (← steps t profile room q batch).length

private def sharedExamples (root : System.FilePath) (cases profile : String) (t : Table) :
    IO Unit := do
  let [batch] ← relay root (cases ++
      s!"\n!(map-atom (across {profile}) $q ($q (theory:explain {profile} $q 60000) (theory:shared {profile} $q 60000)))")
    | throw (IO.userError "expected paired derivations")
  let .expr rows ← IO.ofExcept (parseSExpr batch) | throw (IO.userError "invalid shared batch")
  let mut count := 0
  for (row,i) in rows.zipIdx do
    let .expr [q,plain,shared] := row | throw (IO.userError "expected two articles for one query")
    let n ← IO.ofExcept ((compareShared t profile q plain shared).mapError fun s =>
      s!"{profile} case {i+1}: {s}")
    count := count + n
  IO.println s!"{profile}: {rows.length} pairs agree including assignments, {count} steps replayed"
  (← IO.getStdout).flush

private def watchExample (root : System.FilePath) (t : Table) : IO Unit := do
  for kind in ["watch:path", "watch:receipts"] do
    let [original, swapped, evidence] ← relay root
        ("!(import! &self watch)\n" ++
         s!"!({kind} (watch:invoice))\n!({kind} (watch:upfront))\n" ++
         s!"!(theory:explain CubicalPaths ({kind} (watch:invoice)) 6000000)")
      | throw (IO.userError "expected two questions and one pricing proof")
    let n ← IO.ofExcept (validate t "CubicalPaths" original evidence)
    if (validate t "CubicalPaths" swapped evidence).isOk then
      throw (IO.userError "the pricing proof changed its target")
    IO.println s!"CubicalPaths: {kind}, {n} steps replayed; wrong target rejected"


def main (args : List String) : IO Unit := do
  let path :: profiles := args | throw (IO.userError "expected CeTTa root")
  let root ← IO.FS.realPath path
  if profiles == ["--layers"] then return ← layerExamples root (← presentation root "Dependent")
  if profiles == ["--review-families"] then return ← reviewLines (← presentation root "Dependent")
  if profiles == ["--families"] then return ← familyExamples root (← presentation root "Dependent")
  let paired := profiles.head? == some "--shared"
  let profiles := if paired then profiles.drop 1 else profiles
  let profiles := if profiles.isEmpty then
    ["Shared","Common","Foundation","Aczel","Compact","HOTG","Dependent","CubicalPaths","SimpleFunctions"]
    else profiles
  let cases ← IO.FS.readFile (root / "tests" / "relay" / "theory_cases.metta")
  let mut errors := []
  for profile in profiles do
    let t ← presentation root profile
    if paired then
      sharedExamples root cases profile t
      continue
    let [q,data] ← relay root ("!(import! &self set)\n" ++
      "!(import! &self set (hotg:power-claim identity:walk))\n" ++
      s!"!{question profile}\n!(theory:explain {profile} {question profile} 5000)")
      | throw (IO.userError "expected one result")
    let [batch] ← relay root (cases ++
      s!"\n!(map-atom (across {profile}) $q ($q (theory:explain {profile} $q 60000)))")
      | throw (IO.userError "expected one batch")
    let _ ← IO.ofExcept (validate t profile q data)
    match exercise t profile batch with
    | .ok (count,n) =>
      let negatives ← IO.ofExcept (controls t profile q data)
      IO.println s!"{profile}: {t.order.emitted.length} rules, {count} replays, {n} proof steps, {negatives} refusals"
    | .error msg => errors := s!"{profile}: {msg}" :: errors
    if profile == "HOTG" || profile == "Dependent" then readings root t profile
    if profile == "CubicalPaths" then watchExample root t
    if profile == "Dependent" then
      familyExamples root t
      layerExamples root t
    if profile == "Compact" then
      stockExamples root t
      let qs ← IO.FS.readFile (root / "tests" / "relay" / "compact_cases.metta")
      let [tests] ← relay root (qs ++
        "\n!(map-atom (compact:cases) $q ($q (compact:publish $q 60000)))")
        | throw (IO.userError "expected comparison evidence")
      let n ← IO.ofExcept (comparisons t tests)
      IO.println s!"Compact: {n} comparisons, flipped answers and operand swaps checked"
    (← IO.getStdout).flush
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors))
