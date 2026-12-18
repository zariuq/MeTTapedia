import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRQuery
import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRProgram
import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogProgramRead
import Mettapedia.Languages.Datalog.FactInput
import Mettapedia.Languages.Datalog.SymbolOrder

/-! Lower the typed positive GSLT rules to private Transform calls. The
observation is the complete set of facts in the declared output relations. -/

namespace DatalogRuleC

open Lean (Json toJson)
open Mettapedia.Languages.Datalog
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.OSLF.MeTTaIL Syntax

inductive Strategy where
  | scan
  | bound
  | «match»

inductive Operand where
  | literal (code : Nat)
  | variable (slot : Nat)
  deriving BEq

structure RelationCall where
  relation : Nat
  arguments : List Operand

structure ClausePlan where
  statement : Nat
  head : RelationCall
  reads : List RelationCall
  tests : List String
  testOperands : List Operand

structure MatchPlan where
  reads : List RelationCall
  inputs : List Operand
  outputs : List Operand

inductive ReadGroup where
  | input (first : RelationCall) (rest : List RelationCall)
  | call (read : RelationCall)

def ReadGroup.reads : ReadGroup → List RelationCall
  | .input first rest => first :: rest
  | .call read => [read]

structure Mode where
  relation : Nat
  inputs : List Nat
  deriving BEq

def Operand.render : Operand → String
  | .literal rank => toString rank
  | .variable slot => s!"$v{slot}"

def Operand.slot? : Operand → Option Nat
  | .literal _ => none
  | .variable slot => some slot

def Operand.encode : Operand → Int
  | .literal rank => Int.ofNat rank
  | .variable slot => -1 - Int.ofNat slot

def valueText : Mettapedia.Languages.Datalog.Value → String
  | .symbol text => text
  | .number value => toString value
  | .unsigned value => toString value
  | .floating _ => ""

def valueTag : Mettapedia.Languages.Datalog.Value → Nat
  | .symbol _ => 0
  | .number _ => 1
  | .unsigned _ => 2
  | .floating _ => 3

def typeTag : AttributeType → Nat
  | .symbol => 0
  | .number => 1
  | .unsigned => 2
  | .floating => 3

/-- Codes preserve the order of the scalar comparisons in the GSLT plan. -/
def valueLE : Mettapedia.Languages.Datalog.Value → Mettapedia.Languages.Datalog.Value → Bool
  | .symbol a, .symbol b => !SymbolOrder.less b a
  | .number a, .number b => a ≤ b
  | .unsigned a, .unsigned b => a ≤ b
  | a, b => valueTag a ≤ valueTag b

local instance : Hashable Mettapedia.Languages.Datalog.Value where
  hash
    | .symbol text => mixHash 0 (hash text)
    | .number value => mixHash 1 (hash value)
    | .unsigned value => mixHash 2 (hash value)
    | .floating value => mixHash 3 (hash value)

def inputVocabulary (literals : List Mettapedia.Languages.Datalog.Value) (facts : List GroundFact) :
    List Mettapedia.Languages.Datalog.Value := Id.run do
  let mut seen := Std.HashSet.ofList literals
  let mut external := []
  -- The snapshot codec keeps the last occurrence of each input scalar.
  for fact in facts.reverse do
    for value in fact.values.reverse do
      if !seen.contains value then
        seen := seen.insert value
        external := value :: external
  return literals ++ external

def form (head : String) (fields : List String) : String :=
  "(" ++ String.intercalate " " (head :: fields) ++ ")"

def spine (fields : List String) : String :=
  fields.foldr (fun field rest => form "DlCell" [field, rest]) "0"

def Mode.name (mode : Mode) : String :=
  s!"r{mode.relation}m" ++ String.intercalate "_" (mode.inputs.map toString)

def partition (positions : List Nat) (args : List α) : List α × List α :=
  let (inputs, outputs) := args.zipIdx.partition fun entry => positions.contains entry.2
  (inputs.map Prod.fst, outputs.map Prod.fst)

def Mode.call (mode : Mode) (arguments : List String) : String :=
  let (inputs, outputs) := partition mode.inputs arguments
  form mode.name (inputs ++ outputs)

/-- A retained image requests answer tables and exports only the output
relations. These linking attributes belong to the development image. -/
def Mode.declaration (mode : Mode) (arity : Nat) (image : Bool) (visible : List Nat) : String :=
  let fields := (List.range arity).map fun i => s!"$a{i}"
  let (inputs, outputs) := partition mode.inputs fields
  let attributes := if !image then [] else if inputs.isEmpty && visible.contains mode.relation then
    ["nondet", "export"] else ["nondet"]
  form "mode" ([mode.name, form "in" inputs, form "out" outputs] ++ attributes)

def decodedIndex (stem name : String) : Option Nat :=
  if name.startsWith stem then (name.drop stem.length).toString.toNat? else none

def operand? (names : List String) : Pattern → Option Operand
  | .fvar name =>
    match decodedIndex "pool:literal:" name with
    | some index => some (.literal index)
    | none => if names.contains name then some (.variable (names.idxOf name)) else none
  | _ => none

def relationCall? (readOperand : Pattern → Option Operand) : Pattern → Option RelationCall
  | .apply "GroundFact" [.fvar name, .apply "GroundTuple" [.collection .vec arguments none]] => do
      let relation ← decodedIndex "pool:relation:" name
      return ⟨relation, ← arguments.mapM readOperand⟩
  | _ => none

def comparison? (name left right : String) : Option String :=
  match name with
  | "dl-compare:equal" => some (form "check" [form "=" [left, right]])
  | "dl-compare:different" => some (form "check" [form "/=" [left, right]])
  | "dl-compare:less" => some (form "dl-order" ["0", left, right])
  | "dl-compare:less-equal" => some (form "dl-order" ["1", left, right])
  | "dl-compare:greater" => some (form "dl-order" ["0", right, left])
  | "dl-compare:greater-equal" => some (form "dl-order" ["1", right, left])
  | _ => none

def clause? (rule : RewriteRule) : Option ClausePlan := do
  let readOperand := operand? (rule.typeContext.map Prod.fst)
  let statement ← decodedIndex "datalog-clause:" rule.name
  let head ← relationCall? readOperand rule.right
  let mut reads := #[]
  let mut tests := #[]
  let mut testOperands := #[]
  for premise in rule.premises do
    match premise with
    | .relationQuery "dl-fact" [fact] => reads := reads.push (← relationCall? readOperand fact)
    | .relationQuery name [left, right] =>
      let a ← readOperand left
      let b ← readOperand right
      tests := tests.push (← comparison? name a.render b.render)
      testOperands := testOperands.push a |>.push b
    | _ => none
  return ⟨statement, head, reads.toList, tests.toList, testOperands.toList⟩

def Strategy.readMode (strategy : Strategy) (known : List Operand) (call : RelationCall) : Mode :=
  let inputs := match strategy with
    | .scan => []
    | .bound | .«match» => call.arguments.zipIdx.filterMap fun (argument, index) => match argument with
      | .literal _ => some index
      | .variable _ => if known.contains argument then some index else none
  ⟨call.relation, inputs⟩

private def prependRead (extensional : List Nat) (read : RelationCall) (suffix : List ReadGroup) :
    List ReadGroup :=
  if extensional.contains read.relation then
    match suffix with
    | .input first rest :: tail => .input read (first :: rest) :: tail
    | _ => .input read [] :: suffix
  else .call read :: suffix

private theorem prependRead_reads (extensional : List Nat) (read : RelationCall)
    (suffix : List ReadGroup) :
    (prependRead extensional read suffix).flatMap ReadGroup.reads = read :: suffix.flatMap ReadGroup.reads := by
  unfold prependRead
  split
  · cases suffix with
    | nil => rfl
    | cons first tail => cases first <;> rfl
  · rfl

/-- Each group of input-only reads stays in its original place in the body. -/
def groups (strategy : Strategy) (extensional : List Nat) (reads : List RelationCall) : List ReadGroup :=
  match strategy with
  | .scan | .bound => reads.map .call
  | .«match» => reads.foldr (prependRead extensional) []

theorem groups_reads (strategy : Strategy) (extensional : List Nat) (reads : List RelationCall) :
    (groups strategy extensional reads).flatMap ReadGroup.reads = reads := by
  induction reads with
  | nil => cases strategy <;> rfl
  | cons read reads ih =>
    cases strategy <;> simp_all [groups, prependRead_reads, ReadGroup.reads]

def ReadGroup.inputReads : ReadGroup → List RelationCall
  | .input first rest => first :: rest
  | .call _ => []

private theorem prependRead_inputs (extensional : List Nat) (read : RelationCall)
    (suffix : List ReadGroup) :
    (prependRead extensional read suffix).flatMap ReadGroup.inputReads =
      (if extensional.contains read.relation then [read] else []) ++ suffix.flatMap ReadGroup.inputReads := by
  unfold prependRead
  split
  · cases suffix with
    | nil => simp [ReadGroup.inputReads]
    | cons first tail => cases first <;> simp [ReadGroup.inputReads]
  · simp [ReadGroup.inputReads]

theorem input_groups_exact (extensional : List Nat) (reads : List RelationCall) :
    (groups .«match» extensional reads).flatMap ReadGroup.inputReads =
      reads.filter (fun read => extensional.contains read.relation) := by
  induction reads with
  | nil => rfl
  | cons read tail ih =>
    simp only [groups, List.foldr_cons, prependRead_inputs, List.filter_cons] at ih ⊢
    rw [ih]
    split <;> rfl

def matchPlan (reads : List RelationCall) (known needed : List Operand) : MatchPlan :=
  let used := (reads.flatMap (·.arguments)).eraseDups.filter (·.slot?.isSome)
  ⟨reads, used.filter (known.contains ·),
    used.filter (fun v => !known.contains v && needed.contains v)⟩

def MatchPlan.body (plan : MatchPlan) (index : Nat) : List String :=
  let tree := s!"$tree{index}"
  [form "dl-match" [toString index, spine (plan.inputs.map Operand.render), tree],
   form "dl-members" [tree, spine (plan.outputs.map Operand.render)]]

def modePlan (strategy : Strategy) (extensional : List Nat) (mode : Mode) (rule : ClausePlan)
    (firstRegion : Nat) : List Mode × List String × Array MatchPlan := Id.run do
  let mut known := (partition mode.inputs rule.head.arguments).1
  let mut calls := #[]
  let mut premises := #[]
  let mut regions := #[]
  let demanded := rule.head.arguments ++ rule.testOperands
  let mut remaining := rule.reads
  for group in groups strategy extensional rule.reads do
    let reads := group.reads
    remaining := remaining.drop reads.length
    match reads with
    | [read] =>
      let child := strategy.readMode known read
      calls := calls.push child
      premises := premises.push (child.call (read.arguments.map Operand.render))
      known := known ++ read.arguments
    | _ =>
      let plan := matchPlan reads known (remaining.flatMap (·.arguments) ++ demanded)
      premises := premises ++ (plan.body (firstRegion + regions.size)).toArray
      regions := regions.push plan
      known := known ++ plan.outputs
  return (calls.toList, premises.toList ++ rule.tests, regions)

def MatchPlan.layout (plan : MatchPlan) : Json := Id.run do
  let mut known := plan.inputs
  let mut reads : Array Json := #[]
  for read in plan.reads do
    let columns := (Strategy.bound.readMode known read).inputs.map (· + 1)
    reads := reads.push (Json.mkObj [("relation", toJson read.relation),
      ("fields", toJson (read.arguments.map Operand.encode)), ("columns", toJson columns)])
    known := known ++ read.arguments
  return Json.mkObj [("reads", toJson reads),
    ("inputs", toJson (plan.inputs.filterMap Operand.slot?)),
    ("outputs", toJson (plan.outputs.filterMap Operand.slot?))]

def inputPlan (mode : Mode) (arity access : Nat) : String :=
  let fields := (List.range arity).map fun i => s!"$a{i}"
  let (inputs, outputs) := partition mode.inputs fields
  let fetch := form "dl-fetch" [toString access, spine inputs, "$tree"]
  let members := form "dl-members" ["$tree", spine outputs]
  form "infer" [s!"input-{access}", fetch, members, "---", mode.call fields]

def treeRules (image : Bool) : List String :=
  [ form "mode" (["dl-members", "(in $tree)", "(out $tuple)"] ++ if image then ["nondet"] else []),
    "(infer dl-leaf --- (dl-members (DlLeaf $tuple) $tuple))",
    "(infer dl-left (dl-members $left $tuple) --- (dl-members (DlBranch $left $_) $tuple))",
    "(infer dl-right (dl-members $right $tuple) --- (dl-members (DlBranch $_ $right) $tuple))" ]

def arity (program : Program) (relations : Array QualifiedName) (id : Nat) : Nat :=
  (ProgramStatic.signature program (relations[id]?.getD [])).map List.length |>.getD 0

/-- Recognize the full-triple positive rule served by the resident resume
operator. Other typed programs retain their ordinary compiled call plans. -/
def residentTriangle? (program : Program) (relations : Array QualifiedName)
    (inputs outputs : List Nat) (rules : List ClausePlan) : Option (List Nat) := do
  let [rule] := rules | none
  let [.variable a, .variable b, .variable c] := rule.head.arguments | none
  let [first, second, third] := rule.reads | none
  let readers := [first.relation, second.relation, third.relation]
  guard (rule.tests.isEmpty && [a,b,c].Nodup && readers.Nodup)
  guard (outputs == [rule.head.relation] && !inputs.contains rule.head.relation)
  guard (first.arguments == [.variable a, .variable b] &&
    second.arguments == [.variable b, .variable c] &&
    third.arguments == [.variable a, .variable c])
  guard (readers.all fun id =>
    inputs.contains id && (relations[id]?.bind (ProgramStatic.signature program)) == some [.symbol, .symbol])
  return readers

def emit (program : Program) (facts : List GroundFact) (strategy : Strategy) (image : Bool := false) :
    Except String (String × Json × String) := do
  let some typed := DatalogIR.Join.Program.prepare? program []
    | throw s!"Datalog preparation refused: {reprStr (ProgramStatic.diagnose program)}"
  unless facts.all (StaticTyping.checkFact (ProgramStatic.signature program)) do
    throw "Datalog input facts do not fit the declared signature"
  if (ProgramStatic.declarations program).any (fun declaration =>
      declaration.attributes.any (·.type == .floating)) then
    throw "floating scalars require a separately qualified ordering"
  -- Source literals have fixed codes. The input snapshot contributes
  -- additional codes and a separate ordering, without changing the program.
  let values := inputVocabulary typed.vocabulary.literals facts
  if values.length >= 2 ^ 28 then throw "Datalog scalar vocabulary exceeds RuleC's immediate range"
  let order := Std.HashMap.ofList (values.mergeSort valueLE).zipIdx
  let codes := Std.HashMap.ofList values.zipIdx
  let ranks := values.map fun value => order[value]?.getD values.length
  let relations := typed.vocabulary.relations.toArray
  let rules ← typed.rules.mapM fun rule => do
    let some plan := clause? (DatalogIR.Query.lowerRule typed.vocabulary rule)
      | throw s!"unsupported scoped premise in {rule.name}"
    pure plan
  let inputRelations := program.statements.filterMap fun
    | .input name => some (relations.toList.idxOf name)
    | _ => none
  let outputs := (program.statements.filterMap fun
    | .output name => some (relations.toList.idxOf name)
    | _ => none).eraseDups
  let mut modes : Array Mode := (outputs.map fun id => ⟨id, []⟩).toArray
  let mut plans := #[]
  let mut accesses : Array Mode := #[]
  let mut regions : Array MatchPlan := #[]
  let extensional := inputRelations.filter fun id => !rules.any (·.head.relation == id)
  let arities := relations.map fun name => ((ProgramStatic.signature program name).getD []).length
  if arities.any (· > 255) then throw "Datalog relation exceeds RuleC's return layout"
  let bound := arities.foldl (fun n width => n + 2 ^ width) 0
  for i in [:bound] do
    let some mode := modes[i]? | break
    let width := arity program relations mode.relation
    plans := plans.push (mode.declaration width image outputs)
    if inputRelations.contains mode.relation then
      plans := plans.push (inputPlan mode width accesses.size)
      accesses := accesses.push mode
    for rule in rules do
      if rule.head.relation == mode.relation then
        let (children, body, added) := modePlan strategy extensional mode rule regions.size
        regions := regions ++ added
        for child in children do
          if !modes.contains child then modes := modes.push child
        let conclusion := mode.call (rule.head.arguments.map Operand.render)
        plans := plans.push (form "infer" ([s!"rule-{rule.statement}-{mode.name}"] ++ body ++ ["---", conclusion]))
  let accessed := accesses.map fun mode => Json.mkObj
    [("relation", toJson mode.relation), ("inputs", toJson mode.inputs)]
  let ordered := rules.any fun rule => rule.tests.any (·.startsWith "(dl-order ")
  let triangle := residentTriangle? program relations inputRelations outputs rules
  let layout := Json.mkObj [
    ("relations", toJson (relations.map fun name => String.intercalate "." name)),
    ("arities", toJson arities),
    ("relation_types", toJson (relations.map fun name =>
      ((ProgramStatic.signature program name).getD []).map typeTag)),
    ("input_relations", toJson inputRelations.eraseDups),
    ("values", toJson (values.map valueText)),
    ("value_types", toJson (values.map valueTag)),
    ("literal_count", toJson typed.vocabulary.literals.length),
    ("outputs", toJson outputs), ("accesses", toJson accessed), ("ordered", toJson ordered),
    ("resident_triangle", toJson triangle), ("matches", toJson (regions.map MatchPlan.layout))]
  let input := facts.map fun fact =>
    String.intercalate " " (toString (relations.toList.idxOf fact.relation) ::
      fact.values.map (fun value => toString (codes[value]?.getD values.length)))
  let paper := (if image then ["(prefix \"dl_\")"] else []) ++ ["(store set)"] ++
    (if ordered then ["(host-rel dl-order 3)"] else []) ++
    (if accesses.isEmpty then [] else ["(host-rel dl-fetch (in $access $key) (out $tree))"]) ++
    (if regions.isEmpty then [] else ["(host-rel dl-match (in $access $key) (out $tree))"]) ++
    (if accesses.isEmpty && regions.isEmpty then [] else treeRules image) ++ plans.toList
  let dictionary := String.intercalate " " (toString values.length :: ranks.map toString)
  return (String.intercalate "\n" paper ++ "\n", layout, String.intercalate "\n" (dictionary :: input) ++ "\n")

def readFacts (program : Program) (directory : System.FilePath) : IO (List GroundFact) := do
  let mut result := []
  for statement in program.statements do
    if let .input name := statement then
      let display := String.intercalate "." name
      let some types := ProgramStatic.signature program name | throw (IO.userError "undeclared input")
      let text ← IO.FS.readFile (directory / (display ++ ".facts"))
      let some facts := FactInput.read? name types text
        | throw (IO.userError s!"invalid facts for {display}")
      result := result ++ facts
  return result

end DatalogRuleC

open Mettapedia.Languages.Datalog in
private def writePlan (program : Program) (facts : List GroundFact) (strategy : DatalogRuleC.Strategy)
    (outputPath : String) (image : Bool := false) : IO Unit := do
  let (paper, layout, encoded) ← IO.ofExcept (DatalogRuleC.emit program facts strategy image)
  let wire ← IO.ofExcept (Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler.checkedProgramWire program)
  let directory := System.FilePath.mk outputPath
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "program.tcalc") paper
  IO.FS.writeFile (directory / "program.wire") wire
  IO.FS.writeFile (directory / "layout.json") (layout.compress ++ "\n")
  IO.FS.writeFile (directory / "input.txt") encoded

def main (arguments : List String) : IO Unit := do
  if let ["--image", programPath, outputPath] := arguments then
    let wire ← IO.FS.readFile programPath
    let program ← IO.ofExcept (Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler.program? wire)
    return ← writePlan program [] .«match» outputPath (image := true)
  let (program, factsPath, outputPath, policy) ← match arguments with
    | [programPath, factsPath, outputPath, policy] => do
      let wire ← IO.FS.readFile programPath
      let program ← IO.ofExcept (Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler.program? wire)
      pure (program, factsPath, outputPath, policy)
    | [sourcePath, packetPath, factsPath, outputPath, policy] => do
      let input ← IO.FS.readFile sourcePath
      let packet ← IO.FS.readFile packetPath
      let program ← IO.ofExcept (Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler.readProgram input packet)
      pure (program, factsPath, outputPath, policy)
    | _ => throw (IO.userError "expected a program payload or source and its selected packet, then facts, output and strategy")
  let strategy ← match policy with
    | "scan" => pure DatalogRuleC.Strategy.scan
    | "bound" => pure DatalogRuleC.Strategy.bound
    | "match" => pure DatalogRuleC.Strategy.«match»
    | _ => throw (IO.userError "unknown Datalog call strategy")
  let facts ← DatalogRuleC.readFacts program factsPath
  writePlan program facts strategy outputPath
