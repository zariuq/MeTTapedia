module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Instructions
public import Mettapedia.GSLT.Compilation.EvaluationCheckedGuestRules
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises
public import Mettapedia.GSLT.Compilation.LocalStrategyPaper
public import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedPremiseTuples
public import Mettapedia.Data.List.ExceptMapM
import Mathlib.Data.List.Nodup

/-! # Paper Transform clauses for a resolved evaluation strategy

A field visit is a premise call. Its answer becomes the field used by
the following premises. The root judgment returns a result and its
source receipt. The host supplies `closed-miss` only after a complete
empty root query against the same snapshot.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Compile
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open PrivateCalls.Source.EvaluationWord (Instruction readWord readInstructionWith)
open EvaluationStructuralValues.Physical (Port)
open Control.LocalStrategy (Word namedSlot)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Lean (ToJson toJson Json)

structure FieldLayout where
  sort : Nat
  binderSort : Option Nat := none

/-- Constructor and field sorts are ordinals into the artifact's sort list. -/
structure ConstructorLayout where
  name : String
  sort : Nat
  fields : List FieldLayout

instance : ToJson ConstructorLayout where
  toJson g := Json.mkObj [
    ("name",toJson g.name), ("sort",toJson g.sort),
    ("fields",toJson (g.fields.map (·.sort))),
    ("binders",toJson (g.fields.map (·.binderSort.isSome))),
    ("binderSorts",toJson (g.fields.map (·.binderSort)))]

structure Artifact where
  paper : String
  sorts : List String
  constructors : List ConstructorLayout
  proofArities : List Nat
  metered : Bool := false
  rootOnly : Bool := false
  receipts : ReceiptLayout := {}

def binderSorts (constructors : List ConstructorLayout) : List Nat :=
  (constructors.flatMap fun g => g.fields.filterMap (·.binderSort)).eraseDups

def externalSort : List Nat → Option Nat
  | [sort] => some sort
  | _ => none

instance : ToJson Artifact where
  toJson artifact := Json.mkObj [
    ("paper",toJson artifact.paper), ("sorts",toJson artifact.sorts),
    ("constructors",toJson artifact.constructors), ("proofArities",toJson artifact.proofArities),
    ("scopeSort",toJson (externalSort (binderSorts artifact.constructors))),
    ("metered",toJson artifact.metered), ("rootOnly",toJson artifact.rootOnly),
    ("receiptLayout",toJson artifact.receipts)]

def ctorSymbol (i : Nat) : String := s!"PcCtor{i}"
def sortSymbol (i : Nat) : String := s!"PcSort{i}"
private def modeSymbol (i : Nat) : String := s!"PcMode{i}"
def proofSymbol (i : Nat) : String := guestProofTag i
private def portSymbol (ctor port : Nat) : String := constructorPortTag ctor port

def form (head : String) (fields : List String) : String :=
  "(" ++ String.intercalate " " (head :: fields) ++ ")"

def term (head : String) (fields : List String) : String :=
  if fields.isEmpty then head else form head fields

def abstraction (body : String) : String := form "x." [form body ["x"]]

def binds : TermParam → Bool
  | .abstractionNamed .. | .multiAbstractionNamed .. => true
  | _ => false

def field (param : TermParam) (name : String) : String :=
  if binds param then abstraction name else name

def rule (label : String) (premises : List String) (conclusion : String) : String :=
  form "infer" ([label] ++ premises ++ ["---",conclusion])

def index (names : List String) (label role : String) : Except String Nat :=
  match names.idxOf? label with
  | some i => .ok i
  | none => .error s!"unrecognized {role} {label}"

def sortNames (l : LanguageDef.Source) : List String := l.types.map TypeDecl.name

def sortToken (l : LanguageDef.Source) (sort : String) : Except String String :=
  sortSymbol <$> index (sortNames l) sort "sort"

-- The original one-rule lambda receipts are also consumed by the typed replay.
def legacyBeta (p : LanguageDef.Source) : Option EvaluationLocalWords.Beta.Names := do
  let [rule] := p.rewrites | none
  let beta ← EvaluationLocalWords.Beta.read rule
  let app ← p.terms.find? (·.label == beta.application)
  let lam ← p.terms.find? (·.label == beta.abstraction)
  guard (app.category == lam.category)
  let [.simple _ (.base left), .simple _ (.base right)] := app.params | none
  let [.abstractionNamed _ _ (.base body)] := lam.params | none
  guard (left == app.category && right == app.category && body == app.category)
  return beta

def hasBinders (p : LanguageDef.Source) : Bool :=
  p.terms.any fun g => g.params.any binds

def scopedPort (g : GrammarRule) (name : String) : Except String (Port g) := do
  let some i := namedSlot g.params name | throw s!"{g.label}.{name}: expected a unique named port"
  let some ⟨_, .base sort⟩ := Source.PortScopes.read? (g.params.get i)
    | throw s!"{g.label}.{name}: expected a base result sort"
  return ⟨i,sort⟩

def constructorMap {A : Type} (l : LanguageDef.Source) (capture : String → Except String A)
    (constructor : Nat → List A → A) (pattern : Pattern) : Except String A :=
  match pattern with
  | .fvar name => capture name
  | .apply head args => do
    let i ← index (l.terms.map GrammarRule.label) head "constructor"
    let children ← args.attach.mapM fun child => constructorMap l capture constructor child.val
    return constructor i children
  | _ => .error "a paper constructor clause requires first-order terms"
termination_by sizeOf pattern
decreasing_by
  have lt := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

def encode (l : LanguageDef.Source) (captures : List String) : Pattern → Except String String :=
  constructorMap l (fun name => do return s!"$g{← index captures name "capture"}")
    (fun i => term (ctorSymbol i))

abbrev rootGroups := Queries.Ordered.RootMenuFrontier.premisedGroups

private def probeRoot (l : LanguageDef.Source) : List Nat → Bool
  | first :: later =>
    let direct := fun i => l.rewrites[i]?.any (·.premises.isEmpty)
    !direct first && later.any direct
  | [] => false

private def emitDeclaration (l : LanguageDef.Source) (ordinal : Nat) (r : RewriteRule)
    (groups : Std.HashMap String (List Nat))
    (clause : String → String → List String → Except String String) : Except String (List String) := do
  let step ← clause (guestRuleLabel ordinal) "guest-step" []
  let arms := match r.left with
    | .apply head _ => groups.getD head []
    | _ => []
  if arms.length ≤ 1 then return [step]
  let selected ← clause s!"guest-arm-{ordinal}" "guest-arm" [proofSymbol ordinal]
  if r.premises.isEmpty && probeRoot l arms then
    return [step,selected,← clause s!"guest-direct-{ordinal}" "guest-direct" []]
  return [step,selected]

@[no_expose] def emitGuest (l : LanguageDef.Source) (ordinal : Nat) (arm : ClosedPremises.Arm)
    (groups : Std.HashMap String (List Nat)) : Except String (List String) := do
  let r := arm.rule
  let captures := (freeVars r.left ++ arm.qs.flatMap (fun q => q.input :: freeVars q.target) ++ freeVars r.right).eraseDups
  let input ← encode l captures r.left
  let output ← encode l captures r.right
  let asks ← arm.qs.zipIdx.mapM fun (q,i) => do
    let subject ← encode l captures (.fvar q.input)
    let target ← encode l captures q.target
    return form "guest-step" [subject,target,s!"$r{i}"]
  let receipt := term (proofSymbol ordinal) ((List.range arm.qs.length).map fun i => s!"$r{i}")
  emitDeclaration l ordinal r groups fun label judgment selectors =>
    pure (rule label asks (form judgment (selectors ++ [input,output,receipt])))

private def readyName (mode : Nat) : String := s!"ready-{mode}"

private def evaluationName (main mode : Nat) : String :=
  if main == mode then "evaluate" else s!"evaluate-{mode}"

private def emitValue (g : GrammarRule) (mode i : Nat) (needed : List Nat) : Except String String := do
  let args := g.params.zipIdx.map fun (param,j) => field param s!"$d{j}"
  let checks ← needed.mapM fun j => do
    let some input := args[j]? | throw s!"{g.label}: value premise has no field at position {j}"
    if g.params[j]?.any binds then throw s!"{g.label}: value grammar on a binder field requires scope qualification"
    return form (readyName mode) [input]
  return rule s!"value-{mode}-{i}" checks (form (readyName mode) [term (ctorSymbol i) args])

def readyFields (strategy : EvaluationLocalWords.Resolved) (head : String) : Option (List Nat) :=
  match strategy.values with
  | none => some []
  | some code => code.fields head

structure Emitter where
  presentation : LanguageDef.Source
  modes : List String
  main : Nat
  mode : Nat
  ctor : Nat
  sort : String
  budgeted : Bool

private structure Segment (g : GrammarRule) where
  entry : String
  inputs : List String
  start : Nat
  fields : Fin g.params.length → String
  fuel : String := "$fuel"
  calls : Array String := #[]
  visits : Array (String × String) := #[]

private def Emitter.subject (writer : Emitter) {g : GrammarRule} (fields : Fin g.params.length → String) : String :=
  term (ctorSymbol writer.ctor) (List.ofFn fun i => field (g.params.get i) (fields i))

private def Emitter.stage (writer : Emitter) (next : Nat) : String :=
  s!"PcStage{writer.mode}_{writer.ctor}_{next}"

private def Emitter.inputs (writer : Emitter) (fuel : String) (fields : List String) : List String :=
  if writer.budgeted then fuel :: fields else fields

private def Emitter.outputs (writer : Emitter) (value history fuel status : String) : List String :=
  if writer.budgeted then [value,history,fuel,status] else [value,history]

private def startSegment (writer : Emitter) (g : GrammarRule) (stage : Nat) : Segment g :=
  let fields := fun j : Fin g.params.length => s!"$f{j.val}"
  let subject := writer.subject (g := g) fields
  if stage = 0 then
    { entry := evaluationName writer.main writer.mode, inputs := writer.inputs "$fuel" [writer.sort,subject],
      start := stage, fields := fields }
  else
    { entry := "resume-word", inputs := writer.inputs "$fuel" [writer.stage stage,subject],
      start := stage, fields := fields }

private def Segment.visit {g : GrammarRule} (block : Segment g) (writer : Emitter) (port : Port g)
    (mode : String) (instruction : Nat) (status : String := "PcDone") : Except String (Segment g) := do
  let sort ← sortToken writer.presentation port.sort
  let sub ← index writer.modes mode "subsidiary strategy"
  let value := s!"$v{instruction}"
  let evidence := s!"$h{instruction}"
  let remaining := s!"$fuel{instruction}"
  let name := evaluationName writer.main sub
  let subject := block.fields port.index
  let usesBinder := binds (g.params.get port.index)
  let invoke := fun t v h => form name (writer.inputs block.fuel [sort,t] ++ writer.outputs v h remaining status)
  let ask := if usesBinder then
    form "fresh" ["$local",invoke (form subject ["$local"]) (form value ["$local"]) (form evidence ["$local"])]
    else invoke subject value evidence
  return { block with
    fields := Function.update block.fields port.index value
    fuel := remaining
    calls := block.calls.push ask
    visits := block.visits.push (portSymbol writer.ctor port.index.val,if usesBinder then abstraction evidence else evidence) }

private def Segment.finish {g : GrammarRule} (block : Segment g) (writer : Emitter)
    (name : String) (premises : List String) (value evidence fuel status : String) : String :=
  let history := block.visits.toList.foldr (fun visit rest => form "PcVisit" [visit.1,visit.2,rest]) evidence
  rule s!"evaluate-{writer.mode}-{writer.ctor}-{block.start}-{name}" (block.calls.toList ++ premises)
    (form block.entry (block.inputs ++ writer.outputs value history fuel status))

private def visitCut (writer : Emitter) {g : GrammarRule} (block : Segment g) (port : Port g) (mode : String)
    (instruction : Nat) : Except String (List String) := do
  if !writer.budgeted then return []
  let stopped ← block.visit writer port mode instruction "PcPending"
  let redex := field (g.params.get port.index) (stopped.fields port.index)
  return [stopped.finish writer s!"visit-cut-{instruction}" [] redex "PcEnd" stopped.fuel "PcPending"]

private def resumeSegment (writer : Emitter) {g : GrammarRule} (block : Segment g) (next : Nat)
    (last : Bool) (name : String) (premises : List String) : String :=
  let subject := writer.subject (g := g) block.fields
  if last then
    block.finish writer name (premises ++ [form (readyName writer.mode) [subject]]) subject "PcEnd" block.fuel "PcDone"
  else
    let resume := form "resume-word" (writer.inputs block.fuel [writer.stage next,subject] ++
      writer.outputs "$answer" "$tail" "$remaining" "$status")
    block.finish writer name (premises ++ [resume]) "$answer" "$tail" "$remaining" "$status"

structure Visit (g : GrammarRule) where
  port : Port g
  mode : String
  index : Nat

structure Guard (g : GrammarRule) where
  probe : Port g
  head : String
  positive : Bool
  visit : Visit g
  last : Bool

inductive GuardArm where
  | cut | taken | skipped

inductive BodyEnd (g : GrammarRule) where
  | value
  | visitCut (visit : Visit g)
  | rootCut
  | rootHit
  | rootMiss (next : Nat) (last : Bool)
  | guarded (guard : Guard g) (arm : GuardArm)

structure BodyPlan (g : GrammarRule) where
  start : Nat
  visits : List (Visit g)
  finish : BodyEnd g

/-- A clause executes one straight-line prefix followed by its selected
control branch. Conditional suffixes get their own private requests. -/
def planWord {g : GrammarRule} (metered : Bool) :
    List (Instruction g) → Nat → Nat → List (Visit g) → List (BodyPlan g)
  | [],_,start,visits => [⟨start,visits.reverse,.value⟩]
  | .visit port mode :: rest,j,start,visits =>
    let visit : Visit g := ⟨port,mode,j⟩
    let cut := if metered then [⟨start,visits.reverse,.visitCut visit⟩] else []
    cut ++ planWord metered rest (j+1) start (visit :: visits)
  | .root :: rest,j,start,visits =>
    let prefix_ := visits.reverse
    let cut := if metered then [⟨start,prefix_,.rootCut⟩] else []
    let tails := if rest.isEmpty then [] else planWord metered rest (j+1) (j+1) []
    cut ++ [⟨start,prefix_,.rootHit⟩,⟨start,prefix_,.rootMiss (j+1) rest.isEmpty⟩] ++ tails
  | .guard probe head positive port mode :: rest,j,start,visits =>
    let guard : Guard g := ⟨probe,head,positive,⟨port,mode,j⟩,rest.isEmpty⟩
    let branch := fun arm => (⟨start,visits.reverse,.guarded guard arm⟩ : BodyPlan g)
    let cut := if metered then [branch .cut] else []
    let tails := if rest.isEmpty then [] else planWord metered rest (j+1) (j+1) []
    cut ++ [branch .taken,branch .skipped] ++ tails

def instructions (p : EvaluationLocalWords.Strategies) (withBinders : Bool)
    (mode : String) (g : GrammarRule) : Except String (List (Instruction g)) := do
  let word := p.word mode (.apply g.label [])
  if withBinders then word.mapM (readInstructionWith (scopedPort g) mode) else readWord g mode word

def bodyPlans (p : EvaluationLocalWords.Strategies) (withBinders metered : Bool)
    (mode : String) (g : GrammarRule) : Except String (List (BodyPlan g)) := do
  return planWord metered (← instructions p withBinders mode g) 0 0 []

def meteredPlans (p : EvaluationLocalWords.Program) (mode : String) (g : GrammarRule) :
    Except String (List (BodyPlan g)) :=
  bodyPlans p.strategies (hasBinders p.presentation) true mode g

private def emitPlan (writer : Emitter) {g : GrammarRule} (plan : BodyPlan g) :
    Except String (List String) := do
  let block ← plan.visits.foldlM (fun block visit => block.visit writer visit.port visit.mode visit.index)
    (startSegment writer g plan.start)
  match plan.finish with
  | .value => pure [resumeSegment writer block 0 true "value" []]
  | .visitCut visit => visitCut writer block visit.port visit.mode visit.index
  | .rootHit =>
    let subject := writer.subject (g := g) block.fields
    let debit := if writer.budgeted then [form "debit" [block.fuel,"$left"]] else []
    let hit := block.finish writer "hit"
      (debit ++ [form "guest-step" [subject,"$changed","$proof"],
        form (evaluationName writer.main writer.mode) (writer.inputs "$left" [writer.sort,"$changed"] ++
          writer.outputs "$answer" "$tail" "$remaining" "$status")])
      "$answer" (form "PcRoot" ["$proof","$tail"]) "$remaining" "$status"
    pure [hit]
  | .rootCut =>
    let subject := writer.subject (g := g) block.fields
    pure [block.finish writer "guest-cut" [form "check" [form "=" [block.fuel,"0"]],
      form "guest-step" [subject,"$_changed","$_proof"]] subject "PcEnd" block.fuel "PcPending"]
  | .rootMiss next last =>
    let subject := writer.subject (g := g) block.fields
    pure [resumeSegment writer block next last "miss" [form "closed-miss" [subject]]]
  | .guarded guard arm =>
    if binds (g.params.get guard.probe.index) then throw s!"{g.label}: a guard under a binder requires scope qualification"
    let wanted ← index (writer.presentation.terms.map GrammarRule.label) guard.head "guard constructor"
    let tests := block.calls.push (form "constructor-head" [block.fields guard.probe.index,"$tested"])
    let tested := fun yes =>
      let check := form "check" [form (if yes == guard.positive then "=" else "/=") ["$tested",ctorSymbol wanted]]
      {block with calls := tests.push check}
    let v := guard.visit
    match arm with
    | .cut => visitCut writer (tested true) v.port v.mode v.index
    | .taken =>
      let visit ← (tested true).visit writer v.port v.mode v.index
      pure [resumeSegment writer visit (v.index+1) guard.last "guard-hit" []]
    | .skipped => pure [resumeSegment writer (tested false) (v.index+1) guard.last "guard-skip" []]

@[no_expose] def emitStrategy (p : EvaluationLocalWords.Strategies) (withBinders metered : Bool)
    (main i modeId : Nat) (g : GrammarRule) (sortId : Nat) (mode : String)
    (strategy : EvaluationLocalWords.Resolved) : Except String (List String) := do
  let writer : Emitter := ⟨p.presentation,p.catalogue.map Prod.fst,main,modeId,i,sortSymbol sortId,metered⟩
  let branches ← List.flatten <$> (← bodyPlans p withBinders metered mode g).mapM (emitPlan writer)
  let clauses ← match readyFields strategy g.label with
    | none => pure branches
    | some needs => do
      let value ← emitValue g modeId i needs
      pure (value :: branches)
  return clauses

private def emitBinderSort (names : List String) (port : String) :
    Source.PortScopes.Binders → Except String (Option Nat)
  | .fixed [] => pure none
  | .fixed [.base domain] => do
    let sort ← index names domain "binder sort"
    return some sort
  | _ => throw s!"{port}: the native observer requires an ordinary field or one base-sort binder"

@[no_expose] def emitField (names : List String) (head : String) (field : TermParam) : Except String FieldLayout := do
  let port := s!"{head}.{field.bodyName}"
  let some ⟨binders,.base result⟩ := Source.PortScopes.read? field
    | throw s!"{port}: the native observer requires a base result sort"
  let sort ← index names result "field sort"
  let binder ← emitBinderSort names port binders
  return ⟨sort,binder⟩

def emitLayout (p : EvaluationLocalWords.Strategies) (g : GrammarRule) : Except String ConstructorLayout := do
  let names := sortNames p.presentation
  let sortId ← index names g.category "sort"
  let layout ← g.params.mapM (emitField names g.label)
  return ⟨g.label,sortId,layout⟩

private def emitConstructor (p : EvaluationLocalWords.Strategies)
    (main i : Nat) (headTests metered withBinders : Bool) (g : GrammarRule) :
    Except String (List String) := do
  let sortId ← index (sortNames p.presentation) g.category "sort"
  let clauses ← p.catalogue.zipIdx.mapM fun ((mode,strategy),id) =>
    emitStrategy p withBinders metered main i id g sortId mode strategy
  let fields := g.params.zipIdx.map fun (param,j) => field param s!"$f{j}"
  let head := if headTests then
    [rule s!"constructor-head-{i}" [] (form "constructor-head"
      [term (ctorSymbol i) fields,ctorSymbol i])]
    else []
  return head ++ clauses.flatten

def testsHead (word : Word) : Bool := word.any fun item =>
  match item with | .guarded .. => true | _ => false

private def needsSuffix : Word → Bool
  | .root :: _ :: _ | .guarded _ _ _ :: _ :: _ => true
  | _ :: rest => needsSuffix rest
  | [] => false

def variablePatterns (nativeNames : Bool) : List (String × String × List String) :=
  let encoded := ["PcFree","PcAmbient","fv"].map fun head => (head,form head ["$name"],[])
  let plain := if nativeNames then [("name","$name",["(check (kind $name name))"])] else []
  encoded ++ plain

private def variableClauses (p : EvaluationLocalWords.Strategies) (main : Nat) (domains : List Nat)
    (nativeNames : Bool) : List String :=
  if domains.isEmpty then [] else
  (variablePatterns nativeNames).flatMap fun (head,subject,guards) =>
    let headRule := rule s!"head-{head}" guards (form "constructor-head" [subject,"PcVariable"])
    headRule :: (domains.flatMap fun sort => p.catalogue.zipIdx.filterMap fun ((_,strategy),id) =>
      if strategy.values.isNone then some (rule s!"variable-{id}-{sort}-{head}" guards
        (form (evaluationName main id) ["$fuel",sortSymbol sort,subject,subject,"PcEnd","$fuel","PcDone"]))
      else none)

@[no_expose] def rootClauses (presentation : LanguageDef.Source) (withBinders : Bool)
    (groups : Std.HashMap String (List Nat)) (joinGroups : Std.HashMap String (List Nat) := {})
    (requireDescent : Bool := true) (relations : List LogicRelationDecl := []) :
    Except String (List String × List Nat × List RewriteOrigin) := do
  if withBinders then
    if let some beta := legacyBeta presentation then
      let roots ← presentation.rewrites.zipIdx.mapM fun (source,i) => do
        let plan ← Source.ScopedRootRules.compile presentation source
        return (← plan.paperWithReceipt i "PcBeta" [beta.body,beta.arg],
          (⟨guestRuleLabel i,source.name,0⟩ : RewriteOrigin))
      return (roots.map Prod.fst,[],roots.map Prod.snd)
    else
      let roots ← presentation.rewrites.zipIdx.mapM fun (source,i) => do
        let plan ← Source.ScopedPremises.compile presentation source requireDescent relations
        let clauses ← emitDeclaration presentation i source groups fun label judgment selectors =>
          pure (plan.paper i label judgment selectors)
        let origin : RewriteOrigin := ⟨guestRuleLabel i,source.name,plan.calls.length⟩
        let join := match source.left with
          | .apply head _ =>
            match joinGroups.getD head [] with
            | [] => []
            | [_] => plan.joinPaper i true
            | _ => plan.joinPaper i false
          | _ => []
        return (clauses ++ join,plan.width,origin)
      return (roots.flatMap Prod.fst,roots.map (·.2.1),roots.map (·.2.2))
  else
    let source ← ClosedPremises.SourceTyping.check presentation
    let roots ← source.program.arms.zipIdx.mapM fun (arm,i) => do
      let origin : RewriteOrigin := ⟨guestRuleLabel i,arm.rule.name,arm.qs.length⟩
      return (← emitGuest presentation i arm groups,origin)
    return (roots.flatMap Prod.fst,source.program.arms.map (·.qs.length),roots.map Prod.snd)

/-- A root-only observer can identify a machine point by the current
term. All constructor words either return or attempt a root step. -/
def rootOnly (p : EvaluationLocalWords.Strategies) (mode : String) : Bool :=
  (p.catalogue.lookup mode).any fun declaration => declaration.rows.all fun (_,word) =>
    match word with
    | [] | [.root] => true
    | _ => false

private def withJoinPlan (presentation : LanguageDef.Source) (ordered : Bool) : Bool :=
  ordered && hasBinders presentation && presentation.rewrites.any fun r => !r.premises.isEmpty

private def armSpine (arms : List Nat) : String :=
  arms.foldr (fun i tail => form "PcArms" [proofSymbol i,tail]) "PcEnd"

private def emitGuestRosters (presentation : LanguageDef.Source) (groups : Std.HashMap String (List Nat)) : List String :=
  presentation.terms.zipIdx.filterMap fun (g,i) =>
    let arms := groups.getD g.label []
    if arms.length < 2 then none else
      let subject := term (ctorSymbol i) ((List.range g.params.length).map fun j => s!"$_field{j}")
      some (rule s!"guest-roster-{i}" [] (form "guest-roster" [subject,armSpine arms]))

private structure PaperProgram where
  text : String
  proofArities : List Nat
  metered : Bool
  rootOnly : Bool
  receipts : ReceiptLayout

private def neutralSorts (presentation : LanguageDef.Source) : List Nat :=
  (presentation.terms.flatMap fun constructor => constructor.params.filterMap fun parameter =>
    match Source.PortScopes.read? parameter with
    | some ⟨.fixed [.base domain], _⟩ => (sortNames presentation).idxOf? domain
    | _ => none).eraseDups

private def compilePaper (p : EvaluationLocalWords.Strategies) (mode : String)
    (meterFirstOrder withRootArms deriveAbsence : Bool) : Except String PaperProgram := do
  let withBinders := hasBinders p.presentation
  let metered := withBinders || meterFirstOrder
  let withJoin := withJoinPlan p.presentation withRootArms
  let groups := if withRootArms && !withJoin then rootGroups p.presentation else {}
  let joinGroups := if withJoin then Queries.Ordered.RootMenuFrontier.declarationGroups p.presentation.rewrites.zipIdx
    else {}
  let rosters := emitGuestRosters p.presentation joinGroups
  let (roots,arities,rewrites) ← rootClauses p.presentation (withBinders || deriveAbsence)
    groups joinGroups (requireDescent := !deriveAbsence)
  let modes := p.catalogue.map Prod.fst
  unless modes.Nodup do throw "the resolved catalogue contains duplicate strategy names"
  let main ← index modes mode "strategy"
  let words := p.catalogue.flatMap fun entry => entry.2.rows.map Prod.snd
  let headTests := words.any testsHead
  let bodies ← p.presentation.terms.zipIdx.mapM fun (g,i) =>
    emitConstructor p main i headTests metered withBinders g
  let meter := if metered then ["(mode debit (in $fuel) (out $left))",
    "(infer debit-unlimited --- (debit PcUnlimited PcUnlimited))",
    "(infer debit-positive --- (debit (s $left) $left))"] else []
  let inputs := fun args => form "in" (if metered then "$fuel" :: args else args)
  let outputs := form "out" (["$value","$history"] ++ if metered then ["$left","$status"] else [])
  let direct := groups.toList.any fun (_,arms) => probeRoot p.presentation arms
  let step := "(mode guest-step (in $subject) (out $changed $proof))"
  let rootsPrelude := if deriveAbsence then [step, "(mode closed-miss (in $subject))",
      "(infer completed-root-miss (absent (guest-step $subject)) --- (closed-miss $subject))"]
    else ["(host-rel closed-miss 1)", step]
  let prelude := ["(space set)"] ++ rootsPrelude ++
    (if groups.toList.any (fun (_,arms) => arms.length > 1) then
      ["(mode guest-arm (in $declaration $subject) (out $changed $proof))"] else []) ++
    (if direct then ["(mode guest-direct (in $subject) (out $changed $proof))"] else []) ++
    (if withJoin then ["(mode guest-roster (in $subject) (out $arms))",
      "(mode guest-fill (in $frame $replies) (out $changed $proof))"] else []) ++
    (if rosters.isEmpty then [] else ["(mode guest-plan (in $arm $subject) (out $plan))"]) ++
    meter ++
    (if withBinders then ["(native-binder lam)"] else []) ++
    (if headTests || withBinders then ["(mode constructor-head (in $subject) (out $head))"] else []) ++
    (if words.any needsSuffix then [form "mode" ["resume-word",inputs ["$stage","$subject"],outputs]] else [])
  let calls := (List.range modes.length).flatMap fun id =>
    [form "mode" [readyName id,"(in $subject)"],
     form "mode" [evaluationName main id,inputs ["$sort","$subject"],outputs]]
  let neutralClauses := variableClauses p main (neutralSorts p.presentation) deriveAbsence
  let text := String.intercalate "\n" (prelude ++ calls ++ roots ++ rosters ++ bodies.flatten ++ neutralClauses) ++ "\n"
  return ⟨text,arities,metered,
    metered && !withBinders && rootOnly p mode,
    { ports := p.presentation.terms.map fun g => g.params.map TermParam.bodyName, rewrites }⟩

private theorem compilePaper_ports {p : EvaluationLocalWords.Strategies} {mode : String}
    {metered partitioned deriveAbsence : Bool} {output : PaperProgram}
    (read : compilePaper p mode metered partitioned deriveAbsence = .ok output) :
    output.receipts.ports = p.presentation.terms.map (fun g => g.params.map TermParam.bodyName) := by
  unfold compilePaper at read
  simp only [bind, Except.bind, throw, pure, Except.pure] at read
  split at read
  next => contradiction
  next =>
    split at read
    · split at read
      next => contradiction
      next =>
        split at read
        next => contradiction
        next => cases read; rfl
    · contradiction

@[no_expose] def compileWithRootArms (p : EvaluationLocalWords.Strategies) (mode : String)
    (meterFirstOrder withRootArms : Bool) (deriveAbsence : Bool := false) : Except String Artifact := do
  let paper ← compilePaper p mode meterFirstOrder withRootArms deriveAbsence
  let constructors ← p.presentation.terms.mapM (emitLayout p)
  return ⟨paper.text,sortNames p.presentation,constructors,paper.proofArities,paper.metered,paper.rootOnly,
    paper.receipts⟩

/-- Resolve the declaration before emitting the rules. Rule ordinals and
constructor identifiers are those of the source presentation. Each use
of a returned proof is recorded at its own premise port. -/
def compile (p : EvaluationLocalWords.Program) (mode : String) (meterFirstOrder : Bool := false) :
    Except String Artifact :=
  compileWithRootArms p.strategies mode meterFirstOrder false

/-- A word is data. The field positions and subsidiary strategy names
have already been resolved against the authored declarations. -/
private def emitWord (p : EvaluationLocalWords.Strategies) (mode : String) (modeId constructorId : Nat)
    (g : GrammarRule) : Except String String := do
  let visit := fun (port : Port g) sub => do
    let target ← index (p.catalogue.map Prod.fst) sub "subsidiary strategy"
    let sort ← sortToken p.presentation port.sort
    return form "PcVisitField" [portSymbol constructorId port.index.val,modeSymbol target,sort]
  let items ← (← instructions p true mode g).mapM fun item =>
    match item with
    | .root => pure "PcTryRoot"
    | .visit port sub => visit port sub
    | .guard probe head positive port sub => do
      let tag ← index (p.presentation.terms.map GrammarRule.label) head "guard constructor"
      return form "PcGuardField" [portSymbol constructorId probe.index.val,ctorSymbol tag,
        if positive then "PcYes" else "PcNo", ← visit port sub]
  let word := items.foldr (fun item rest => form "PcWord" [item,rest]) "PcEnd"
  let sort ← sortToken p.presentation g.category
  return rule s!"word-{modeId}-{constructorId}" []
    (form "strategy-word" [modeSymbol modeId,sort,ctorSymbol constructorId,word])

private def emitFields (constructorId : Nat) (g : GrammarRule) : List String :=
  let arguments := (List.range g.params.length).map fun i => s!"$field{i}"
  let subject := term (ctorSymbol constructorId) arguments
  let head := rule s!"constructor-head-{constructorId}" []
    (form "constructor-head" [subject,ctorSymbol constructorId])
  head :: g.params.zipIdx.map fun (parameter,i) =>
    let focus := form (if binds parameter then "PcScopedField" else "PcField") [arguments[i]!]
    let place := form "hole." [term (ctorSymbol constructorId) (arguments.set i "hole")]
    rule s!"field-{constructorId}-{i}" []
      (form "local-field" [portSymbol constructorId i,subject,focus,place])

/-- Every root attempt is settled by the scoped judgment that supplies
its candidate occurrences. The interpreter reads the selected word and
its field contexts as declarations. The supplied extensional relations
are interpreted by the atoms of the current read space. -/
@[no_expose] def compileInterpreted (p : EvaluationLocalWords.Strategies) (mode : String)
    (relations : List LogicRelationDecl := []) : Except String String := do
  let language := p.presentation
  unless language.equations.isEmpty && !language.hasAlgebraDeclarations && !language.usesCollection .hashBag do
    throw s!"{p.presentation.name}: root evaluation needs a declared equation interpretation"
  unless (p.catalogue.map Prod.fst).Nodup do throw "the resolved catalogue contains duplicate strategy names"
  let main ← index (p.catalogue.map Prod.fst) mode "strategy"
  let (roots,_,_) ← rootClauses p.presentation true {} {} (requireDescent := false) relations
  let constructors := p.presentation.terms.zipIdx
  let mut declarations := constructors.flatMap fun (g,i) => emitFields i g
  for ((key,strategy),id) in p.catalogue.zipIdx do
    declarations := declarations ++ [form "mode" [readyName id,"(in $subject)"],
      rule s!"strategy-ready-{id}" [form (readyName id) ["$subject"]]
        (form "strategy-ready" [modeSymbol id,"$subject"])]
    for (g,i) in constructors do
      declarations := declarations ++ [← emitWord p key id i g]
      if let some fields := readyFields strategy g.label then
        declarations := declarations ++ [← emitValue g id i fields]
  let neutrals := (neutralSorts p.presentation).flatMap fun sort =>
    [rule s!"external-neutral-{sort}" []
      (form "strategy-neutral" [sortSymbol sort,"(PcFree $_name)"]),
     rule s!"opened-neutral-{sort}" ["(check (kind $name name))"]
      (form "strategy-neutral" [sortSymbol sort,"$name"])]
  let interface := ["(mode evaluate (in $fuel $sort $subject) (out $value $history $left $status))",
    rule "evaluate-entry" [form "strategy-run" [modeSymbol main,"$fuel","$sort","$subject","$value","$history","$left","$status"]]
      "(evaluate $fuel $sort $subject $value $history $left $status)"]
  let prelude := ["(space set)", "(native-binder lam)",
    "(signature (carrier args PcVector) (carrier set set))",
    "(host-rel set-of (in $set) (out $canonical))", "(host-rel union-of (in $left $right) (out $union))",
    "(mode guest-step (in $subject) (out $changed $proof))"]
  return String.intercalate "\n" (prelude ++ [LocalStrategyPaper.rules] ++ interface ++ roots ++
    declarations ++ neutrals) ++ "\n"

private def callEntry (mode : Nat) (sort subject : String) : String :=
  form "PcCallEntry" [modeSymbol mode,sort,subject]

private def callSuffix (writer : Emitter) (phase : Nat) (subject : String) : String :=
  form "PcCallSuffix" [writer.stage phase,subject]

private def callOperand (writer : Emitter) {g : GrammarRule} (state : Segment g) (phase : Nat)
    (port : Port g) (mode : String) : Except String (String × String) := do
  let childMode ← index writer.modes mode "subsidiary strategy"
  let sort ← sortToken writer.presentation port.sort
  let parameter := g.params.get port.index
  let operand := field parameter (state.fields port.index)
  let child := if binds parameter then form "PcCallOpen" [modeSymbol childMode,sort,operand]
    else callEntry childMode sort operand
  return (child,form "PcCallFrame" [writer.stage (phase+1),writer.subject (g := g) state.fields])

private def summaryPrelude (main : Nat) (withVisits withScopes : Bool) : List String := [
  "(mode must-seed (in $sort $subject) (out $key))",
  "(mode must-offer (in $key) (out $offer))",
  "(mode must-return (in $key) (out $value))",
  "(mode must-links (in $key) (out $kind $item))",
  rule "must-entry" [] (form "must-seed" ["$sort","$subject",callEntry main "$sort" "$subject"]),
  "(infer must-return-value (must-offer $key (PcValue $value)) --- (must-return $key $value))",
  "(infer must-return-root (must-offer $key (PcNext $next)) (must-return $next $value) --- (must-return $key $value))",
  "(infer must-link-value (must-offer $key (PcValue $value)) --- (must-links $key PcAccept $value))",
  "(infer must-link-root (must-offer $key (PcNext $next)) --- (must-links $key PcNeed $next))"
  ] ++ (if withVisits then [
    "(mode must-plug (in $frame $value) (out $key))",
    "(infer must-return-field (must-offer $key (PcOperand $child $frame)) (must-return $child $v) (must-plug $frame $v $rest) (must-return $rest $value) --- (must-return $key $value))",
    "(infer must-link-field (must-offer $key (PcOperand $child $_frame)) --- (must-links $key PcNeed $child))",
    "(infer must-link-resume (must-offer $key (PcOperand $child $frame)) (must-return $child $v) (must-plug $frame $v $rest) --- (must-links $key PcNeed $rest))"
  ] else []) ++ if withScopes && withVisits then [
    "(mode call-scope-use (in $binder) (out $use))",
    "(infer call-scope-constant (check (= ($body PcScopeProbeA) ($body PcScopeProbeB))) --- (call-scope-use (x. ($body x)) (PcConstant ($body PcScopeProbeA))))",
    "(infer call-scope-dependent (check (/= ($body PcScopeProbeA) ($body PcScopeProbeB))) --- (call-scope-use (x. ($body x)) PcDependent))",
    "(infer must-return-open-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-return (PcCallEntry $mode $sort $plain) $val) --- (must-return (PcCallOpen $mode $sort (x. ($body x))) (x. $val)))",
    "(infer must-link-open-value-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-links (PcCallEntry $mode $sort $plain) PcAccept $val) --- (must-links (PcCallOpen $mode $sort (x. ($body x))) PcAccept (x. $val)))",
    "(infer must-link-open-next-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-links (PcCallEntry $mode $sort $plain) PcNeed $next) --- (must-links (PcCallOpen $mode $sort (x. ($body x))) PcNeed (PcCallScope (x. $next))))",
    "(infer must-return-scope-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-return $plain $val) --- (must-return (PcCallScope (x. ($body x))) (x. $val)))",
    "(infer must-link-scope-value-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-links $plain PcAccept $val) --- (must-links (PcCallScope (x. ($body x))) PcAccept (x. $val)))",
    "(infer must-link-scope-next-constant (call-scope-use (x. ($body x)) (PcConstant $plain)) (must-links $plain PcNeed $next) --- (must-links (PcCallScope (x. ($body x))) PcNeed (PcCallScope (x. $next))))",
    "(infer must-return-open (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-return (PcCallEntry $mode $sort ($body $p)) ($val $p))) --- (must-return (PcCallOpen $mode $sort (x. ($body x))) (x. ($val x))))",
    "(infer must-link-open-value (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-links (PcCallEntry $mode $sort ($body $p)) PcAccept ($val $p))) --- (must-links (PcCallOpen $mode $sort (x. ($body x))) PcAccept (x. ($val x))))",
    "(infer must-link-open-next (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-links (PcCallEntry $mode $sort ($body $p)) PcNeed ($next $p))) --- (must-links (PcCallOpen $mode $sort (x. ($body x))) PcNeed (PcCallScope (x. ($next x)))))",
    "(infer must-return-scope (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-return ($body $p) ($val $p))) --- (must-return (PcCallScope (x. ($body x))) (x. ($val x))))",
    "(infer must-link-scope-value (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-links ($body $p) PcAccept ($val $p))) --- (must-links (PcCallScope (x. ($body x))) PcAccept (x. ($val x))))",
    "(infer must-link-scope-next (call-scope-use (x. ($body x)) PcDependent) (fresh $p (must-links ($body $p) PcNeed ($next $p))) --- (must-links (PcCallScope (x. ($body x))) PcNeed (PcCallScope (x. ($next x)))))"
  ] else []

private def wordOfferPrelude (visits : Bool) : List String :=
  ["(mode word-offer (in $key) (out $offer))"] ++ if visits then [
    "(mode word-resume (in $frame $value) (out $key))",
    "(infer word-resume-return (must-plug $frame $value $rest) --- (word-resume $frame $value $rest))"
  ] else []

/-- Read the same instruction either as a private offer or as an edge in
the all-path summary. The latter can discharge a root menu inside its
own clause. -/
private def emitCallState (writer : Emitter) (g : GrammarRule) (phase : Nat) (withJoin : Bool)
    (instruction : Option (Instruction g)) (arms : List Nat) : Except String (List String) := do
  let state := startSegment writer g phase
  let subject := writer.subject (g := g) state.fields
  let key := if phase == 0 then callEntry writer.mode writer.sort subject else callSuffix writer phase subject
  let next := callSuffix writer (phase+1) subject
  let clause := fun prefix_ view label premises result => rule s!"{prefix_}-{writer.mode}-{writer.ctor}-{phase}-{label}"
    premises (form view [key,result])
  let summary := clause "must" "must-offer"
  let word := clause "offer" "word-offer"
  let skip := fun branch view label premises => branch label (premises ++ [form view [next,"$offered"]]) "$offered"
  let visit := fun (port : Port g) (mode : String) (tests : List String) => do
    let parameter := g.params.get port.index
    let (child,frame) ← callOperand writer state phase port mode
    let updated := writer.subject (g := g) (Function.update state.fields port.index "$returned")
    let resume := rule s!"must-plug-{writer.mode}-{writer.ctor}-{phase}" []
      (form "must-plug" [frame,field parameter "$returned",callSuffix writer (phase+1) updated])
    let direct := summary "field" tests (form "PcOperand" [child,frame])
    let offered := word "field" tests (form "PcDescend" [child,frame,portSymbol writer.ctor port.index])
    return [direct,resume,offered]
  match instruction with
  | none =>
    let checks := [form (readyName writer.mode) [subject]]
    let value := form "PcValue" [subject]
    return [summary "value" checks value,word "value" checks value]
  | some .root =>
    let direct := summary "root" [form "guest-step" [subject,"$changed","$_proof"]]
      (form "PcNext" [callEntry writer.mode writer.sort "$changed"])
    let miss := skip summary "must-offer" "miss" [form "closed-miss" [subject]]
    let subjectFields := [modeSymbol writer.mode,writer.sort,subject,next]
    let plan := if withJoin && !arms.isEmpty then form "PcTryJoin" subjectFields
      else match arms with
        | _ :: _ :: _ =>
          let tag := if probeRoot writer.presentation arms then "PcTryProbe" else "PcTryArms"
          form tag (subjectFields ++ [armSpine arms])
        | _ => form "PcTry" subjectFields
    let offered := word "root" [] plan
    return [direct,miss,offered]
  | some (.visit port mode) => visit port mode []
  | some (.guard probe head positive port mode) => do
    let wanted ← index (writer.presentation.terms.map GrammarRule.label) head "guard constructor"
    let read := form "constructor-head" [state.fields probe.index,"$tested"]
    let test := fun yes => form "check" [form (if yes == positive then "=" else "/=") ["$tested",ctorSymbol wanted]]
    let checks := [read,test false]
    return (← visit port mode [read,test true]) ++ [skip summary "must-offer" "guard-skip" checks,
      skip word "word-offer" "guard-skip" checks]

@[no_expose] def emitCallSummary (p : EvaluationLocalWords.Program) (main : Nat) (domains : List Nat)
    (withRootArms : Bool) :
    Except String (List String) := do
  let modes := p.catalogue.map Prod.fst
  let groups := if withRootArms then rootGroups p.presentation else {}
  let withJoin := withJoinPlan p.presentation withRootArms
  let visits := p.catalogue.any fun (_,declaration) => declaration.rows.any fun (_,word) => word.any fun item =>
    match item with | .field .. | .guarded .. => true | .root => false
  let branches ← p.presentation.terms.zipIdx.mapM fun (g,i) => do
    let sort ← sortToken p.presentation g.category
    let arms := groups.getD g.label []
    let blocks ← modes.zipIdx.mapM fun (mode,id) => do
      let word ← instructions p.strategies (!domains.isEmpty) mode g
      let writer : Emitter := ⟨p.presentation,modes,main,id,i,sort,false⟩
      List.flatten <$> ((word.map some ++ [none]).zipIdx.mapM fun (instruction,phase) =>
        emitCallState writer g phase withJoin instruction arms)
    return blocks.flatten
  let neutral := domains.flatMap fun sort => ["PcFree","PcAmbient","fv"].flatMap fun head =>
    p.catalogue.zipIdx.flatMap fun ((_,strategy),id) =>
      if strategy.values.isNone then
        let subject := form head ["$name"]
        let fields := [callEntry id (sortSymbol sort) subject,form "PcValue" [subject]]
        [rule s!"must-variable-{id}-{sort}-{head}" [] (form "must-offer" fields),
          rule s!"offer-variable-{id}-{sort}-{head}" [] (form "word-offer" fields)]
      else []
  return summaryPrelude main visits (!domains.isEmpty) ++ wordOfferPrelude visits ++
    branches.flatten ++ neutral

inductive RootMenus where
  | complete
  | partitioned

/-- Choose the delivery plan for native ordered menus. Both plans read
the same resolved word and compile the same root judgments. -/
def compileObservedUsing (p : EvaluationLocalWords.Program) (mode : String) (menus : RootMenus)
    (deriveAbsence : Bool := false) :
    Except String Artifact := do
  let withRootArms := match menus with | .complete => false | .partitioned => true
  let artifact ← compileWithRootArms p.strategies mode true withRootArms deriveAbsence
  let main ← index (p.catalogue.map Prod.fst) mode "strategy"
  let summary ← emitCallSummary p main (binderSorts artifact.constructors) withRootArms
  return { artifact with paper := artifact.paper ++ String.intercalate "\n" summary ++ "\n" }

/-- Both queries use the resolved words and the compiled guest service. The
universal query tables returned values without allocating a proof history. -/
def compileObserved (p : EvaluationLocalWords.Program) (mode : String) : Except String Artifact :=
  compileObservedUsing p mode .partitioned

-- A comparison can continue a stopped head. Its inner frame is the same
-- constructor occurrence and return port that the ordinary caller uses.
@[no_expose] def headPrelude (main : Nat) (visits : Bool) : List String := [
  "(mode head-observe (in $sort $subject) (out $end $trace))",
  "(mode head-offer (in $key) (out $offer))",
  "(mode head-reject (in $value))",
  "(mode head-run (in $key $frames $ifStopped) (out $end $trace))",
  "(mode head-back (in $sort $value $frames) (out $end $trace))",
  rule "head-start" [form "head-run" [callEntry main "$sort" "$subject","PcHeadHalt",
    form "PcHeadStopped" ["$sort","$subject","PcHeadHalt"],"$end","$trace"]]
    (form "head-observe" ["$sort","$subject","$end","$trace"]),
  "(infer head-return (head-offer $key (PcHeadDone $sort $value)) (head-back $sort $value $frames $end $trace) --- (head-run $key $frames $_ $end $trace))",
  "(infer head-blocked (head-offer $key PcHeadBlocked) --- (head-run $key $_ $ifStopped $ifStopped PcEnd))",
  "(infer head-contract (head-offer $key (PcHeadRoot $from (PcCallEntry $mode $sort $to) $proof)) (head-run (PcCallEntry $mode $sort $to) $frames (PcHeadStopped $sort $to $frames) $end $tail) --- (head-run $key $frames $_ $end (PcHeadFire $from $to $proof $frames $tail)))"
  ] ++ if visits then [
    "(infer head-descend (head-offer $key (PcOperand (PcCallEntry $mode $sort $subject) $frame)) (head-run (PcCallEntry $mode $sort $subject) (PcHeadFrame $frame $frames) (PcHeadStopped $sort $subject (PcHeadFrame $frame $frames)) $end $trace) --- (head-run $key $frames $_ $end $trace))",
    "(infer head-resume (must-plug $frame $value $next) (head-run $next $outer (PcHeadStopped $sort $value (PcHeadFrame $frame $outer)) $end $trace) --- (head-back $sort $value (PcHeadFrame $frame $outer) $end $trace))"
  ] else []

@[no_expose] def emitHeadState (writer : Emitter) (g : GrammarRule) (phase : Nat)
    (instruction : Option (Instruction g)) : Except String (List String × Option VisitOrigin) := do
  let state := startSegment writer g phase
  let subject := writer.subject (g := g) state.fields
  let key := if phase == 0 then callEntry writer.mode writer.sort subject else callSuffix writer phase subject
  let clause := fun label premises result => rule s!"head-{writer.ctor}-{phase}-{label}"
    premises (form "head-offer" [key,result])
  match instruction with
  | none =>
    return ([clause "value" [form (readyName writer.mode) [subject]] (form "PcHeadDone" [writer.sort,subject]),
      clause "stopped" [form "head-reject" [subject]] "PcHeadBlocked"],none)
  | some .root =>
    return ([clause "root" [form "guest-step" [subject,"$changed","$proof"]]
      (form "PcHeadRoot" [subject,callEntry writer.mode writer.sort "$changed","$proof"]),
      clause "miss" [form "closed-miss" [subject],form "head-offer"
        [callSuffix writer (phase+1) subject,"$offered"]] "$offered"],none)
  | some (.visit port mode) =>
    if binds (g.params.get port.index) then throw s!"{g.label}: a scoped comparison visit needs a scoped return frame"
    unless writer.modes[writer.mode]? == some mode do
      throw s!"{g.label}: a comparison visit uses the selected strategy"
    let (child,frame) ← callOperand writer state phase port mode
    return ([clause "field" [] (form "PcOperand" [child,frame])],
      some ⟨writer.stage (phase+1),writer.ctor,port.index.val⟩)
  | some (.guard ..) => throw s!"{g.label}: a comparison visit needs an unconditional field"

/-- Generate the head observer from the selected constructor words. The
saved stop travels through failed root attempts. An actual contraction or
field visit begins a fresh stop at the term entered by that move. -/
@[no_expose] def compileHeads (p : EvaluationLocalWords.Program) (mode : String)
    (deriveAbsence : Bool := false) : Except String Artifact := do
  let artifact ← compileObservedUsing p mode (if deriveAbsence then .complete else .partitioned) deriveAbsence
  let modes := p.catalogue.map Prod.fst
  let main ← index modes mode "strategy"
  let some strategy := p.catalogue.lookup mode | throw "missing head strategy"
  let rootHeads ← p.presentation.rewrites.mapM fun source => do
    let .apply head _ := source.left | throw s!"{source.name}: a head contraction requires a constructor root"
    unless source.premises.isEmpty do throw s!"{source.name}: comparison needs a qualified first root reply"
    return head
  unless rootHeads.Nodup do throw "comparison needs a qualified first reply for overlapping roots"
  let domains := binderSorts artifact.constructors
  let visits := strategy.rows.any fun (_,word) => word.any fun item =>
    match item with | .field .. => true | _ => false
  let constructorClauses ← p.presentation.terms.zipIdx.mapM fun (g,i) => do
    let sort ← sortToken p.presentation g.category
    let word ← instructions p.strategies (!domains.isEmpty) mode g
    let writer : Emitter := ⟨p.presentation,modes,main,main,i,sort,false⟩
    let codes ← (word.map some ++ [none]).zipIdx.mapM fun (instruction,phase) =>
      emitHeadState writer g phase instruction
    let fields := fun j : Fin g.params.length => s!"$f{j.val}"
    let subject := writer.subject (g := g) fields
    let rejected := fun suffix premises => rule s!"head-reject-{i}-{suffix}" premises (form "head-reject" [subject])
    let reject ← match readyFields strategy g.label with
      | none => pure [rejected "constructor" []]
      | some positions => positions.mapM fun j => do
        let some param := g.params[j]? | throw s!"{g.label}: invalid value field"
        if binds param then throw s!"{g.label}: a scoped value premise needs a scoped rejection test"
        return rejected (toString j) [form "head-reject" [s!"$f{j}"]]
    let back := rule s!"head-back-{i}" []
      (form "head-back" [sort,subject,"PcHeadHalt",form "PcHeadValue" [sort,subject],"PcEnd"])
    return (back :: reject ++ codes.flatMap Prod.fst,codes.filterMap Prod.snd)
  let neutral := if domains.isEmpty then [] else (variablePatterns deriveAbsence).flatMap fun (head,subject,guards) =>
    let rules := artifact.sorts.zipIdx.map fun (_,sort) =>
      let end_ := if strategy.values.isNone then form "PcHeadDone" [sortSymbol sort,subject] else "PcHeadBlocked"
      rule s!"head-neutral-{head}-{sort}" guards (form "head-offer" [callEntry main (sortSymbol sort) subject,end_])
    let reject := if strategy.values.isNone then [] else
      [rule s!"head-reject-{head}" guards (form "head-reject" [subject])]
    rule s!"head-back-{head}" guards
      (form "head-back" ["$sort",subject,"PcHeadHalt",form "PcHeadStopped" ["$sort",subject,"PcHeadHalt"],"PcEnd"]) ::
      reject ++ rules
  let paper := artifact.paper ++ String.intercalate "\n"
    (headPrelude main visits ++ constructorClauses.flatMap Prod.fst ++ neutral) ++ "\n"
  return { artifact with paper, receipts.visits := constructorClauses.flatMap Prod.snd }

def FieldLayout.readBinders (layout : FieldLayout) (sorts : List String) : Option (List TypeExpr) :=
  match layout.binderSort with
  | none => some []
  | some id => (sorts[id]?).map fun name => [.base name]

def FieldLayout.Describes (layout : FieldLayout) (sorts : List String) (field : TermParam) : Prop :=
  ∃ domains result, layout.readBinders sorts = some domains ∧
    sorts[layout.sort]? = some result ∧
    Source.PortScopes.read? field = some ⟨.fixed domains,.base result⟩

/-- The native reader introduces the same variables, in order, as the
source's binding judgment. The body sort can differ from their sorts. -/
theorem FieldLayout.agrees_scope {layout : FieldLayout} {sorts : List String} {field : TermParam}
    {context : List TypeExpr} {result : TypeExpr}
    (describes : layout.Describes sorts field)
    (scope : LanguageDef.BindingSyntax.ParameterScope field context result) :
    layout.readBinders sorts = some context ∧ (sorts[layout.sort]?).map TypeExpr.base = some result := by
  obtain ⟨domains,body,encoded,bodySort,read⟩ := describes
  obtain ⟨port,sourceRead,width,sourceBody⟩ := Source.PortScopes.read_scope scope
  have same := Option.some.inj (read.symm.trans sourceRead)
  subst port
  have bound : domains = context := by
    simp only [Source.PortScopes.Binders.atWidth] at width
    split at width
    · exact Option.some.inj width
    · contradiction
  exact ⟨encoded.trans (congrArg some bound),by simp [bodySort,← sourceBody]⟩

/-- Source ports in their physical order, with the sort and binding mode
needed by the installed object reader. -/
def ConstructorLayout.Describes (layout : ConstructorLayout) (sorts : List String) (g : GrammarRule) : Prop :=
  layout.name = g.label ∧ sorts[layout.sort]? = some g.category ∧
  List.Forall₂ (fun param field => field.Describes sorts param) g.params layout.fields

private theorem index_reads {names : List String} {name role : String} {i : Nat}
    (read : index names name role = .ok i) : names[i]? = some name := by
  unfold index at read
  split at read
  next j found =>
    cases read
    obtain ⟨within, agrees, _⟩ := List.idxOf?_eq_some_iff.mp found
    simp [List.getElem?_eq_getElem within, agrees]
  next => contradiction

private theorem binderSort_reads {sorts : List String} {port : String} {binders : Source.PortScopes.Binders}
    {index_ : Option Nat} (sort : Nat) (read : emitBinderSort sorts port binders = .ok index_) :
    ∃ domains, binders = .fixed domains ∧ (FieldLayout.mk sort index_).readBinders sorts = some domains := by
  unfold emitBinderSort at read
  split at read
  next =>
    cases read
    exact ⟨[],rfl,rfl⟩
  next =>
    simp only [bind, Except.bind] at read
    split at read
    next => contradiction
    next j found =>
      cases read
      exact ⟨_,rfl,by simp [FieldLayout.readBinders,index_reads found]⟩
  next => contradiction

private theorem field_reads {sorts : List String} {head : String} (param : TermParam) (layout : FieldLayout)
    (read : emitField sorts head param = .ok layout) : layout.Describes sorts param := by
  unfold emitField at read
  simp only [bind, Except.bind] at read
  split at read
  next binders result source =>
    split at read
    next => contradiction
    next sort sortRead =>
      split at read
      next => contradiction
      next binder binderRead =>
        cases read
        obtain ⟨domains,rfl,scopes⟩ := binderSort_reads sort binderRead
        exact ⟨domains,result,scopes,index_reads sortRead,source⟩
  next => contradiction

private theorem constructor_reads {p : EvaluationLocalWords.Strategies} {g : GrammarRule} {out : ConstructorLayout}
    (read : emitLayout p g = .ok out) : out.Describes (sortNames p.presentation) g := by
  unfold emitLayout at read
  simp only [bind, Except.bind] at read
  split at read
  next => contradiction
  next resultSort sortRead =>
    split at read
    next => contradiction
    next fieldSorts fieldsRead =>
      cases read
      have aligned := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ fieldsRead
      exact ⟨rfl, index_reads sortRead, aligned.imp fun a b => field_reads a b⟩

/-- The installed signature keeps the source's sorts, constructor order and
the sort and binding mode of every port. -/
theorem emitted_signature {p : EvaluationLocalWords.Program} {mode : String} {meterFirstOrder : Bool} {artifact : Artifact}
    (built : compile p mode meterFirstOrder = .ok artifact) : artifact.sorts = p.presentation.types.map TypeDecl.name ∧
      artifact.receipts.ports = (p.presentation.terms.map fun g => g.params.map TermParam.bodyName) ∧
      List.Forall₂ (fun g layout => layout.Describes artifact.sorts g) p.presentation.terms artifact.constructors := by
  unfold compile compileWithRootArms at built
  cases paper : compilePaper p.strategies mode meterFirstOrder false false with
  | error problem => simp [paper, bind, Except.bind] at built
  | ok output =>
    simp only [paper, bind, Except.bind] at built
    change (do
      let constructors ← p.presentation.terms.mapM (emitLayout p.strategies)
      pure (⟨output.text, sortNames p.presentation, constructors, output.proofArities, output.metered,
        output.rootOnly, output.receipts⟩ : Artifact)) = .ok artifact at built
    cases layouts : p.presentation.terms.mapM (emitLayout p.strategies) with
    | error problem => simp [layouts, bind, Except.bind] at built
    | ok inventory =>
      rw [layouts] at built
      cases built
      have aligned := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ layouts
      exact ⟨rfl, compilePaper_ports paper, aligned.imp fun _ _ accepted => constructor_reads accepted⟩

/-- The native input uses the same constructor inventory as the paper
program. Check the entire source input at its declared sort before
encoding its constructor ordinals in preorder. -/
def input (l : LanguageDef.Source) (sort : String) (subject : Pattern) : Except String (Nat × List Nat) := do
  let sortCode ← index (sortNames l) sort "sort"
  unless ConstructorEquality.objectAt (ConstructorEquality.Wire.signature l) sort subject do
    throw s!"expected a closed constructor input at {sort}"
  let subjectCode ← constructorMap l (fun name => throw s!"unbound variable {name}")
    (fun i children => i :: children.flatten) subject
  return (sortCode,subjectCode)

theorem input_sorted {l : LanguageDef.Source} {sort : String} {subject : Pattern} {word : Nat × List Nat}
    (read : input l sort subject = .ok word) :
    ConstructorEquality.Object (ConstructorEquality.Wire.signature l) sort subject := by
  apply (ConstructorEquality.objectAt_iff ..).mp
  by_contra invalid
  cases atSort : index (sortNames l) sort "sort" <;>
    simp [input,atSort,invalid,bind,Except.bind] at read

inductive ScopedIndex where
  | bound (index : Nat)
  | ambient (offset : Nat)
  deriving DecidableEq

namespace ScopedIndex

def atDepth (depth index : Nat) : ScopedIndex :=
  if index < depth then .bound index else .ambient (index - depth)

def readAt (depth : Nat) : ScopedIndex → Nat
  | .bound index => index
  | .ambient offset => depth + offset

theorem readAt_atDepth (depth index : Nat) : readAt depth (atDepth depth index) = index := by
  by_cases inside : index < depth
  · simp [readAt,atDepth,inside]
  · simp [readAt,atDepth,inside]
    omega

theorem weaken_outside (depth extra index : Nat) :
    atDepth (depth + extra) (if index < depth then index else index + extra) = atDepth depth index := by
  by_cases inside : index < depth
  · have retained : index < depth + extra := by omega
    simp [atDepth,inside,retained]
  · have retained : ¬ index + extra < depth + extra := by omega
    simp [atDepth,inside,retained]
    omega

/-- Eliminating a local binder moves the numerical source level of an
ambient reference. Its wire address stays the same. -/
theorem remove_local (depth offset : Nat) :
    atDepth depth (depth + offset) = atDepth (depth + 1) (depth + 1 + offset) := by
  have outer : ¬ depth + offset < depth := by omega
  have inner : ¬ depth + 1 + offset < depth + 1 := by omega
  simp [atDepth,outer,inner]

end ScopedIndex

private structure EncodedInput where
  tokens : List String
  value : Pattern

private def scopedObject (artifact : Artifact) (free : String → Option Nat) (ambient : Option Nat) (sort : Nat)
    (context : List Nat) (binder : Option Nat)
    (subject : Pattern) : Except String EncodedInput := do
  if let some domain := binder then
    match subject with
    | .lambda _ body =>
      let inner ← scopedObject artifact free ambient sort (domain :: context) none body
      return ⟨"binder" :: inner.tokens,.apply "PcBinder" [inner.value]⟩
    | _ => throw "expected a unary binder at this field"
  else
    match subject with
    | .apply head children =>
      let ordinal ← index (artifact.constructors.map (·.name)) head "constructor"
      let some layout := artifact.constructors[ordinal]? | throw "unrecognized constructor layout"
      unless layout.sort == sort && children.length == layout.fields.length do
        throw s!"{head}: constructor does not have the requested sort and arity"
      let fields ← children.attach.zipIdx.mapM fun (child,slot) => do
        let some field := layout.fields[slot]? | throw s!"{head}: missing field layout"
        scopedObject artifact free ambient field.sort context field.binderSort child.val
      return ⟨toString ordinal :: fields.flatMap (·.tokens),.apply (ctorSymbol ordinal) (fields.map (·.value))⟩
    | .fvar name =>
      unless free name == some sort do throw s!"{name}: expected an external declaration at this sort"
      let encoded := Source.ScopedRootRules.externalName name
      return ⟨["free:" ++ encoded],.apply "PcFree" [.apply encoded []]⟩
    | .bvar index_ =>
      match ScopedIndex.atDepth context.length index_ with
      | .bound localIndex =>
        unless context[localIndex]? == some sort do throw "a bound variable has the wrong sort"
        unless localIndex < 536870912 do throw "the bound index exceeds the native encoding"
        return ⟨[s!"bound:{localIndex}"],.bvar localIndex⟩
      | .ambient offset =>
        unless ambient == some sort do throw "an ambient variable requires an unambiguous external sort"
        return ⟨[s!"ambient:{offset}"],.apply "PcAmbient" [.apply (toString offset) []]⟩
    | _ => throw "expected a constructor or variable at this field"
termination_by sizeOf subject
decreasing_by
  · simp_wf
  · have smaller := List.sizeOf_lt_of_mem child.property
    simp_wf
    omega

private def encodeScoped (artifact : Artifact) (sort : String) (subject : Pattern)
    (declared : Option (List (String × String)) := none) : Except String (Nat × EncodedInput) := do
  let domains := binderSorts artifact.constructors
  if domains.isEmpty then throw "the evaluation artifact has no scoped input layout"
  let sort ← index artifact.sorts sort "sort"
  match declared with
  | none =>
    let legacy := externalSort domains
    return (sort,← scopedObject artifact (fun _ => legacy) legacy sort [] none subject)
  | some declarations =>
    unless (declarations.map Prod.fst).Nodup do throw "duplicate external declaration"
    let names ← declarations.mapM fun (name,category) => do
      return (name,← index artifact.sorts category "external sort")
    let value ← scopedObject artifact (fun key => names.lookup key) none sort [] none subject
    let context := "using" :: toString names.length :: names.flatMap (fun (name,id) => [toString id,name])
    return (sort,{value with tokens := context ++ value.tokens})

/-- A unary body introduces one local variable. Open indices beyond that
lexical context are external references. Binder display names are erased. -/
@[no_expose] def inputScoped (artifact : Artifact) (sort : String) (subject : Pattern)
    (declared : Option (List (String × String)) := none) : Except String (Nat × List String) := do
  let (ordinal,encoding) ← encodeScoped artifact sort subject declared
  return (ordinal,encoding.tokens)

/-- The native input tree before its identifiers are allocated. The
scoped writer produces its transport tokens and the tree together. -/
@[no_expose] def inputWire (l : LanguageDef.Source) (artifact : Artifact) (sort : String) (subject : Pattern) :
    Except String (Nat × Pattern) := do
  if !(binderSorts artifact.constructors).isEmpty then
    let (ordinal,encoding) ← encodeScoped artifact sort subject
    return (ordinal,encoding.value)
  let (ordinal,_) ← input l sort subject
  let raw ← constructorMap l (fun name => throw s!"unbound variable {name}") (fun n => .apply (ctorSymbol n)) subject
  return (ordinal,raw)

def compileLocal (lib : ModuleProgram.Library) (module_ : LanguageDef.ModuleSource.Document)
    (mode : String) (theory : Option String := none) : Except String Artifact := do
  compile (← EvaluationLocalWords.compileLocal lib module_ mode theory) mode

end Mettapedia.GSLT.Compilation.PrivateCalls.Compile
