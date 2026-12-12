module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypeQueryFrames
public import Mettapedia.Logic.ConstraintTypes.OrderedSearch

/-!
# Ordered source search for recursive PeTTa type clauses

This presentation constructs source goals for the visible declarations,
function-type clauses, structural lists, and `get-type` modes. It does
not import the recursive trace evaluator. The only atomic actions post
equations; all alternatives, conjuncts and private probes are source
search rules. The depth and graph boundaries are explicit in the word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSource

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes.OrderedSearch
open IntrinsicTypeFacts (signature TypeTerm named undefinedType primitiveType)
open MainlineOpenTypeGuard (Annotation)
open MainlineRecursiveTypeQuery (Frame Issue domainsBeforeRange)
open IndependentTypeOutput (row elements parts isVariable)
open FiniteUnificationBoundary (Equations graphRun)

structure Action where
  entered : Frame
  posted : Equations signature

def Action.problem (action : Action) := action.entered.equations ++ action.posted

abbrev Outcome := Word Frame Issue
abbrev Goal := Plan Action Frame Issue
abbrev Query := Frame → TypeTerm → TypeTerm → Goal

/-- Atomic source proofs are distinct from the implementation's `check`.
Both a refusal and a finite treatment of a graph success require their
actual outcome to be witnessed. -/
inductive EquationReply (graphFuel : Nat) : Action → Outcome → Prop where
  | finite {action : Action} {bindings : Subst signature} : unifyTotal action.problem = some bindings →
      EquationReply graphFuel action ⟨[{action.entered with equations := action.problem, bindings := bindings}], none⟩
  | conflict {action : Action} {memory : RuntimeTerm.Memory signature} : unifyTotal action.problem = none →
      graphRun graphFuel action.problem = .terminal (.failure memory) → EquationReply graphFuel action ⟨[], none⟩
  | graphCutoff {action : Action} {running : RuntimeUnification.Configuration signature} : unifyTotal action.problem = none →
      graphRun graphFuel action.problem = .running running →
      EquationReply graphFuel action ⟨[], some (.unification .graphStillRunning)⟩
  | graphAnswer {action : Action} {memory : RuntimeTerm.Memory signature} : unifyTotal action.problem = none →
      graphRun graphFuel action.problem = .terminal (.success memory) →
      EquationReply graphFuel action ⟨[], some (.unification .graphReadbackNeeded)⟩
  | graphFault {action : Action} {memory : RuntimeTerm.Memory signature} {fault : RuntimeTerm.MemoryError} :
      unifyTotal action.problem = none → graphRun graphFuel action.problem = .terminal (.runtimeError fault memory) →
      EquationReply graphFuel action ⟨[], some (.unification (.graphError fault))⟩

def post (frame : Frame) (equations : Equations signature) : Goal := .atomic ⟨frame, equations⟩

def disjoin (alternative : Annotation → Goal) : List Annotation → Goal
  | [] => .failure
  | head :: tail => .choice (alternative head) (disjoin alternative tail)

def callPairs (child : Query) : List (TypeTerm × TypeTerm) → Frame → Goal
  | [], frame => .offer frame
  | (subject, expected) :: tail, frame => .seq (child frame subject expected) (callPairs child tail)

/-- A structural product fails on a mismatch only when that mismatch
is reached. Earlier child requests still take place. -/
def callLists (child : Query) : List TypeTerm → List TypeTerm → Frame → Goal
  | [], [], frame => .offer frame
  | actual :: others, expected :: pending, frame =>
      .seq (child frame actual expected) (callLists child others pending)
  | _, _, _ => .failure

def annotationClause (frame : Frame) (subject wanted : TypeTerm) (inSpace : Annotation) : Goal :=
  let copy := frame.activate inSpace
  let fact := copy.1
  post copy.2 [(subject, fact.subject), (fact.type, wanted)]

def freeArrowClause (child : Query) (frame : Frame) (actuals : List TypeTerm) (wanted : TypeTerm) (fact : Annotation) : Goal :=
  let shape := frame.freshArrow actuals.length
  let productive : Goal := .seq (post shape.allocated [(fact.type, shape.scheme)]) fun exactArity =>
    .seq (post exactArity [(wanted, shape.result)]) (callPairs child (domainsBeforeRange exactArity actuals shape.domains))
  .choice productive (.stopped (.openArrowSpine fact.occurrence))

/-- The function-type clause matches the head, recognizes the arrow,
freezes the domain obligations, then imposes the range and visits those
obligations successively. -/
def arrowClause (child : Query) (frame : Frame) (head : TypeTerm) (actuals : List TypeTerm)
    (wanted : TypeTerm) (inSpace : Annotation) : Goal :=
  let copy := frame.activate inSpace
  let fact := copy.1
  .seq (post copy.2 [(head, fact.subject)]) fun matched =>
    let scheme := matched.read fact.type
    if isVariable scheme then freeArrowClause child matched actuals wanted fact else
    match elements scheme with
    | some (marker :: fields) =>
      match parts actuals.length (named "->" :: fields) with
      | none => .failure
      | some (domains, output) =>
        .seq (post matched [(marker, named "->")]) fun ready =>
          .seq (post ready [(wanted, output)]) (callPairs child (domainsBeforeRange ready actuals domains))
    | _ => .failure

def functionClauses (child : Query) (library : List Annotation) (frame : Frame) (subject wanted : TypeTerm) : Goal :=
  match elements (frame.read subject) with
  | some (head :: actuals) =>
    if isVariable head then .failure else disjoin (arrowClause child frame head actuals wanted) library
  | _ => .failure

def listClause (child : Query) (frame : Frame) (actuals : List TypeTerm) (wanted : TypeTerm) : Goal :=
  let requested := frame.read wanted
  if isVariable requested then
    let newFields := frame.freshRow actuals.length
    .seq (post newFields.2 [(wanted, row newFields.1)]) (callLists child actuals newFields.1)
  else match elements requested with
    | none => .failure
    | some expected => callLists child actuals expected frame

/-- Candidate order follows the source clauses. The structural arm tests
function existence at an unconstrained result and discards the probe's
bindings. Explicit annotations are later alternatives. -/
def candidateClauses (child : Query) (library : List Annotation) (frame : Frame) (subject wanted : TypeTerm) : Goal :=
  let fallback := disjoin (annotationClause frame subject wanted) library
  match frame.read subject with
  | .var _ => .offer frame
  | .const value =>
    match primitiveType value with
    | some kind => post frame [(wanted, kind)]
    | none => fallback
  | .app _ fields =>
    let probe := frame.fresh
    let rowArm := Plan.probe (functionClauses child library probe.2 subject probe.1) .failure
      (listClause child frame (List.ofFn fields) wanted)
    .choice (functionClauses child library frame subject wanted) (.choice rowArm fallback)

def publicClause (child : Query) (library : List Annotation) : Query := fun frame subject wanted =>
  let candidates := fun atFrame expected => candidateClauses child library atFrame subject expected
  let wantedNow := frame.read wanted
  if isVariable wantedNow then
    let independent := frame.fresh
    Plan.soft (candidates independent.2 independent.1) (fun yielded => post yielded [(wanted, independent.1)])
      (post frame [(wanted, undefinedType)])
  else if wantedNow = undefinedType then
    let probe := frame.fresh
    Plan.probe (candidates probe.2 probe.1) (candidates frame wanted) (.offer frame)
  else candidates frame wanted

def plan (library : List Annotation) : Nat → Query
  | 0, frame, subject, wanted => .stopped (.depthLimit (frame.read subject) (frame.read wanted))
  | depth + 1, frame, subject, wanted => publicClause (plan library depth) library frame subject wanted

def Derives (graphFuel depth : Nat) (library : List Annotation) (frame : Frame) (subject wanted : TypeTerm)
    (word : Outcome) : Prop :=
  Searches (EquationReply graphFuel) (plan library depth frame subject wanted) word

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSource
