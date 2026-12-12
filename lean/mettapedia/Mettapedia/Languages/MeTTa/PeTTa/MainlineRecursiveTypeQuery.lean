module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypeQueryFrames
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers

/-!
# Binding-producing recursive PeTTa type queries

Each successful child carries its substitution to the next child. Type
inference and a bound request differ: a fresh request publishes an
independent output, while a bound application request can refine the
subjects before they are queried. Testing for absence of a function type
uses a fresh output and discards the test's bindings.

The executable carrier is the finite first-order fragment. An unfinished
search, a graph answer needing rational readback, or an unbounded tail
of arrow arities is not source refusal and does not authorize a fallback.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named undefinedType primitiveType)
open MainlineOpenTypeGuard (Annotation)
open IndependentTypeOutput (row elements parts isVariable)
open FiniteUnificationBoundary (Equations)

abbrev Search := Trace Frame Issue Empty
abbrev Query := Frame → TypeTerm → TypeTerm → Search

def constrain (fuel : Nat) (frame : Frame) (more : Equations signature) : Search :=
  let equations := frame.equations ++ more
  match FiniteUnificationBoundary.check fuel equations with
  | .solved bindings => .answer {frame with equations := equations, bindings := bindings} .done
  | .refused => .done
  | .delayed reason => .fault (.unification reason)

theorem constrained_answer_has_exact_solution {fuel : Nat} {frame result : Frame}
    {more : Equations signature} (present : result ∈ (constrain fuel frame more).answers) :
    result.equations = frame.equations ++ more ∧ result.nextName = frame.nextName ∧
      unifyTotal result.equations = some result.bindings := by
  unfold constrain at present
  cases resolution : FiniteUnificationBoundary.check fuel (frame.equations ++ more) with
  | refused => simp [resolution, Trace.answers] at present
  | delayed _ => simp [resolution, Trace.answers] at present
  | solved bindings =>
    simp only [resolution, Trace.answers, List.mem_singleton] at present
    subst result
    exact ⟨rfl, rfl, (FiniteUnificationBoundary.solved_iff (σ := signature)).mp resolution⟩

theorem constrained_answers_solve_the_whole_frame {fuel : Nat} {frame result : Frame}
    {more : Equations signature} (present : result ∈ (constrain fuel frame more).answers) :
    result.equations = frame.equations ++ more ∧ Unifies result.bindings (frame.equations ++ more) := by
  obtain ⟨equations, _, solved⟩ := constrained_answer_has_exact_solution present
  exact ⟨equations, equations ▸ unifyTotal_sound (σ := signature) _ _ solved⟩

def scan (visit : Annotation → Search) : List Annotation → Search
  | [] => .done
  | fact :: rest => (visit fact).append (scan visit rest)

/-- Consume the lists in order. A late length mismatch is not tested
before the earlier goals of a structural list query. -/
def children (query : Query) : List TypeTerm → List TypeTerm → Frame → Search
  | [], [], frame => .answer frame .done
  | value :: values, wanted :: pending, frame =>
    (query frame value wanted).bind (children query values pending)
  | _, _, _ => .done

/-- Function arguments and structural products both thread the entire
reached frame, rather than re-querying at the entry substitution. -/
def checks (query : Query) : List (TypeTerm × TypeTerm) → Frame → Search
  | [], frame => .answer frame .done
  | (value, wanted) :: rest, frame => (query frame value wanted).bind (checks query rest)

def declarationCandidate (fuel : Nat) (frame : Frame) (subject wanted : TypeTerm) (inSpace : Annotation) : Search :=
  let entry := frame.activate inSpace
  constrain fuel entry.2 (MainlineOpenTypeGuard.annotationProblem subject wanted entry.1)

/-- On a free scheme the source can generate domains at every arity. Only
the actual arity reaches argument checking; subsequent lengths remain an
unbounded search, not exhaustion. Publish the productive prefix first. -/
def openSpine (fuel : Nat) (query : Query) (matched : Frame) (actuals : List TypeTerm)
    (wanted : TypeTerm) (fact : Annotation) : Search :=
  let shape := matched.freshArrow actuals.length
  let productive := (constrain fuel shape.allocated [(fact.type, shape.scheme)]).bind fun exactArity =>
    (constrain fuel exactArity [(wanted, shape.result)]).bind
      (checks query (domainsBeforeRange exactArity actuals shape.domains))
  productive.append (.fault (.openArrowSpine fact.occurrence))

def functionDeclaration (fuel : Nat) (query : Query) (frame : Frame) (head : TypeTerm)
    (actual : List TypeTerm) (wanted : TypeTerm) (inSpace : Annotation) : Search :=
  let entry := frame.activate inSpace
  let fact := entry.1
  (constrain fuel entry.2 [(head, fact.subject)]).bind fun matched =>
    let scheme := matched.read fact.type
    if isVariable scheme then openSpine fuel query matched actual wanted fact else
    match elements scheme with
    | some (marker :: fields) =>
      match parts actual.length (named "->" :: fields) with
      | none => .done
      | some (domains, output) =>
        (constrain fuel matched [(marker, named "->")]).bind fun marked =>
          let obligations := domainsBeforeRange marked actual domains
          (constrain fuel marked [(wanted, output)]).bind (checks query obligations)
    | _ => .done

def functions (fuel : Nat) (query : Query) (library : List Annotation) (frame : Frame)
    (subject wanted : TypeTerm) : Search :=
  match elements (frame.read subject) with
  | some (head :: actual) =>
    if isVariable head then .done else scan (functionDeclaration fuel query frame head actual wanted) library
  | _ => .done

def structural (fuel : Nat) (query : Query) (frame : Frame) (actual : List TypeTerm) (wanted : TypeTerm) : Search :=
  let reached := frame.read wanted
  if isVariable reached then
    let allocation := frame.freshRow actual.length
    (constrain fuel allocation.2 [(wanted, row allocation.1)]).bind (children query actual allocation.1)
  else match elements reached with
    | none => .done
    | some fields => children query actual fields frame

/-- Prolog's negative probe is against an unconstrained result, not the
requested result. Its private trial frame never becomes the next branch. -/
def absent (tested : Search) (otherwise : Unit → Search) : Search :=
  match tested with
  | .done => otherwise ()
  | .answer _ _ => .done
  | .fault issue => .fault issue
  | .effect impossible _ => nomatch impossible

def candidates (fuel : Nat) (query : Query) (library : List Annotation) (frame : Frame)
    (subject wanted : TypeTerm) : Search :=
  match frame.read subject with
  | .var _ => .answer frame .done
  | .const literal =>
    match primitiveType literal with
    | some kind => constrain fuel frame [(wanted, kind)]
    | none => scan (declarationCandidate fuel frame subject wanted) library
  | .app _ _ =>
    let probe := frame.fresh
    let record := absent (functions fuel query library probe.2 subject probe.1) fun () =>
      match elements (frame.read subject) with
      | some actual => structural fuel query frame actual wanted
      | none => .done
    (functions fuel query library frame subject wanted).append
      (record.append (scan (declarationCandidate fuel frame subject wanted) library))

def freshOutput (fuel : Nat) (raw : TypeTerm → Frame → Search) (frame : Frame) (wanted : TypeTerm) : Search :=
  let allocation := frame.fresh
  match raw allocation.1 allocation.2 with
  | .done => constrain fuel frame [(wanted, undefinedType)]
  | .fault issue => .fault issue
  | .answer first rest =>
    (Trace.answer first rest).bind fun reached => constrain fuel reached [(wanted, allocation.1)]
  | .effect impossible _ => nomatch impossible

def demandUndefined (raw : TypeTerm → Frame → Search) (frame : Frame) (wanted : TypeTerm) : Search :=
  let probe := frame.fresh
  match raw probe.1 probe.2 with
  | .done => .answer frame .done
  | .fault issue => .fault issue
  | .answer _ _ => raw wanted frame
  | .effect impossible _ => nomatch impossible

def step (fuel : Nat) (child : Query) (library : List Annotation) : Query := fun frame subject wanted =>
  let raw := fun expected reached => candidates fuel child library reached subject expected
  let target := frame.read wanted
  if isVariable target then freshOutput fuel raw frame wanted
  else if target = undefinedType then demandUndefined raw frame wanted
  else raw wanted frame

def run (graphFuel : Nat) (library : List Annotation) : Nat → Query
  | 0, frame, subject, wanted => .fault (.depthLimit (frame.read subject) (frame.read wanted))
  | depth + 1, frame, subject, wanted => step graphFuel (run graphFuel library depth) library frame subject wanted

def answers (graphFuel depth : Nat) (library : List Annotation) (live : List TypeTerm)
    (subject wanted : TypeTerm) : MainlineOpenTypeGuard.Offers Issue :=
  (run graphFuel library depth (Frame.start live subject wanted) subject wanted).map Frame.bindings

def guard {World Fault : Type} (graphFuel depth : Nat) (library : World → List Annotation) (label : Issue → Fault) :
    MainlineOpenTypeGuard.Query World Fault := fun world live subject wanted =>
  (answers graphFuel depth (library world) live subject wanted).mapFault label

theorem a_stopped_function_probe_cannot_enter_the_list_branch (issue : Issue) (otherwise : Unit → Search) :
    absent (.fault issue) otherwise = .fault issue := rfl

theorem a_function_witness_blocks_the_list_branch (frame : Frame) (later : Search) (otherwise : Unit → Search) :
    absent (.answer frame later) otherwise = .done := rfl

theorem undefined_test_does_not_commit_its_witness (frame first : Frame) (wanted : TypeTerm) (raw : TypeTerm → Frame → Search)
    (witnessed : raw frame.fresh.1 frame.fresh.2 = .answer first .done) :
    demandUndefined raw frame wanted = raw wanted frame := by simp [demandUndefined, witnessed]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
