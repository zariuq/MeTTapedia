module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSource
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
public import Mettapedia.Logic.ConstraintTypes.OrderedSearchTrace

/-! The inductive ordered source and the recursive trace evaluator agree
at every visited finite-depth query, including its emitted binding frames
and any terminal stop. The proof separately checks the unification leaves. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSource

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.ConstraintTypes.OrderedSearch (Word traceOf AtomicAgreement traceOf_probe traceOf_soft search_iff)
open IntrinsicTypeFacts (signature TypeTerm named undefinedType primitiveType)
open MainlineOpenTypeGuard (Annotation annotationProblem)
open IndependentTypeOutput (row elements parts isVariable)
open MainlineRecursiveTypeQuery (Frame Issue Search constrain scan checks children declarationCandidate functionDeclaration
  functions structural absent candidates freshOutput demandUndefined domainsBeforeRange run)
open FiniteUnificationBoundary (Equations graphRun)

def primitive (graphFuel : Nat) (action : Action) : Search := constrain graphFuel action.entered action.posted

private theorem primitive_cases (graphFuel : Nat) (action : Action) : primitive graphFuel action =
    match unifyTotal action.problem with
    | some bindings => .answer {action.entered with equations := action.problem, bindings := bindings} .done
    | none =>
      match graphRun graphFuel action.problem with
      | .running _ => .fault (.unification .graphStillRunning)
      | .terminal (.failure _) => .done
      | .terminal (.success _) => .fault (.unification .graphReadbackNeeded)
      | .terminal (.runtimeError error _) => .fault (.unification (.graphError error)) := by
  simp only [primitive, constrain, FiniteUnificationBoundary.check, unifyTotalStructural_eq_unifyTotal (σ := signature),
    Action.problem]
  cases unifyTotal (action.entered.equations ++ action.posted) with
  | some _ => rfl
  | none =>
    cases graphRun graphFuel (action.entered.equations ++ action.posted) with
    | running _ => rfl
    | terminal result => cases result <;> rfl

theorem leaves_agree (fuel : Nat) : AtomicAgreement (primitive fuel) (EquationReply fuel) := by
  intro action word
  constructor
  · intro reply
    cases reply with
    | finite solved => rw [primitive_cases, solved]; rfl
    | conflict rejected backed => rw [primitive_cases, rejected, backed]; rfl
    | graphCutoff rejected running => rw [primitive_cases, rejected, running]; rfl
    | graphAnswer rejected backed => rw [primitive_cases, rejected, backed]; rfl
    | graphFault rejected backed => rw [primitive_cases, rejected, backed]; rfl
  · intro observed
    have wordEq := congrArg Word.read observed
    rw [Word.read_trace] at wordEq
    rw [← wordEq, primitive_cases]
    cases solved : unifyTotal action.problem with
    | some bindings => exact .finite solved
    | none =>
      cases backed : graphRun fuel action.problem with
      | running _ => exact .graphCutoff solved backed
      | terminal result =>
        cases result with
        | failure _ => exact .conflict solved backed
        | success _ => exact .graphAnswer solved backed
        | runtimeError _ _ => exact .graphFault solved backed

private theorem post_exact (fuel : Nat) (frame : Frame) (equations : Equations signature) :
    traceOf (primitive fuel) (post frame equations) = constrain fuel frame equations := rfl

private theorem sequence_exact {fuel : Nat} {first : Goal} {seen : Search}
    {remaining : Frame → Goal} {later : Frame → Search}
    (one : traceOf (primitive fuel) first = seen)
    (more : ∀ frame, traceOf (primitive fuel) (remaining frame) = later frame) :
    traceOf (primitive fuel) (.seq first remaining) = seen.bind later := by
  simp only [traceOf, one, funext more]

def Agreement (fuel : Nat) (source : Query) (execute : MainlineRecursiveTypeQuery.Query) : Prop :=
  ∀ frame subject wanted, traceOf (primitive fuel) (source frame subject wanted) = execute frame subject wanted

private theorem disjoin_exact (fuel : Nat) (clause : Annotation → Goal) (reply : Annotation → Search)
    (each : ∀ fact, traceOf (primitive fuel) (clause fact) = reply fact) (library : List Annotation) :
    traceOf (primitive fuel) (disjoin clause library) = scan reply library := by
  induction library with
  | nil => rfl
  | cons fact rest ih => simp only [disjoin, traceOf, scan, each, ih]

private theorem callPairs_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (obligations : List (TypeTerm × TypeTerm)) (frame : Frame) :
    traceOf (primitive fuel) (callPairs child obligations frame) = checks query obligations frame := by
  induction obligations generalizing frame with
  | nil => rfl
  | cons head rest ih => exact sequence_exact (aligned _ head.1 head.2) ih

private theorem callLists_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (subjects requested : List TypeTerm) (frame : Frame) :
    traceOf (primitive fuel) (callLists child subjects requested frame) = children query subjects requested frame := by
  induction subjects generalizing requested frame with
  | nil => cases requested <;> rfl
  | cons head rest ih =>
    cases requested with
    | nil => rfl
    | cons want pending => exact sequence_exact (aligned frame head want) (ih pending)

private theorem annotation_exact (fuel : Nat) (frame : Frame) (subject wanted : TypeTerm) (fact : Annotation) :
    traceOf (primitive fuel) (annotationClause frame subject wanted fact) = declarationCandidate fuel frame subject wanted fact := rfl

/-- The annotation-only source search is also the producer of the raw
type-assignment word for declaration planning. It is not the recursive
`get-type` candidate collection with its additional clauses. -/
theorem annotation_word_exact (fuel : Nat) (frame : Frame) (subject wanted : TypeTerm) (library : List Annotation) :
    traceOf (primitive fuel) (disjoin (annotationClause frame subject wanted) library) =
      scan (declarationCandidate fuel frame subject wanted) library :=
  disjoin_exact fuel _ _ (annotation_exact fuel frame subject wanted) library

private theorem arrow_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (frame : Frame) (head : TypeTerm) (args : List TypeTerm)
    (wanted : TypeTerm) (fact : Annotation) :
    traceOf (primitive fuel) (arrowClause child frame head args wanted fact) =
      functionDeclaration fuel query frame head args wanted fact := by
  simp only [arrowClause, functionDeclaration]
  refine sequence_exact (post_exact _ _ _) ?_
  intro matched
  by_cases spine : isVariable (matched.read (frame.activate fact).1.type) = true
  · simp only [ite_eq_left spine, freeArrowClause, MainlineRecursiveTypeQuery.openSpine, traceOf, primitive, post,
      callPairs_exact aligned]
  · simp only [ite_eq_right spine]
    cases shape : elements (matched.read (frame.activate fact).1.type) with
    | none => rfl
    | some fields =>
      cases fields with
      | nil => rfl
      | cons marker tail =>
        simp only []
        cases attached : parts args.length (named "->" :: tail) with
        | none => rfl
        | some domainsOutput =>
          obtain ⟨domains, output⟩ := domainsOutput
          exact sequence_exact (post_exact _ _ _) (fun _ =>
            sequence_exact (post_exact _ _ _) (callPairs_exact aligned _))

private theorem functions_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (library : List Annotation) (frame : Frame) (subject wanted : TypeTerm) :
    traceOf (primitive fuel) (functionClauses child library frame subject wanted) =
      functions fuel query library frame subject wanted := by
  cases shape : elements (frame.read subject) with
  | none => simp only [functionClauses, functions, shape, traceOf]
  | some items =>
    cases items with
    | nil => simp only [functionClauses, functions, shape, traceOf]
    | cons head rest =>
      by_cases openHead : isVariable head = true
      · simp only [functionClauses, functions, shape, ite_eq_left openHead, traceOf]
      · simp only [functionClauses, functions, shape, ite_eq_right openHead]
        exact disjoin_exact fuel _ _ (arrow_exact aligned frame head rest wanted) library

private theorem list_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (frame : Frame) (actuals : List TypeTerm) (wanted : TypeTerm) :
    traceOf (primitive fuel) (listClause child frame actuals wanted) = structural fuel query frame actuals wanted := by
  by_cases newResult : isVariable (frame.read wanted) = true
  · simp only [listClause, structural, ite_eq_left newResult]
    exact sequence_exact (post_exact _ _ _) (callLists_exact aligned _ _)
  · cases shape : elements (frame.read wanted) with
    | none => simp only [listClause, structural, ite_eq_right newResult, shape, traceOf]
    | some fields =>
      simp only [listClause, structural, ite_eq_right newResult, shape]
      exact callLists_exact aligned actuals fields frame

private theorem candidate_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (library : List Annotation) (frame : Frame) (subject wanted : TypeTerm) :
    traceOf (primitive fuel) (candidateClauses child library frame subject wanted) =
      candidates fuel query library frame subject wanted := by
  have authored := disjoin_exact fuel _ _ (annotation_exact fuel frame subject wanted) library
  cases value : frame.read subject with
  | var _ => simp only [candidateClauses, candidates, value, traceOf]
  | const scalar =>
    cases builtin : primitiveType scalar with
    | none => simpa only [candidateClauses, candidates, value, builtin] using authored
    | some _ => simp only [candidateClauses, candidates, value, builtin, post_exact]
  | app _ fields =>
    simp only [candidateClauses, candidates, value, elements, traceOf, traceOf_probe, functions_exact aligned,
      list_exact aligned, authored, absent]
    cases tested : functions fuel query library frame.fresh.2 subject frame.fresh.1 with
    | effect impossible _ => cases impossible
    | done | answer _ _ | fault _ => rfl

theorem public_exact {fuel : Nat} {child : Query} {query : MainlineRecursiveTypeQuery.Query}
    (aligned : Agreement fuel child query) (library : List Annotation) :
    Agreement fuel (publicClause child library) (MainlineRecursiveTypeQuery.step fuel query library) := by
  intro frame subject wanted
  by_cases independent : isVariable (frame.read wanted) = true
  · simp only [publicClause, MainlineRecursiveTypeQuery.step, ite_eq_left independent, traceOf_soft,
      candidate_exact aligned, post_exact, freshOutput]
    cases candidates fuel query library frame.fresh.2 subject frame.fresh.1 with
    | done | fault _ | answer _ _ => rfl
    | effect impossible _ => cases impossible
  · by_cases undefined : frame.read wanted = undefinedType
    · simp only [publicClause, MainlineRecursiveTypeQuery.step, ite_eq_right independent, ite_eq_left undefined, traceOf_probe, candidate_exact aligned,
        traceOf, demandUndefined]
      cases candidates fuel query library frame.fresh.2 subject frame.fresh.1 with
      | done | fault _ | answer _ _ => rfl
      | effect impossible _ => cases impossible
    · simp only [publicClause, MainlineRecursiveTypeQuery.step, ite_eq_right independent, ite_eq_right undefined, candidate_exact aligned]

theorem plan_exact (graphFuel depth : Nat) (library : List Annotation) :
    Agreement graphFuel (plan library depth) (run graphFuel library depth) := by
  induction depth with
  | zero => intro _ _ _; rfl
  | succ depth earlier => exact public_exact earlier library

/-- Not just the result type: the complete ordered binding frames and their
terminal status are both observed by this source-adequacy theorem. -/
theorem source_iff_execution (graphFuel depth : Nat) (library : List Annotation) (frame : Frame)
    (subject wanted : TypeTerm) (word : Outcome) :
    Derives graphFuel depth library frame subject wanted word ↔
      Word.read (run graphFuel library depth frame subject wanted) = word := by
  unfold Derives
  rw [search_iff (leaves_agree graphFuel), plan_exact graphFuel depth library frame subject wanted]

theorem source_word_unique {graphFuel depth : Nat} {library : List Annotation} {frame : Frame}
    {subject wanted : TypeTerm} {first second : Outcome}
    (one : Derives graphFuel depth library frame subject wanted first)
    (two : Derives graphFuel depth library frame subject wanted second) : first = second :=
  ((source_iff_execution _ _ _ _ _ _ _).mp one).symm.trans ((source_iff_execution _ _ _ _ _ _ _).mp two)

/-- The call guard observes exactly the source word. Dropping the private
frame records to expose the bindings and translating the stop label are
explicit projections, not additional search policy. -/
theorem guard_replays_source {World Fault : Type} (graphFuel depth : Nat) (visible : World → List Annotation)
    (label : Issue → Fault) (world : World) (live : List TypeTerm) (subject wanted : TypeTerm)
    {word : Outcome} (source : Derives graphFuel depth (visible world) (Frame.start live subject wanted) subject wanted word) :
    MainlineRecursiveTypeQuery.guard graphFuel depth visible label world live subject wanted =
      (word.trace.map Frame.bindings).mapFault label := by
  have seen := (source_iff_execution graphFuel depth (visible world) (Frame.start live subject wanted) subject wanted word).mp source
  have exactReplay := (Word.trace_read _).symm.trans (congrArg Word.trace seen)
  simp only [MainlineRecursiveTypeQuery.guard, MainlineRecursiveTypeQuery.answers, exactReplay]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSource
