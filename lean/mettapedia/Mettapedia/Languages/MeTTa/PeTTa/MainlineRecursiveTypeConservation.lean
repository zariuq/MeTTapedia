module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers

/-! Every published type-query answer solves an extension of the caller's
constraint system. A private presence test does not extend the caller's
system. Allocation and clause activation can enlarge the name supply but
do not replace the caller's solution. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm undefinedType named)
open MainlineOpenTypeGuard (Annotation)
open IndependentTypeOutput (elements isVariable parts row)

def Frame.Certified (frame : Frame) : Prop := unifyTotal frame.equations = some frame.bindings

structure Reached (before after : Frame) : Prop where
  extendsEquations : ∃ suffix, after.equations = before.equations ++ suffix
  names : before.nextName ≤ after.nextName
  solved : after.Certified

theorem Reached.refl {frame : Frame} (certified : frame.Certified) : Reached frame frame :=
  ⟨⟨[], by simp⟩, Nat.le_refl _, certified⟩

theorem Reached.trans {before middle after : Frame} (earlier : Reached before middle) (later : Reached middle after) :
    Reached before after := by
  obtain ⟨first, asFirst⟩ := earlier.extendsEquations
  obtain ⟨second, asSecond⟩ := later.extendsEquations
  exact ⟨⟨first ++ second, by rw [asSecond, asFirst, List.append_assoc]⟩, earlier.names.trans later.names, later.solved⟩

def Follows (start : Frame) (trace : Search) : Prop := ∀ result ∈ trace.answers, Reached start result
def Preserves (query : Query) : Prop := ∀ frame, frame.Certified → ∀ subject wanted, Follows frame (query frame subject wanted)

private theorem none_follows (frame : Frame) : Follows frame .done := fun _ present => (List.not_mem_nil present).elim
private theorem stopped_follows (frame : Frame) (issue : Issue) : Follows frame (.fault issue) :=
  fun _ present => (List.not_mem_nil present).elim

private theorem single_follows {start result : Frame} (reached : Reached start result) :
    Follows start (.answer result .done) := by
  intro answer present
  rw [Trace.answers, Trace.answers, List.mem_singleton] at present
  subst answer
  exact reached

private theorem follows_from {before middle : Frame} {trace : Search} (till : Reached before middle)
    (fromThere : Follows middle trace) : Follows before trace := fun output found => till.trans (fromThere output found)

private theorem follows_append {frame : Frame} {left right : Search} (first : Follows frame left)
    (second : Follows frame right) : Follows frame (left.append right) := by
  intro result found
  rcases Trace.mem_answers_of_append found with earlier | later
  · exact first result earlier
  · exact second result later

private theorem follows_bind {frame : Frame} {search : Search} {resume : Frame → Search}
    (earlier : Follows frame search) (later : ∀ next, next.Certified → Follows next (resume next)) :
    Follows frame (search.bind resume) := by
  intro result found
  obtain ⟨middle, took, offered⟩ := Trace.mem_answers_of_bind found
  have here := earlier middle took
  exact here.trans (later middle here.solved result offered)

private theorem activation_follows {frame : Frame} (certified : frame.Certified) (fact : Annotation) :
    Reached frame (frame.activate fact).2 :=
  ⟨⟨[], by simp [Frame.activate]⟩, Nat.le_add_right _ _, certified⟩

private theorem fresh_follows {frame : Frame} (certified : frame.Certified) : Reached frame frame.fresh.2 :=
  ⟨⟨[], by simp [Frame.fresh]⟩, Nat.le_succ _, certified⟩

private theorem reserve_follows {frame : Frame} (certified : frame.Certified) (count : Nat) :
    Reached frame (frame.freshRow count).2 :=
  ⟨⟨[], by simp [Frame.freshRow]⟩, Nat.le_add_right _ _, certified⟩

private theorem arrow_fields_follow {frame : Frame} (certified : frame.Certified) (count : Nat) :
    Reached frame (frame.freshArrow count).allocated := by
  have argumentsReserved := reserve_follows certified count
  exact argumentsReserved.trans (fresh_follows argumentsReserved.solved)

theorem constrain_follows (fuel : Nat) (frame : Frame) (more : FiniteUnificationBoundary.Equations signature) :
    Follows frame (constrain fuel frame more) := by
  intro result present
  obtain ⟨system, names, certified⟩ := constrained_answer_has_exact_solution present
  exact ⟨⟨more, system⟩, by rw [names], certified⟩

/-- An annotation may refine its subject, but neither its renamed head
nor its renamed type is allowed to capture an unrelated caller name. -/
theorem annotation_keeps_unmentioned_live_names {fuel : Nat} {live : List TypeTerm} {subject wanted observer : TypeTerm}
    {fact : Annotation} {reached : Frame} {name : Nat} (visible : observer ∈ live) (observed : name ∈ observer.freeVars)
    (outsideSubject : name ∉ subject.freeVars) (outsideDemand : name ∉ wanted.freeVars)
    (present : reached ∈ (declarationCandidate fuel (Frame.start live subject wanted) subject wanted fact).answers) :
    reached.bindings name = .var name ∧ name ∉ (reached.read subject).freeVars := by
  let start := Frame.start live subject wanted
  have reserved := entry_names_are_reserved live subject wanted observer
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ visible)) observed
  have outsideHead (inHead : name ∈ (start.activate fact).1.subject.freeVars) : False :=
    (Nat.not_le_of_gt reserved) (activated_head_names_are_private start fact name inHead).1
  have outsideType (inType : name ∈ (start.activate fact).1.type.freeVars) : False :=
    (Nat.not_le_of_gt reserved) (activated_type_names_are_private start fact name inType).1
  simp only [declarationCandidate] at present
  obtain ⟨system, _, certified⟩ := constrained_answer_has_exact_solution present
  have outside : name ∉ eqVars reached.equations := by
    intro inSystem
    obtain ⟨equation, atEquation, used⟩ := (mem_eqVars (σ := signature)).mp inSystem
    rw [system] at atEquation
    change equation ∈ (start.activate fact).2.equations ++
      MainlineOpenTypeGuard.annotationProblem subject wanted (start.activate fact).1 at atEquation
    change equation ∈ [(subject, (start.activate fact).1.subject), ((start.activate fact).1.type, wanted)] at atEquation
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atEquation
    rcases atEquation with rfl | rfl
    · exact used.elim outsideSubject outsideHead
    · exact used.elim outsideType outsideDemand
  have relevant := unifyTotal_relevantIdempotent (σ := signature) _ _ certified
  refine ⟨relevant.fixes name outside, ?_⟩
  intro captured
  exact (Finset.mem_union.mp (relevant.freeVars_applyTerm_subset subject captured)).elim outsideSubject outside

private theorem scan_follows (frame : Frame) (visit : Annotation → Search) (rows : List Annotation)
    (allRows : ∀ fact, Follows frame (visit fact)) : Follows frame (scan visit rows) := by
  induction rows with
  | nil => exact none_follows _
  | cons head rest ih => exact follows_append (allRows head) ih

private theorem arguments_follow (query : Query) (preserves : Preserves query)
    (obligations : List (TypeTerm × TypeTerm)) (frame : Frame) (certified : frame.Certified) :
    Follows frame (checks query obligations frame) := by
  induction obligations generalizing frame with
  | nil => exact single_follows (.refl certified)
  | cons head rest ih => exact follows_bind (preserves _ certified head.1 head.2) ih

private theorem children_follow (query : Query) (preserves : Preserves query)
    (values requests : List TypeTerm) (frame : Frame) (certified : frame.Certified) :
    Follows frame (children query values requests frame) := by
  induction values generalizing requests frame with
  | nil =>
    cases requests with
    | nil => exact single_follows (.refl certified)
    | cons _ _ => exact none_follows _
  | cons head rest ih =>
    cases requests with
    | nil => exact none_follows _
    | cons demand pending =>
      exact follows_bind (preserves _ certified head demand) (fun reached proof => ih pending reached proof)

private theorem function_declaration_follows (fuel : Nat) (query : Query) (preserves : Preserves query)
    (frame : Frame) (certified : frame.Certified) (head : TypeTerm) (args : List TypeTerm) (wanted : TypeTerm)
    (fact : Annotation) : Follows frame (functionDeclaration fuel query frame head args wanted fact) := by
  simp only [functionDeclaration]
  refine follows_from (activation_follows certified fact) (follows_bind (constrain_follows _ _ _) ?_)
  intro matched certifiedMatch
  by_cases openSpine : isVariable (matched.read (frame.activate fact).1.type) = true
  · simp only [if_pos openSpine, MainlineRecursiveTypeQuery.openSpine]
    exact follows_append (follows_from (arrow_fields_follow certifiedMatch _)
      (follows_bind (constrain_follows _ _ _) (fun _ _ => follows_bind (constrain_follows _ _ _)
        (fun reached proof => arguments_follow query preserves _ reached proof)))) (stopped_follows _ _)
  · simp only [if_neg openSpine]
    cases shape : elements (matched.read (frame.activate fact).1.type) with
    | none => exact none_follows _
    | some fields =>
      cases fields with
      | nil => exact none_follows _
      | cons marker tail =>
        simp only []
        cases fieldsRead : parts args.length (named "->" :: tail) with
        | none => exact none_follows _
        | some domainsAndOutput =>
          obtain ⟨domains, output⟩ := domainsAndOutput
          exact follows_bind (constrain_follows _ _ _) (fun _ _ =>
            follows_bind (constrain_follows _ _ _) (fun reached proof => arguments_follow query preserves _ reached proof))

private theorem functions_follow (fuel : Nat) (query : Query) (preserves : Preserves query) (library : List Annotation) :
    Preserves (functions fuel query library) := by
  intro frame certified subject wanted
  cases shape : elements (frame.read subject) with
  | none => simpa only [functions, shape] using none_follows frame
  | some items =>
    cases items with
    | nil => simpa only [functions, shape] using none_follows frame
    | cons head rest =>
      by_cases openHead : isVariable head = true
      · simpa only [functions, shape, if_pos openHead] using none_follows frame
      · simp only [functions, shape, if_neg openHead]
        exact scan_follows _ _ _ (function_declaration_follows fuel query preserves frame certified head rest wanted)

private theorem structural_follows (fuel : Nat) (query : Query) (preserves : Preserves query)
    (frame : Frame) (certified : frame.Certified) (actuals : List TypeTerm) (wanted : TypeTerm) :
    Follows frame (structural fuel query frame actuals wanted) := by
  by_cases openType : isVariable (frame.read wanted) = true
  · simp only [structural, if_pos openType]
    exact follows_from (reserve_follows certified _) (follows_bind (constrain_follows _ _ _) (fun reached proof =>
      children_follow query preserves _ _ reached proof))
  · cases received : elements (frame.read wanted) with
    | none => simpa only [structural, if_neg openType, received] using none_follows frame
    | some fields => simpa only [structural, if_neg openType, received] using
        children_follow query preserves actuals fields frame certified

private theorem absence_follows (frame : Frame) (tested : Search) (resume : Unit → Search)
    (valid : Follows frame (resume ())) : Follows frame (absent tested resume) := by
  cases tested with
  | done => exact valid
  | fault _ => exact stopped_follows _ _
  | answer _ _ => exact none_follows _
  | effect impossible _ => cases impossible

private theorem candidate_preserves (fuel : Nat) (query : Query) (preserves : Preserves query) (library : List Annotation) :
    Preserves (candidates fuel query library) := by
  intro frame certified subject wanted
  have declarations : Follows frame (scan (declarationCandidate fuel frame subject wanted) library) :=
    scan_follows _ _ _ (fun fact => follows_from (activation_follows certified fact) (constrain_follows _ _ _))
  cases readout : frame.read subject with
  | var _ => simpa only [candidates, readout] using single_follows (.refl certified)
  | const scalar =>
    cases primitive : IntrinsicTypeFacts.primitiveType scalar with
    | none => simpa only [candidates, readout, primitive] using declarations
    | some _ => simp only [candidates, readout, primitive]; exact constrain_follows _ _ _
  | app _ fields =>
    simp only [candidates, readout, elements]
    exact follows_append (functions_follow fuel query preserves library _ certified _ _)
      (follows_append (absence_follows _ _ _ (structural_follows fuel query preserves frame certified (List.ofFn fields) wanted))
        declarations)

private theorem fresh_output_follows (fuel : Nat) (raw : TypeTerm → Frame → Search) (frame : Frame)
    (certified : frame.Certified) (wanted : TypeTerm) (all : ∀ reached target, reached.Certified → Follows reached (raw target reached)) :
    Follows frame (freshOutput fuel raw frame wanted) := by
  cases produced : raw frame.fresh.1 frame.fresh.2 with
  | done => simp only [freshOutput, produced]; exact constrain_follows _ _ _
  | fault _ => simp only [freshOutput, produced]; exact stopped_follows _ _
  | effect impossible _ => cases impossible
  | answer first rest =>
    simp only [freshOutput, produced]
    have fromAllocation := all frame.fresh.2 frame.fresh.1 (fresh_follows certified).solved
    rw [produced] at fromAllocation
    exact follows_from (fresh_follows certified) (follows_bind fromAllocation (fun _ _ => constrain_follows _ _ _))

private theorem undefined_follows (raw : TypeTerm → Frame → Search) (frame : Frame) (certified : frame.Certified)
    (wanted : TypeTerm) (replay : Follows frame (raw wanted frame)) : Follows frame (demandUndefined raw frame wanted) := by
  cases tested : raw frame.fresh.1 frame.fresh.2 with
  | done => simp only [demandUndefined, tested]; exact single_follows (.refl certified)
  | fault _ => simp only [demandUndefined, tested]; exact stopped_follows _ _
  | answer _ _ => simpa only [demandUndefined, tested] using replay
  | effect impossible _ => cases impossible

theorem step_preserves (fuel : Nat) (query : Query) (preserves : Preserves query) (library : List Annotation) :
    Preserves (step fuel query library) := by
  intro frame certified subject wanted
  by_cases free : isVariable (frame.read wanted) = true
  · simp only [step, if_pos free]
    exact fresh_output_follows _ _ _ certified _ (fun reached target proof =>
      candidate_preserves fuel query preserves library reached proof subject target)
  · have replay := candidate_preserves fuel query preserves library frame certified subject wanted
    by_cases undefined : frame.read wanted = undefinedType
    · simp only [step, if_neg free, if_pos undefined]
      exact undefined_follows _ _ certified _ replay
    · simpa only [step, if_neg free, if_neg undefined] using replay

theorem run_preserves (fuel : Nat) (library : List Annotation) (depth : Nat) : Preserves (run fuel library depth) := by
  induction depth with
  | zero => exact fun frame _ _ _ => stopped_follows frame _
  | succ depth ih => exact step_preserves fuel _ ih library

/-- Every recursive answer still unifies each original caller equation,
even after declaration activation, nested applications, and list typing. -/
theorem caller_equations_survive {fuel depth : Nat} {library : List Annotation} {frame reached : Frame}
    (certified : frame.Certified) (subject wanted : TypeTerm)
    (present : reached ∈ (run fuel library depth frame subject wanted).answers) : Unifies reached.bindings frame.equations := by
  have execution := run_preserves fuel library depth frame certified subject wanted reached present
  have solved := unifyTotal_sound (σ := signature) _ _ execution.solved
  obtain ⟨extension, system⟩ := execution.extendsEquations
  intro equation old
  exact solved equation (system ▸ List.mem_append_left extension old)

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
