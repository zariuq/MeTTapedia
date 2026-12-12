module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability

/-!
# Agreement with the completely enumerated HE planner

A finite-family certificate relates each aligned cursor to its ordered
occurrences. It certifies starts and single pulls at every reached
private-name state, not the eventual answer of the application.

Only finite families have these certificates. The pull planner's prefix
semantics does not require one for a suffix it never reaches.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullFiniteAgreement

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval Spec.Eval.Completed Spec.Type
open TypeReadSupply (Supply)
open HEOrderedApplicability
open HEPullApplicability (Ports Task Follow Witness)

variable {TypeCursor MatchCursor Key Reply : Type}

structure Target (TypeCursor MatchCursor Key Reply : Type) where
  policy : Policy
  site : CallSite
  ports : Ports TypeCursor MatchCursor Key Reply
  store : Key → Reply

def Target.inspect (target : Target TypeCursor MatchCursor Key Reply) (thread : Supply) (task : Task TypeCursor MatchCursor) :
    HEPullApplicability.Step TypeCursor MatchCursor × Supply :=
  (run target.store (HEPullApplicability.inspect target.policy target.site target.ports thread task)).answer

structure Families (target : Target TypeCursor MatchCursor Key Reply) (reads : Readings target.policy) where
  types : TypeCursor → List Inferred → Prop
  frames : MatchCursor → List Frame → Prop
  operator {before subject family} (thread : Supply) :
    reads.operator before.bindings subject Atom.undefinedType family →
    ∃ reached, (run target.store (target.ports.operators thread before subject)).answer = (some family, reached)
  beginTypes {before subject formal family} (thread : Supply) :
    reads.infer before.bindings subject formal family →
    ∃ cursor reached, (run target.store (target.ports.beginTypes thread before subject formal)).answer =
      (some cursor, reached) ∧ types cursor family
  endTypes {cursor} (thread : Supply) : types cursor [] →
    ∃ reached, (run target.store (target.ports.pullType thread cursor)).answer = (.endOfStream, reached)
  nextType {cursor first rest} (thread : Supply) : types cursor (first :: rest) →
    ∃ next reached, (run target.store (target.ports.pullType thread cursor)).answer =
      (.item first next, reached) ∧ types next rest
  beginMatches {before left right family} (thread : Supply) :
    reads.compare left right before family →
    ∃ cursor reached, (run target.store (target.ports.beginMatches thread before left right)).answer =
      (some cursor, reached) ∧ frames cursor family
  endMatches {cursor} (thread : Supply) : frames cursor [] →
    ∃ reached, (run target.store (target.ports.pullMatch thread cursor)).answer = (.endOfStream, reached)
  nextMatch {cursor first rest} (thread : Supply) : frames cursor (first :: rest) →
    ∃ next reached, (run target.store (target.ports.pullMatch thread cursor)).answer =
      (.item first next, reached) ∧ frames next rest

abbrev Event := Diagnostic ⊕ Witness

def tag (signature : SelectedTypePolicy) : List Choice → List Event :=
  List.map fun
    | .inl diagnostic => .inl diagnostic
    | .inr frame => .inr (signature, frame)

theorem tag_append (signature : SelectedTypePolicy) (left right : List Choice) :
    tag signature (left ++ right) = tag signature left ++ tag signature right := by
  simp only [tag, List.map_append]

def Compiles (target : Target TypeCursor MatchCursor Key Reply) (tasks : List (Task TypeCursor MatchCursor))
    (events : List Event) : Prop :=
  ∀ thread, ∃ reached, DepthFirstQuery.Complete target.inspect thread tasks events reached

variable {target : Target TypeCursor MatchCursor Key Reply} {reads : Readings target.policy}

theorem Compiles.empty : Compiles target [] [] :=
  fun thread => ⟨thread, .nil⟩

theorem Compiles.append {first second : List (Task TypeCursor MatchCursor)} {here later : List Event}
    (initial : Compiles target first here) (suffix : Compiles target second later) :
    Compiles target (first ++ second) (here ++ later) := by
  intro thread
  obtain ⟨middle, left⟩ := initial thread
  obtain ⟨reached, right⟩ := suffix middle
  exact ⟨reached, left.append right⟩

theorem Compiles.opened {task : Task TypeCursor MatchCursor} {children : List (Task TypeCursor MatchCursor)}
    {events : List Event} (entry : ∀ thread, ∃ reached, target.inspect thread task = (.children children, reached))
    (rest : Compiles target children events) : Compiles target [task] events := by
  intro thread
  obtain ⟨middle, opened⟩ := entry thread
  obtain ⟨reached, walked⟩ := rest middle
  exact ⟨reached, .branch opened (by simpa only [List.append_nil] using walked)⟩

theorem Compiles.rejected (diagnostic : Diagnostic) :
    Compiles target [.rejected diagnostic] [.inl diagnostic] :=
  fun thread => ⟨thread, .reject rfl .nil⟩

theorem Compiles.accepted (witness : Witness) :
    Compiles target [.accepted witness] [.inr witness] :=
  fun thread => ⟨thread, .accept rfl .nil⟩

inductive MatchBranches (target : Target TypeCursor MatchCursor Key Reply) (follow : Follow) :
    List Frame → Option Diagnostic → List Event → Prop where
  | nil {fallback} : MatchBranches target follow [] fallback (fallback.toList.map Sum.inl)
  | cons {frame frames fallback here later} :
    Compiles target [follow.resume frame] here →
    MatchBranches target follow frames none later →
    MatchBranches target follow (frame :: frames) fallback (here ++ later)

theorem comparison_compiles (families : Families target reads) (follow : Follow) {frames fallback events}
    (branches : MatchBranches target follow frames fallback events)
    (cursor : MatchCursor) (aligned : families.frames cursor frames) :
    Compiles target [.matches follow cursor fallback] events := by
  induction branches generalizing cursor with
  | @nil atEmpty =>
    intro thread
    obtain ⟨reached, ended⟩ := families.endMatches thread aligned
    cases atEmpty with
    | none =>
      exact ⟨reached, DepthFirstQuery.Complete.branch (new := []) (reached := reached)
        (by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn, run_map, ended]) .nil⟩
    | some diagnostic =>
      exact ⟨reached, .reject (by simp [Target.inspect, HEPullApplicability.inspect,
        HEPullApplicability.inspectOn, run_map, ended]) .nil⟩
  | @cons frame frames atEmpty batch remaining here _ ih =>
    intro thread
    obtain ⟨next, middle, pulled, tail⟩ := families.nextMatch thread aligned
    obtain ⟨reached, continued⟩ := (Compiles.append here (ih next tail)) middle
    exact ⟨reached, DepthFirstQuery.Complete.branch (new := [follow.resume frame, .matches follow next none]) (reached := middle)
      (by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn, run_map, pulled]) continued⟩

theorem continue_frame_segments {expression expected range : Atom} {position : Nat} {remaining : List (Atom × Atom)}
    (frames : List Frame) (suffix events : List Choice)
    (walked : Continue reads expression expected range position remaining (frames.map Sum.inr ++ suffix) events) :
    ∃ (segments : List (List Choice)) (later : List Choice),
      List.Forall₂ (fun frame => Arguments reads expression expected range position remaining frame) frames segments ∧
      Continue reads expression expected range position remaining suffix later ∧
      events = segments.flatten ++ later := by
  induction frames generalizing events with
  | nil => exact ⟨[], events, .nil, walked, rfl⟩
  | cons frame frames ih =>
    cases walked with
    | reached here rest =>
      obtain ⟨segments, later, each, clause, rfl⟩ := ih _ rest
      exact ⟨_ :: segments, later, .cons here each, clause, by simp [List.append_assoc]⟩

theorem return_branches (signature : SelectedTypePolicy) (frames : List Frame) :
    MatchBranches target (.publish signature) frames none (tag signature (frames.map Sum.inr)) := by
  induction frames with
  | nil => exact .nil
  | cons frame frames ih => exact .cons (Compiles.accepted (signature, frame)) ih

theorem MatchBranches.withDefault {follow : Follow} {first : Frame} {frames : List Frame}
    {old : Option Diagnostic} {events : List Event}
    (branches : MatchBranches target follow (first :: frames) old events) (fallback : Option Diagnostic) :
    MatchBranches target follow (first :: frames) fallback events := by
  cases branches with
  | cons current rest => exact .cons current rest

theorem compile_segments {signature : SelectedTypePolicy} {remaining : List (Atom × Atom)} {position : Nat}
    (subcall : ∀ frame events, Arguments reads target.site.expression target.site.expected signature.returnType
      position remaining frame events →
        Compiles target [.arguments signature position remaining frame] (tag signature events))
    {frames : List Frame} {segments : List (List Choice)}
    (each : List.Forall₂ (fun frame => Arguments reads target.site.expression target.site.expected
      signature.returnType position remaining frame) frames segments) :
    MatchBranches target (.checkArguments signature position remaining) frames none (tag signature segments.flatten) := by
  induction each with
  | nil => exact .nil
  | cons here _ ih =>
    simp only [List.flatten_cons, tag_append]
    exact .cons (subcall _ _ here) ih

theorem compared_segment (families : Families target reads) (thread : Supply)
    (before : Frame) (left right : Atom) (follow : Follow) (fallback : Diagnostic)
    {frames : List Frame} {here later : List Event}
    (checked : reads.compare left right before frames)
    (matched : MatchBranches target follow frames (some fallback) here)
    (saved : List (Task TypeCursor MatchCursor)) (suffix : Compiles target saved later) :
    ∃ children middle reached,
      (run target.store (HEPullApplicability.beginComparison target.ports thread before left right follow fallback saved)).answer =
        (.children children, middle) ∧
      DepthFirstQuery.Complete target.inspect middle children (here ++ later) reached := by
  obtain ⟨cursor, middle, appeared, view⟩ := families.beginMatches thread checked
  obtain ⟨reached, completed⟩ :=
    (Compiles.append (comparison_compiles families follow matched cursor view) suffix) middle
  refine ⟨_, middle, reached, ?_, completed⟩
  simp only [HEPullApplicability.beginComparison, run_map, appeared, List.singleton_append]

theorem compile_candidates (families : Families target reads)
    (signature : SelectedTypePolicy) (formal : Atom) (position : Nat) (remaining : List (Atom × Atom)) (before : Frame)
    (subcall : ∀ frame events, Arguments reads target.site.expression target.site.expected signature.returnType
      (position + 1) remaining frame events →
        Compiles target [.arguments signature (position + 1) remaining frame] (tag signature events))
    {types : List Inferred} {choices : List Choice}
    (checked : CandidateChecks reads target.site.expression formal position before types choices)
    (cursor : TypeCursor) (aligned : families.types cursor types) {events : List Choice}
    (walked : Continue reads target.site.expression target.site.expected signature.returnType
      (position + 1) remaining choices events) :
    Compiles target [.types signature position formal remaining before cursor] (tag signature events) := by
  induction checked generalizing cursor events with
  | nil =>
    cases walked
    intro thread
    obtain ⟨reached, ended⟩ := families.endTypes thread aligned
    exact ⟨reached, DepthFirstQuery.Complete.branch (new := []) (reached := reached)
      (by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn, run_bind, ended, run]) .nil⟩
  | @inferredFailure ascribed error rest choices _ ih =>
    cases walked with
    | failure restWalked =>
      intro thread
      obtain ⟨tail, middle, pulled, tailView⟩ := families.nextType thread aligned
      obtain ⟨reached, continued⟩ := (Compiles.append (Compiles.rejected (target := target) (error, before))
        (ih tail tailView restWalked)) middle
      exact ⟨reached, DepthFirstQuery.Complete.branch (reached := middle)
        (new := [.rejected (error, before), .types signature position formal remaining before tail])
        (by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn, run_bind, pulled, run]) continued⟩
  | @typeRejected actual rest choices rejected _ ih =>
    cases walked with
    | failure restWalked =>
      intro thread
      obtain ⟨tail, ready, pulled, tailView⟩ := families.nextType thread aligned
      obtain ⟨children, middle, reached, opened, continued⟩ := compared_segment families ready before formal actual
        (.checkArguments signature (position + 1) remaining)
        (argumentFailure target.policy target.site.expression formal actual position before)
        rejected MatchBranches.nil _ (ih tail tailView restWalked)
      exact ⟨reached, DepthFirstQuery.Complete.branch (new := children)
        (by simpa only [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn,
          HEPullApplicability.Input.ofSite, run_bind, pulled] using opened)
        (by simpa [tag] using continued)⟩
  | @typeAccepted actual rest first frames choices accepted _ ih =>
    obtain ⟨segments, later, each, remainingWalk, rfl⟩ :=
      continue_frame_segments (first :: frames) choices events walked
    rw [tag_append]
    intro thread
    obtain ⟨tail, ready, pulled, tailView⟩ := families.nextType thread aligned
    let failure := argumentFailure target.policy target.site.expression formal actual position before
    have branches := (compile_segments subcall each).withDefault (some failure)
    obtain ⟨children, middle, reached, opened, continued⟩ := compared_segment families ready before formal actual
      (.checkArguments signature (position + 1) remaining) failure accepted branches _ (ih tail tailView remainingWalk)
    exact ⟨reached, DepthFirstQuery.Complete.branch (new := children)
      (by simpa only [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn,
        HEPullApplicability.Input.ofSite, run_bind, pulled] using opened)
      (by simpa only [List.append_nil] using continued)⟩

theorem compile_arguments (families : Families target reads)
    (signature : SelectedTypePolicy) (position : Nat) (parameters : List (Atom × Atom))
    (before : Frame) {choices : List Choice}
    (checked : Arguments reads target.site.expression target.site.expected signature.returnType position
      parameters before choices) :
    Compiles target [.arguments signature position parameters before] (tag signature choices) := by
  induction parameters generalizing position before choices with
  | nil =>
    cases checked with
    | returnRejected rejected =>
      intro thread
      let diagnostic := (mkError target.site.expression (.badType target.site.expected signature.returnType), before)
      obtain ⟨children, middle, reached, opened, continued⟩ :=
        compared_segment families thread before signature.returnType target.site.expected (.publish signature)
          diagnostic rejected MatchBranches.nil [] Compiles.empty
      exact ⟨reached, DepthFirstQuery.Complete.branch (new := children) opened
        (by simpa [diagnostic, tag] using continued)⟩
    | @returnAccepted position before first frames accepted =>
      intro thread
      let diagnostic := (mkError target.site.expression (.badType target.site.expected signature.returnType), before)
      have branches := (return_branches (target := target) signature (first :: frames)).withDefault (some diagnostic)
      obtain ⟨children, middle, reached, opened, continued⟩ :=
        compared_segment families thread before signature.returnType target.site.expected (.publish signature)
          diagnostic accepted branches [] Compiles.empty
      exact ⟨reached, DepthFirstQuery.Complete.branch (new := children) opened
        (by simpa only [List.append_nil] using continued)⟩
  | cons head parameters ih =>
    rcases head with ⟨subject, formal⟩
    cases checked with
    | argument operand walked =>
      cases operand with
      | kept kind kept =>
        have holds := (HEPullApplicability.holds_by_kind_exact subject formal).mpr
          ((metaTypeRel_iff.mp kind).symm ▸ kept)
        cases walked with
        | reached reached rest =>
          cases rest
          apply Compiles.opened (children := [.arguments signature (position + 1) parameters before])
          · intro thread
            exact ⟨thread, by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn,
              holds, run]⟩
          · simpa only [List.append_nil] using ih (position + 1) before reached
      | checked notKept read checks =>
        have noCut : ¬ArgumentKindCut formal (getMetaType subject) := notKept _ (metaTypeRel_iff.mpr rfl)
        have doesNotHold : HEPullApplicability.holdsByKind subject formal = false := by
          cases flag : HEPullApplicability.holdsByKind subject formal with
          | false => rfl
          | true => exact (noCut ((HEPullApplicability.holds_by_kind_exact subject formal).mp flag)).elim
        intro thread
        obtain ⟨cursor, middle, starts, view⟩ := families.beginTypes thread read
        have loop := compile_candidates families signature formal position parameters before
          (fun frame _ subcall => ih (position + 1) frame subcall) checks cursor view walked
        obtain ⟨reached, completed⟩ := loop middle
        exact ⟨reached, DepthFirstQuery.Complete.branch (new := [.types signature position formal parameters before cursor])
          (reached := middle) (by
            simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn,
              doesNotHold, run_map, starts])
          (by simpa only [List.append_nil] using completed)⟩

private theorem split_expression {operator : Atom} {arguments : List Atom}
    (written : target.site.expression = .expression (operator :: arguments)) :
    target.site.arguments.map Entry.Value.erase = arguments :=
  (List.cons.inj (Atom.expression.inj written)).2

theorem compile_arrow (families : Families target reads) (signature : SelectedTypePolicy) {choices : List Choice}
    (checked : Application reads target.site.expression target.site.expected signature target.site.caller choices) :
    Compiles target [.arrow signature] (tag signature choices) := by
  cases checked with
  | wrongArity written wrong =>
    have same := split_expression written
    have wrongCount : target.site.arguments.length ≠ signature.argumentTypes.length := by
      intro equal
      exact wrong (by simpa only [← same, List.length_map] using equal)
    exact fun thread => ⟨thread, .reject (by simp [Target.inspect, HEPullApplicability.inspect,
      HEPullApplicability.inspectOn, HEPullApplicability.Input.ofSite, wrongCount, run]) .nil⟩
  | check written length arguments =>
    have same := split_expression written
    have count : target.site.arguments.length = signature.argumentTypes.length := by
      simpa only [← same, List.length_map] using length
    apply Compiles.opened (children :=
      [.arguments signature 1 ((target.site.arguments.map Entry.Value.erase).zip signature.argumentTypes) target.site.caller])
    · intro thread
      exact ⟨thread, by simp [Target.inspect, HEPullApplicability.inspect, HEPullApplicability.inspectOn,
        HEPullApplicability.Input.ofSite, count, run]⟩
    · rw [same]
      exact compile_arguments families signature 1 _ _ arguments

theorem read_policy_signature (signature : SelectedTypePolicy) :
    FirstSuccessRecursiveStrategy.readPolicy signature.functionType = some signature := by
  obtain ⟨decoded, parsed, whole, formals, range⟩ := FirstSuccessRecursiveStrategy.readPolicy_complete signature.isFunction
  have same : decoded = signature := by
    cases decoded
    cases signature
    simp_all
  rwa [same] at parsed

def decision : HEOrderedApplicability.Found → DepthFirstQuery.Decision Diagnostic Witness
  | .selected signature frame => .selected (signature, frame)
  | .exhausted diagnostics => .exhausted diagnostics

theorem tag_selected (signature : SelectedTypePolicy) (choices : List Choice) (frame : Frame)
    (chosen : firstFrame choices = some frame) :
    DepthFirstQuery.firstDecision (tag signature choices) = .selected (signature, frame) := by
  induction choices with
  | nil => cases chosen
  | cons head later ih =>
    cases head with
    | inl diagnostic =>
      exact congrArg (DepthFirstQuery.Decision.prepend diagnostic) (ih chosen)
    | inr actual =>
      have same : actual = frame := Option.some.inj chosen
      subst actual
      rfl

theorem tag_exhausted (signature : SelectedTypePolicy) (choices : List Choice)
    (noWitness : firstFrame choices = none) :
    tag signature choices = (failures choices).map Sum.inl := by
  induction choices with
  | nil => rfl
  | cons head later ih =>
    cases head with
    | inl diagnostic => exact congrArg (fun events => Sum.inl diagnostic :: events) (ih noWitness)
    | inr _ => cases noWitness

theorem compile_scan (families : Families target reads) {types : List Inferred} {result : HEOrderedApplicability.Found}
    (checked : Scan reads target.site.expression target.site.expected target.site.caller types result) (thread : Supply) :
    ∃ reached, DepthFirstQuery.First target.inspect thread (HEPullApplicability.arrows types) (decision result) reached := by
  induction checked generalizing thread with
  | nil => exact ⟨thread, .nil⟩
  | skipFailure _ ih => exact ih thread
  | skipNonFunction skipped _ ih =>
    simpa [HEPullApplicability.arrows, skipped] using ih thread
  | @selected signature rest choices frame checked chosen =>
    obtain ⟨middle, completed⟩ := compile_arrow families signature checked thread
    obtain ⟨reached, committed⟩ := completed.selectBefore (HEPullApplicability.arrows rest) (signature, frame)
      (tag_selected signature choices frame chosen)
    exact ⟨reached, by
      simpa [decision, HEPullApplicability.arrows, read_policy_signature] using committed⟩
  | @rejected signature rest choices result checked noWitness _ ih =>
    obtain ⟨middle, completed⟩ := compile_arrow families signature checked thread
    obtain ⟨reached, tail⟩ := ih middle
    have continued := completed.resumeAfterFailures (failures choices) (tag_exhausted signature choices noWitness) tail
    use reached
    cases result <;>
      simpa [decision, HEPullApplicability.arrows, read_policy_signature, HEOrderedApplicability.Found.prepend,
        DepthFirstQuery.addFailures] using continued

theorem arrows_empty_from_all_failures (family : List Inferred)
    (failed : family.all (fun item => item.error?.isSome) = true) :
    (HEPullApplicability.arrows family : List (Task TypeCursor MatchCursor)) = [] := by
  induction family with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | type _ => simp [Inferred.error?] at failed
    | failure antecedent error =>
      have restFailed := (Bool.and_eq_true_iff.mp failed).2
      exact ih restFailed

/-- The existing exhaustive judgment yields a pull decision. The proof
uses its occurrence derivations, not an equality hypothesis about offers.
For commitment, even this finite adequacy proof does not ask for a
completed derivation of any later arrow. -/
theorem from_batched_plan (families : Families target reads) {offered : List (CallOffer Frame)}
    (checked : Plan reads target.site.expression target.site.operator.erase target.site.expected target.site.caller offered)
    (thread : Supply) :
    ∃ reached, HEPullApplicability.Selection target.store target.policy target.site target.ports thread offered reached := by
  cases checked with
  | operatorFailure declared errors =>
    obtain ⟨reached, seen⟩ := families.operator thread declared
    exact ⟨reached, .operatorFailure seen errors⟩
  | @selected types signature frame declared candidate =>
    obtain ⟨middle, seen⟩ := families.operator thread declared
    obtain ⟨reached, chosen⟩ := compile_scan families candidate middle
    have live : types.all (fun item => item.error?.isSome) = false := by
      cases errors : types.all (fun item => item.error?.isSome) with
      | false => rfl
      | true =>
        rw [arrows_empty_from_all_failures _ errors] at chosen
        cases chosen
    exact ⟨reached, .searched seen live chosen⟩
  | exhausted declared live candidate =>
    obtain ⟨middle, seen⟩ := families.operator thread declared
    obtain ⟨reached, chosen⟩ := compile_scan families candidate middle
    exact ⟨reached, .searched seen live chosen⟩

/-- Two-sided adequacy where the finite snapshot admits a batched plan.
The existence premise is only coverage, not a choice of the desired
outcome. The prefix relation applies even without finite coverage. -/
theorem batched_plan_iff_pull (families : Families target reads) (thread : Supply)
    (covered : ∃ reported, Plan reads target.site.expression target.site.operator.erase target.site.expected
      target.site.caller reported) (offered : List (CallOffer Frame)) :
    Plan reads target.site.expression target.site.operator.erase target.site.expected target.site.caller offered ↔
      ∃ fuel final, (run target.store (HEPullApplicability.plan target.policy target.site target.ports fuel thread)).answer =
        (.decided offered, final) := by
  constructor
  · intro old
    obtain ⟨final, selected⟩ := from_batched_plan families old thread
    obtain ⟨fuel, observed⟩ :=
      (HEPullApplicability.plan_exact target.store target.policy target.site target.ports thread final offered).mpr selected
    exact ⟨fuel, final, observed⟩
  · rintro ⟨fuel, final, observed⟩
    obtain ⟨reported, old⟩ := covered
    obtain ⟨_, selected⟩ := from_batched_plan families old thread
    have actual := (HEPullApplicability.plan_exact target.store target.policy target.site target.ports thread final offered).mp
      ⟨fuel, observed⟩
    rw [(actual.unique selected).1]
    exact old

#print axioms comparison_compiles
#print axioms continue_frame_segments
#print axioms compile_arrow
#print axioms from_batched_plan
#print axioms batched_plan_iff_pull

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullFiniteAgreement
