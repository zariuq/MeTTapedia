module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast

/-!
# Source observations of a cast cursor

The cast judgment is expressed in terms of type occurrences and completed
local comparisons, independently of scheduling tasks. A success or a
limit needs neither a completed type enumeration nor evidence about a
later type. A success does require a completed comparison at its chosen
type, with the full matching family in order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Policy TypeCheckRel checkedFrames)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.DepthFirstQuery (First Expansion)
open HEOrderedApplicability (isTypeSearchLimit)
open HEPullApplicability (Ports pullList)
open TypeReadSupply (Supply)

variable {TypeCursor MatchCursor Key Reply Presentation : Type}

def inspectAt (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected : Atom) (names : Supply) (task : Task TypeCursor MatchCursor Presentation) :=
  (run store (inspect ports before expected names task)).answer

inductive Drain (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation) :
    Supply → MatchCursor → List Presentation → Supply → Prop where
  | done {names cursor reached} :
      (run store (ports.pullMatch names cursor)).answer = (.endOfStream, reached) →
      Drain store ports names cursor [] reached
  | next {names cursor reached frame nextCursor frames final} :
      (run store (ports.pullMatch names cursor)).answer = (.item frame nextCursor, reached) →
      Drain store ports reached nextCursor frames final →
      Drain store ports names cursor (frame :: frames) final

def Comparison (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected actual : Atom) (names : Supply) (frames : List Presentation) (final : Supply) : Prop :=
  ∃ cursor reached, (run store (ports.beginMatches names before expected actual)).answer = (some cursor, reached) ∧
    Drain store ports reached cursor frames final

inductive Walk (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected : Atom) : Supply → TypeCursor → Decision Presentation → Supply → Prop where
  | exhausted {names cursor reached} :
      (run store (ports.pullType names cursor)).answer = (.endOfStream, reached) →
      Walk store ports before expected names cursor (.exhausted []) reached
  | invalid {names cursor reached ascribed diagnostic later decision final} :
      (run store (ports.pullType names cursor)).answer = (.item (.failure ascribed diagnostic) later, reached) →
      isTypeSearchLimit diagnostic = false →
      Walk store ports before expected reached later decision final →
      Walk store ports before expected names cursor decision final
  | limit {names cursor reached ascribed diagnostic later} :
      (run store (ports.pullType names cursor)).answer = (.item (.failure ascribed diagnostic) later, reached) →
      isTypeSearchLimit diagnostic = true →
      Walk store ports before expected names cursor (.selected (.limit diagnostic)) reached
  | rejects {names cursor reached actual later compared decision final} :
      (run store (ports.pullType names cursor)).answer = (.item (.type actual) later, reached) →
      Comparison store ports before expected actual reached [] compared →
      Walk store ports before expected compared later decision final →
      Walk store ports before expected names cursor (decision.prepend actual) final
  | selects {names cursor reached actual later first remaining final} :
      (run store (ports.pullType names cursor)).answer = (.item (.type actual) later, reached) →
      Comparison store ports before expected actual reached (first :: remaining) final →
      Walk store ports before expected names cursor (.selected (.matched actual first remaining)) final

def CastTrace (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (value expected : Atom) (names : Supply) (decision : Decision Presentation) (final : Supply) : Prop :=
  ∃ cursor reached, (run store (ports.beginTypes names before value expected)).answer = (some cursor, reached) ∧
    Walk store ports before expected reached cursor decision final

private def AtEnd (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected : Atom) (actual : Atom) (later : TypeCursor)
    (accumulated : List Presentation) (reached : Supply) (decision : Decision Presentation) (final : Supply) : Prop :=
  match finishMatches (MatchCursor := MatchCursor) actual later accumulated with
  | .children next => First (inspectAt store ports before expected) reached next decision final
  | .accepted commitment => decision = .selected commitment ∧ final = reached
  | _ => False

private theorem replays_children {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before expected names reached task next decision final}
    (suffix : First (inspectAt store ports before expected) reached next decision final)
    (opened : inspectAt store ports before expected names task = (.children next, reached)) :
    First (inspectAt store ports before expected) names [task] decision final :=
  .branch opened (by simpa only [List.append_nil] using suffix)

private theorem Drain.replay {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    (before : Presentation) (expected actual : Atom) (later : TypeCursor)
    {names cursor frames reached} (batch : Drain store ports names cursor frames reached)
    (reversed : List Presentation) {decision final}
    (continues : AtEnd store ports before expected actual later (frames.reverse ++ reversed) reached decision final) :
    First (inspectAt store ports before expected) names [.matches actual later cursor reversed] decision final := by
  induction batch generalizing reversed with
  | @done names cursor reached stopped =>
    cases ended : reversed.reverse with
    | nil =>
      have suffix : First (inspectAt store ports before expected) reached [.mismatch actual, .types later] decision final := by
        simpa [AtEnd, finishMatches, ended] using continues
      exact replays_children suffix (by simp [inspectAt, inspect, run_map, stopped, finishMatches, ended])
    | cons first remaining =>
      have reaches : decision = .selected (.matched actual first remaining) ∧ final = reached := by
        simpa [AtEnd, finishMatches, ended] using continues
      obtain ⟨rfl, rfl⟩ := reaches
      exact .accept (by simp [inspectAt, inspect, run_map, stopped, finishMatches, ended])
  | @next names cursor reached frame nextCursor frames finished advanced _ ih =>
    have suffix := ih (frame :: reversed) (by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using continues)
    exact replays_children suffix (by simp [inspectAt, inspect, run_map, advanced])

theorem Walk.replay {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before expected names cursor decision final} (observed : Walk store ports before expected names cursor decision final) :
    First (inspectAt store ports before expected) names [.types cursor] decision final := by
  induction observed with
  | @exhausted names cursor reached ended =>
    exact .branch (new := []) (reached := reached) (by simp [inspectAt, inspect, run_bind, ended, run]) .nil
  | @invalid names cursor reached ascribed diagnostic later decision final item invalid _ ih =>
    exact replays_children ih (by simp [inspectAt, inspect, run_bind, item, invalid, run])
  | limit item fatal =>
    exact .accept (by simp [inspectAt, inspect, run_bind, item, fatal, run])
  | @rejects names cursor reached actual later compared decision final item rejected _ ih =>
    obtain ⟨opened, started, began, compare⟩ := rejected
    have onward : First (inspectAt store ports before expected) compared [.mismatch actual, .types later]
        (decision.prepend actual) final := .reject (reached := compared) (by rfl) ih
    have drained := compare.replay before expected actual later [] (by
      simpa [AtEnd, finishMatches] using onward)
    exact replays_children drained (by simp [inspectAt, inspect, run_bind, item, run_map, began])
  | @selects names cursor reached actual later first remaining final item selected =>
    obtain ⟨opened, started, began, compare⟩ := selected
    have drained := compare.replay before expected actual later []
      (decision := .selected (.matched actual first remaining)) (final := final) (by simp [AtEnd, finishMatches])
    exact replays_children drained (by simp [inspectAt, inspect, run_bind, item, run_map, began])

theorem CastTrace.selection {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before value expected names decision final} (source : CastTrace store ports before value expected names decision final) :
    Selection store ports before value expected names decision final := by
  obtain ⟨cursor, reached, began, walked⟩ := source
  exact ⟨cursor, reached, began, walked.replay⟩

private inductive Settle (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected actual : Atom) (later : TypeCursor) :
    List Presentation → Supply → Decision Presentation → Supply → Prop where
  | retry {reached decision final} : Walk store ports before expected reached later decision final →
      Settle store ports before expected actual later [] reached (decision.prepend actual) final
  | chosen {first remaining reached} : Settle store ports before expected actual later (first :: remaining) reached
      (.selected (.matched actual first remaining)) reached

private inductive CastWork (TypeCursor MatchCursor Presentation : Type) : List (Task TypeCursor MatchCursor Presentation) → Prop where
  | empty : CastWork TypeCursor MatchCursor Presentation []
  | reading (cursor : TypeCursor) : CastWork TypeCursor MatchCursor Presentation [.types cursor]
  | draining (actual : Atom) (later : TypeCursor) (cursor : MatchCursor) (reversed : List Presentation) :
    CastWork TypeCursor MatchCursor Presentation [.matches actual later cursor reversed]
  | noting (actual : Atom) (later : TypeCursor) : CastWork TypeCursor MatchCursor Presentation [.mismatch actual, .types later]

private def Meaning (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (expected : Atom) (names : Supply) (work : List (Task TypeCursor MatchCursor Presentation))
    (decision : Decision Presentation) (final : Supply) : Prop :=
  match work with
  | [] => decision = .exhausted [] ∧ final = names
  | [.types cursor] => Walk store ports before expected names cursor decision final
  | [.matches actual later cursor reversed] =>
    ∃ frames reached, Drain store ports names cursor frames reached ∧
      Settle store ports before expected actual later (reversed.reverse ++ frames) reached decision final
  | [.mismatch actual, .types later] =>
    ∃ rest, Walk store ports before expected names later rest final ∧ decision = rest.prepend actual
  | _ => False

private theorem reflects {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before expected names work decision final}
    (heard : First (inspectAt store ports before expected) names work decision final) :
    CastWork TypeCursor MatchCursor Presentation work → Meaning store ports before expected names work decision final := by
  induction heard with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | @branch names reached final first saved next decision stepped _ ih =>
    intro shape
    cases shape with
    | noting actual later => simp [inspectAt, inspect, run] at stepped
    | reading cursor =>
      cases looked : (run store (ports.pullType names cursor)).answer with
      | mk event atType =>
        cases event with
        | unavailable => simp [inspectAt, inspect, run_bind, looked, run] at stepped
        | endOfStream =>
          simp [inspectAt, inspect, run_bind, looked, run] at stepped
          obtain ⟨rfl, rfl⟩ := stepped
          obtain ⟨rfl, rfl⟩ := ih .empty
          exact Walk.exhausted looked
        | item item later =>
          cases item with
          | failure ascribed diagnostic =>
            cases limit : isTypeSearchLimit diagnostic with
            | true => simp [inspectAt, inspect, run_bind, looked, run, limit] at stepped
            | false =>
              simp [inspectAt, inspect, run_bind, looked, run, limit] at stepped
              obtain ⟨rfl, rfl⟩ := stepped
              exact Walk.invalid looked limit (ih (.reading later))
          | type actual =>
            cases began : (run store (ports.beginMatches atType before expected actual)).answer with
            | mk opened started =>
              cases opened with
              | none => simp [inspectAt, inspect, run_bind, looked, run_map, began] at stepped
              | some matching =>
                simp [inspectAt, inspect, run_bind, looked, run_map, began] at stepped
                obtain ⟨rfl, rfl⟩ := stepped
                have evidence := ih (.draining actual later matching [])
                simp only [Meaning] at evidence
                obtain ⟨frames, reached, drained, settled⟩ := evidence
                cases settled with
                | retry rest => exact Walk.rejects looked ⟨_, _, began, drained⟩ rest
                | chosen => exact Walk.selects looked ⟨_, _, began, drained⟩
    | draining actual later cursor reversed =>
      cases looked : (run store (ports.pullMatch names cursor)).answer with
      | mk event atMatch =>
        cases event with
        | unavailable => simp [inspectAt, inspect, run_map, looked] at stepped
        | endOfStream =>
          cases accumulated : reversed.reverse with
          | cons first rest => simp [inspectAt, inspect, run_map, looked, finishMatches, accumulated] at stepped
          | nil =>
            simp [inspectAt, inspect, run_map, looked, finishMatches, accumulated] at stepped
            obtain ⟨rfl, rfl⟩ := stepped
            obtain ⟨rest, walked, rfl⟩ := ih (.noting actual later)
            refine ⟨[], atMatch, .done looked, ?_⟩
            simpa only [List.append_nil, accumulated] using Settle.retry walked
        | item frame tail =>
          simp [inspectAt, inspect, run_map, looked] at stepped
          obtain ⟨rfl, rfl⟩ := stepped
          obtain ⟨frames, after, drained, settled⟩ := ih (.draining actual later tail (frame :: reversed))
          refine ⟨frame :: frames, after, .next looked drained, ?_⟩
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using settled
  | @reject names reached final first saved reason decision stepped _ ih =>
    intro shape
    cases shape with
    | noting actual later =>
      simp [inspectAt, inspect, run] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      exact ⟨decision, ih (.reading later), rfl⟩
    | reading cursor =>
      cases looked : (run store (ports.pullType names cursor)).answer with
      | mk event atType =>
        cases event with
        | endOfStream | unavailable => simp [inspectAt, inspect, run_bind, looked, run] at stepped
        | item item later =>
          cases item with
          | failure ascribed diagnostic =>
            cases limit : isTypeSearchLimit diagnostic <;> simp [inspectAt, inspect, run_bind, looked, run, limit] at stepped
          | type actual =>
            cases began : (run store (ports.beginMatches atType before expected actual)).answer with
            | mk opened started => cases opened <;> simp [inspectAt, inspect, run_bind, looked, run_map, began] at stepped
    | draining actual later cursor reversed =>
      cases looked : (run store (ports.pullMatch names cursor)).answer with
      | mk event atMatch =>
        cases event with
        | item | unavailable => simp [inspectAt, inspect, run_map, looked] at stepped
        | endOfStream =>
          cases accumulated : reversed.reverse <;>
            simp [inspectAt, inspect, run_map, looked, finishMatches, accumulated] at stepped
  | @accept names reached first saved witness stepped =>
    intro shape
    cases shape with
    | noting actual later => simp [inspectAt, inspect, run] at stepped
    | reading cursor =>
      cases looked : (run store (ports.pullType names cursor)).answer with
      | mk event atType =>
        cases event with
        | endOfStream | unavailable => simp [inspectAt, inspect, run_bind, looked, run] at stepped
        | item item later =>
          cases item with
          | failure ascribed diagnostic =>
            cases limit : isTypeSearchLimit diagnostic with
            | false => simp [inspectAt, inspect, run_bind, looked, run, limit] at stepped
            | true =>
              simp [inspectAt, inspect, run_bind, looked, run, limit] at stepped
              obtain ⟨rfl, rfl⟩ := stepped
              exact Walk.limit looked limit
          | type actual =>
            cases began : (run store (ports.beginMatches atType before expected actual)).answer with
            | mk opened started => cases opened <;> simp [inspectAt, inspect, run_bind, looked, run_map, began] at stepped
    | draining actual later cursor reversed =>
      cases looked : (run store (ports.pullMatch names cursor)).answer with
      | mk event atMatch =>
        cases event with
        | item | unavailable => simp [inspectAt, inspect, run_map, looked] at stepped
        | endOfStream =>
          cases accumulated : reversed.reverse with
          | nil => simp [inspectAt, inspect, run_map, looked, finishMatches, accumulated] at stepped
          | cons first remaining =>
            simp [inspectAt, inspect, run_map, looked, finishMatches, accumulated] at stepped
            obtain ⟨rfl, rfl⟩ := stepped
            refine ⟨[], atMatch, .done looked, ?_⟩
            simpa only [List.append_nil, accumulated] using Settle.chosen

/-- The scheduler cannot invent an early match, skip a rejected occurrence,
or certify exhaustion while either cursor is unfinished. -/
theorem selection_iff_trace {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before value expected names decision final} :
    Selection store ports before value expected names decision final ↔
      CastTrace store ports before value expected names decision final := by
  constructor
  · rintro ⟨cursor, reached, began, heard⟩
    exact ⟨cursor, reached, began, reflects heard (.reading cursor)⟩
  · exact CastTrace.selection

theorem drain_list_iff {store : Key → Reply} {ports : Ports TypeCursor (List Presentation) Key Reply Presentation}
    (provider : ports.pullMatch = pullList) (names : Supply) (cursor frames : List Presentation) (final : Supply) :
    Drain store ports names cursor frames final ↔ frames = cursor ∧ final = names := by
  induction cursor generalizing names frames final with
  | nil =>
    constructor
    · intro walked
      cases walked with
      | done ended => simp [provider, pullList, run] at ended; exact ⟨rfl, ended.symm⟩
      | next took _ => simp [provider, pullList, run] at took
    · rintro ⟨rfl, rfl⟩
      exact .done (by rw [provider]; rfl)
  | cons head tail ih =>
    constructor
    · intro walked
      cases walked with
      | done ended => simp [provider, pullList, run] at ended
      | next took rest =>
        simp [provider, pullList, run] at took
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := took
        obtain ⟨rfl, rfl⟩ := (ih _ _ _).mp rest
        exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .next (by rw [provider]; rfl) ((ih _ _ _).mpr ⟨rfl, rfl⟩)

/-- A sound comparison relates every supplied frame to source renewal;
an empty completed family excludes every source match. In particular this
condition does not turn an unavailable raw comparison into a negative one. -/
structure Licensed (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply)
    (policy : Policy) (before : Frame) (expected : Atom) : Prop where
  frames : ∀ actual names frames final, Comparison store ports before expected actual names frames final →
    ∀ frame ∈ frames, Frame.TypeRenewRel policy expected actual before frame
  empty : ∀ actual names final, Comparison store ports before expected actual names [] final →
    ∀ output, ¬policy.matching.Rel expected actual before.bindings output

theorem licensed_of_singleton_source {store : Key → Reply} {ports : Ports TypeCursor (List Frame) Key Reply}
    (policy : Policy) (before : Frame) (expected : Atom) (listProvider : ports.pullMatch = pullList)
    (checked : ∀ actual names cursor reached,
      (run store (ports.beginMatches names before expected actual)).answer = (some cursor, reached) →
      ∃ check, TypeCheckRel policy expected before actual check ∧ cursor = checkedFrames [check]) :
    Licensed store ports policy before expected := by
  have source (actual : Atom) (names : Supply) (frames : List Frame) (final : Supply)
      (comparison : Comparison store ports before expected actual names frames final) :
      ∃ check, TypeCheckRel policy expected before actual check ∧ frames = checkedFrames [check] := by
    obtain ⟨cursor, reached, began, drained⟩ := comparison
    obtain ⟨check, checked, same⟩ := checked actual names cursor reached began
    exact ⟨check, checked, ((drain_list_iff listProvider _ _ _ _).mp drained).1.trans same⟩
  constructor
  · intro actual names frames final comparison frame member
    obtain ⟨check, typed, rfl⟩ := source actual names frames final comparison
    cases typed with
    | rejected _ => simp [checkedFrames] at member
    | accepted renewed =>
      obtain rfl := List.mem_singleton.mp (show frame ∈ [_] from member)
      exact renewed
  · intro actual names final comparison
    obtain ⟨check, typed, same⟩ := source actual names [] final comparison
    cases typed with
    | rejected absent => exact absent
    | accepted _ => simp [checkedFrames] at same

def Accounted (certificate : Atom → List Presentation → Prop) (absent : Atom → Prop) : Decision Presentation → Prop
  | .selected (.matched actual first remaining) => certificate actual (first :: remaining)
  | .selected (.limit diagnostic) => isTypeSearchLimit diagnostic = true
  | .exhausted actuals => ∀ actual ∈ actuals, absent actual

theorem Walk.accounted {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before expected names cursor decision final} {certificate : Atom → List Presentation → Prop} {absent : Atom → Prop}
    (positive : ∀ actual started first rest reached,
      Comparison store ports before expected actual started (first :: rest) reached → certificate actual (first :: rest))
    (negative : ∀ actual started reached, Comparison store ports before expected actual started [] reached → absent actual)
    (walked : Walk store ports before expected names cursor decision final) : Accounted certificate absent decision := by
  induction walked with
  | exhausted _ => simp [Accounted]
  | invalid _ _ _ ih => exact ih
  | limit _ fatal => exact fatal
  | selects _ comparison => exact positive _ _ _ _ _ comparison
  | @rejects names cursor reached actual later compared decision final _ comparison _ ih =>
    cases decision with
    | selected verdict => exact ih
    | exhausted rest =>
      intro one member
      rcases List.mem_cons.mp member with rfl | inSuffix
      · exact negative _ _ _ comparison
      · exact ih one inSuffix

def CheckedDecision (policy : Policy) (before : Frame) (expected : Atom) : Decision → Prop :=
  Accounted (fun actual family => ∀ frame ∈ family, Frame.TypeRenewRel policy expected actual before frame)
    (fun actual => ∀ output, ¬policy.matching.Rel expected actual before.bindings output)

theorem Walk.checked {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply}
    {policy before expected names cursor decision final} (contract : Licensed store ports policy before expected)
    (walked : Walk store ports before expected names cursor decision final) :
    CheckedDecision policy before expected decision :=
  walked.accounted (fun actual names first rest final => contract.frames actual names (first :: rest) final)
    contract.empty

theorem CastTrace.checked {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply}
    {policy before value expected names decision final} (contract : Licensed store ports policy before expected)
    (trace : CastTrace store ports before value expected names decision final) :
    CheckedDecision policy before expected decision := by
  obtain ⟨_, _, _, walked⟩ := trace
  exact walked.checked contract

#print axioms Walk.replay
#print axioms CastTrace.selection
#print axioms selection_iff_trace
#print axioms drain_list_iff
#print axioms licensed_of_singleton_source
#print axioms Walk.accounted
#print axioms CastTrace.checked

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast
