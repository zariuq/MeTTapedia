module

public import Mettapedia.Machines.ProgramVisibilityFreshness
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaProgramVisibility

/-!
# The live reading and the best SWI-PeTTa reading

PeTTa code observes the program in three ways: whether a head is a call or
data, the argument modes its type assignments declare, and the clauses a call
selects. A policy chooses when each observation is made
(`PeTTaProgramVisibility`). The policies compared here form one family,
`staged`: call-or-data decisions and argument modes are fixed at one boundary,
and every call selects its clauses in the world where it is entered.

| policy | call or data | argument modes | clauses |
|---|---|---|---|
| the live reading, `live = staged .read` | read | read | read |
| best SWI-PeTTa, `staged .call` | call | call | read |
| stable-fixed staging, `staged .unit` | unit | unit | read |

**The live reading** is the intended PeTTa semantics (`live_laws`). Its
evaluation does not depend on any boundary, entering boundaries is transparent,
unfolding a selected clause is exact, and another policy gives the same
observation exactly when its lookups return the values read along the actual
path. It is the only policy under which every boundary is transparent
(`transparent_everywhere_iff`).

**Best SWI-PeTTa.** SWI-Prolog gives a call the clauses of its predicate as they
stood at the call's entry and keeps them for its answers (the logical update
view). The code of a running clause is never replaced. If every stored
translation is translated again after each covered edit whose footprint it
read, a call runs the decisions that a fresh translation makes at its entry
(`refreshed_decisions_are_call_grain`). No policy that is fresher for
call-or-data decisions or argument modes avoids a lookup by running code after
the call's entry (`lookupFree_iff_le_staged_call`); on every run, such code reads
the reached generation of that head (`Prolog.SWI.CurrencyCheck.check_needed`).
A read pinned to an older generation, such as the entry of a
`db_snapshot_scope/2` scope, is no such lookup, so the best policy is the same
on stock SWI-Prolog and with that extension. Unit staging is call staging at a
site whose translation makes the decisions of the call's entry
(`staged_eq_of_same_decisions`).

**The gap.** The two policies differ only at a lookup of a head whose argument
modes changed after the call's entry, or which gained its first equation after
it (`views_agree_iff`, `run_staged_call_eq_live_iff`). With edit footprints, a
difference needs a covered edit between that entry and that reach whose
footprint holds the head's call-or-data or mode key
(`staged_call_differs_only_inside`); outside, the two agree
(`run_staged_call_eq_live_of_outside_edits`). Editing the equations of a head
that was already defined at the entry is outside the gap, including removing
all of them (`evaluate_staged_call_eq_live`).

**What each policy licenses.** What a policy does at a site is exactly the world
in which it makes each observation (`evaluate_eq_iff_observed`). Two policies
agree on every program only when they are equal (`equivalent_iff_eq`), so
moving observations to another boundary is exact only as a no-op
(`equivalent_retime_iff`). Entering boundaries is exact exactly when no
observation is made at them (`transparent_iff`).

| transformation | statement | `live` | `staged .call` | `staged .unit` |
|---|---|---|---|---|
| unfold the clause a call selected | `unfold_selected` | exact | exact | exact |
| inline a call, unwrap a lambda, drop `eval` | `Transparent · freshEntry` | exact | no | no |
| run a body on its caller's decisions | `Transparent · [.call]` | exact | no | exact |
| run on an older translation | `Transparent · [.unit]` | exact | exact | no |
| ignore a scope's entry | `Transparent · [.scope]` | exact | exact | exact |
| choose clauses ahead of the call | `retime · (· = .clauses)` | no | no | no |
| hoist dispatch to the call's entry | `retime · (· = .dispatch) .call` | no | exact | no |
| hoist dispatch to translation | `retime · (· = .dispatch) .unit` | no | no | exact |
| take dispatch and modes from the call's entry | `retime · (· ≠ .clauses) .call` | no | exact | no |
| take dispatch and modes from translation | `retime · (· ≠ .clauses) .unit` | no | no | exact |

Choosing clauses ahead is exact for a policy that selects clauses at that
boundary (`inline_exact_of_bound_selection`); none of the three does. A
transformation outside its column's licence is still exact on a program whose
observations agree between the two boundaries. Validated reuse
(`DecisionStaging.enterRevalidated_eq_live`, `PeTTaCallGrain.every_call_is_live`)
checks or maintains that agreement.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaReadingTargets

open Mettapedia.Machines
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open ProgramVisibility (Grain Site)
open ProgramVisibilityFreshness (LookupFreeAfter sample_lookupFree_iff retime)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaProgramVisibility (ObservationKind Policy live staged withViews evaluate enter
  enterBoundaries)
open PeTTaWorldSemantics (Expr Model eval evalArgs invokeAtEntry ArgumentMode)
open PeTTaWorldSemantics.DecisionStaging (Capture capture)

variable {World Name Value Edit Candidate : Type}

/-! ## The three policies -/

/-- The live reading is the freshest member of the staged family. -/
theorem staged_read : staged .read = live := by
  funext kind
  cases kind <;> rfl

/-- A policy applied to the lookups of named heads, by observation kind. -/
def byKind (policy : Policy) : ObservationKind × Name → Grain := fun key => policy key.1

theorem forall_kind {property : ObservationKind → Prop} :
    (∀ kind, property kind) ↔ property .dispatch ∧ property .modes ∧ property .clauses := by
  constructor
  · intro all
    exact ⟨all _, all _, all _⟩
  · rintro ⟨dispatch, modes, clauses⟩ kind
    cases kind
    · exact dispatch
    · exact modes
    · exact clauses

/-! ## The live reading -/

/-- The laws of the live reading. The evaluation ignores every boundary;
entering inert boundaries is transparent; a call whose selection is one clause
runs that clause with its argument values in the current world; and another
policy gives the same observation exactly when its lookups return the values
read along the actual path, including lookups that found no definition. -/
theorem live_laws (model : Model World Name Value Edit Candidate) :
    (∀ saved body, evaluate model live saved body = eval model body) ∧
    (∀ saved boundaries body,
      enter model live saved boundaries body = evaluate model live saved body) ∧
    (∀ saved head arguments world candidate, model.candidates world head = [candidate] →
      invokeAtEntry (withViews model live saved) head arguments world =
        model.runCandidate candidate arguments world) ∧
    (∀ {Time Fact Answer : Type} (history : Time → ObservationKind × Name → Fact)
        (policy : Policy)
        (program : ReadOnlyQuery.Program
          (ProgramVisibility.Request Time (ObservationKind × Name)) Fact Answer),
      ProgramVisibility.run history (byKind policy) program =
          ProgramVisibility.run history (byKind live) program ↔
        ReadOnlyQuery.Agrees (ProgramVisibility.lookup history (byKind policy))
          (ProgramVisibility.run history (byKind live) program).reads) := by
  refine ⟨fun saved body => PeTTaProgramVisibility.evaluate_live model saved body,
    fun saved boundaries body =>
      PeTTaProgramVisibility.erase_boundary_live model saved boundaries body,
    fun saved head arguments world candidate selected => ?_,
    fun history policy program =>
      ProgramVisibility.run_eq_iff history (byKind live) (byKind policy) program⟩
  apply PeTTaProgramVisibility.unfold_selected
  rw [PeTTaProgramVisibility.withViews_live]
  exact selected

/-! ## Achievability: decisions recorded by refreshed translations -/

/-- What a translation decides for one head: call or data, and the argument modes. -/
structure Decision where
  callable : Bool
  modes : List ArgumentMode
  deriving DecidableEq

/-- What a translation made in `world` decides for `head`. -/
def decisionAt (model : Model World Name Value Edit Candidate) (world : World) (head : Name) :
    Decision :=
  ⟨!(model.candidates world head).isEmpty, model.argumentModes world head⟩

/-- Code whose call-or-data decisions and argument modes were recorded by a
translation. A call still selects its clauses in the world where it is entered. -/
def withDecisions (model : Model World Name Value Edit Candidate)
    (decisions : Name → Decision) : Model World Name Value Edit Candidate :=
  { model with
    argumentModes := fun _ head => (decisions head).modes
    candidates := fun world head =>
      if (decisions head).callable then model.candidates world head else [] }

private theorem sample_reached {grain : Grain} (below : grain ≠ .read) (saved : Site World)
    (world : World) : grain.sample { saved with reached := world } = grain.sample saved := by
  cases grain
  all_goals first | rfl | exact absurd rfl below

/-- Below read grain, a staged policy runs the decisions that a translation made
at its boundary. Fixing call-or-data decisions and argument modes in code at
that boundary is therefore exact for it. -/
theorem withViews_staged (model : Model World Name Value Edit Candidate) {grain : Grain}
    (below : grain ≠ .read) (saved : Site World) :
    withViews model (staged grain) saved =
      withDecisions model (decisionAt model (grain.sample saved)) := by
  have modes : (withViews model (staged grain) saved).argumentModes =
      (withDecisions model (decisionAt model (grain.sample saved))).argumentModes := by
    funext world head
    simp only [withViews, withDecisions, decisionAt, staged, sample_reached below]
  have candidates : (withViews model (staged grain) saved).candidates =
      (withDecisions model (decisionAt model (grain.sample saved))).candidates := by
    funext world head
    simp only [withViews, withDecisions, decisionAt, staged, sample_reached below]
    show (if (model.candidates (grain.sample saved) head).isEmpty then []
      else model.candidates world head) = _
    by_cases empty : (model.candidates (grain.sample saved) head).isEmpty = true <;>
      simp [empty]
  cases model
  simp only [withViews, withDecisions] at modes candidates ⊢
  rw [modes, candidates]

/-- Two staged policies below read grain evaluate alike at a site whose two
boundaries give the same decisions. Refreshing stored translations by covered
edits gives the translation boundary the decisions of the call's entry, so unit
staging is then call staging. -/
theorem staged_eq_of_same_decisions (model : Model World Name Value Edit Candidate)
    {first second : Grain} (firstBelow : first ≠ .read) (secondBelow : second ≠ .read)
    (saved : Site World)
    (same : decisionAt model (first.sample saved) = decisionAt model (second.sample saved))
    (body : Expr Name Value Edit) :
    evaluate model (staged first) saved body = evaluate model (staged second) saved body := by
  unfold evaluate
  rw [withViews_staged model firstBelow, withViews_staged model secondBelow, same]

/-- Translating again after an edit keeps the source of every stored translation. -/
private theorem refreshed_programs {Key Fact Plan : Type} (store : World → Key → Fact)
    (edits : PeTTaCallGrain.Edits World Key) (stored : List (Capture Key Fact Plan)) :
    (PeTTaCallGrain.refreshed store edits stored).map (·.program) = stored.map (·.program) := by
  induction edits generalizing stored with
  | nil => rfl
  | cons step rest ih =>
      obtain ⟨next, footprint⟩ := step
      simp only [PeTTaCallGrain.refreshed, ih, List.map_map]
      apply List.map_congr_left
      intro saved _
      simp only [Function.comp_apply, PeTTaStagedSemantics.refreshAfter]
      split <;> rfl

/-- Achievability of call grain. Each head's decision is translated when the
program is loaded and translated again after every covered edit whose footprint
it read. Code that runs with the stored decisions, selecting clauses at each
call, is `staged .call` at the entry reached after the edits. Running code makes
no program lookup besides its calls' own. -/
theorem refreshed_decisions_are_call_grain (model : Model World Name Value Edit Candidate)
    (world : World) (edits : PeTTaCallGrain.Edits World Name)
    (covered : PeTTaCallGrain.Covered (decisionAt model) world edits)
    (stored : Name → Capture Name Decision Decision)
    (refreshed : ∀ head, stored head ∈ PeTTaCallGrain.refreshed (decisionAt model) edits
      [capture (decisionAt model world) (.read head .pure)])
    (saved : Site World) (body : Expr Name Value Edit) :
    eval (withDecisions model fun head => (stored head).plan) body =
      evaluate model (staged .call)
        { saved with entered := PeTTaCallGrain.finalWorld world edits } body := by
  have decisions : (fun head => (stored head).plan) =
      decisionAt model (PeTTaCallGrain.finalWorld world edits) := by
    funext head
    have current : stored head =
        capture (decisionAt model (PeTTaCallGrain.finalWorld world edits)) (stored head).program :=
      PeTTaCallGrain.refreshed_current (decisionAt model) world edits covered
        [capture (decisionAt model world) (.read head .pure)]
        (fun saved member => by
          rw [List.mem_singleton.mp member]
          exact PeTTaStagedSemantics.capture_current _ _)
        (stored head) (refreshed head)
    have source : (stored head).program = .read head .pure := by
      have listed := List.mem_map_of_mem (f := (·.program)) (refreshed head)
      rw [refreshed_programs] at listed
      simpa [capture] using listed
    rw [current, source]
    rfl
  rw [decisions]
  show _ = eval (withViews model (staged .call) _) body
  rw [withViews_staged model (by decide)]
  rfl

/-! ## Optimality: nothing fresher without a lookup after the entry -/

/-- Optimality of call grain. Over the lookups of named heads, a policy makes its
call-or-data decisions and argument modes without any lookup after the call's
entry exactly when it is nowhere fresher than `staged .call`. A call looks up its
own clauses where it is entered. Code may still use anything fixed by the entry:
translations refreshed before it, values it carries, and reads pinned to an
earlier generation such as the entry of a `db_snapshot_scope/2` scope. -/
theorem lookupFree_iff_le_staged_call {Time Fact : Type} [Preorder Time] [Nontrivial Fact]
    [Nonempty Name] {site : Site Time} (nested : site.nested)
    (later : ¬ site.reached ≤ site.entered) (policy : Policy) :
    (∀ (kind : ObservationKind) (head : Name), kind ≠ .clauses →
        LookupFreeAfter site.entered (kind, head)
          (fun history : Time → ObservationKind × Name → Fact =>
            history ((policy kind).sample site) (kind, head))) ↔
      ∀ kind, (policy kind).rank ≤ (staged .call kind).rank := by
  constructor
  · intro free kind
    cases kind
    · exact (sample_lookupFree_iff nested later _ _).mp
        (free .dispatch (Classical.arbitrary Name) (by decide))
    · exact (sample_lookupFree_iff nested later _ _).mp
        (free .modes (Classical.arbitrary Name) (by decide))
    · show (policy .clauses).rank ≤ Grain.read.rank
      generalize policy .clauses = grain
      cases grain <;> decide
  · intro bounded kind head notClauses
    apply (sample_lookupFree_iff nested later _ _).mpr
    have bound := bounded kind
    cases kind
    · exact bound
    · exact bound
    · exact absurd rfl notClauses

/-! ## The exact gap between best SWI-PeTTa and the live reading -/

/-- A lookup of `head` in `world` that best SWI-PeTTa answers as the live reading
does: the head's argument modes are those at the call's entry, and a head that
had no equation at the entry still has none. -/
def Settled (model : Model World Name Value Edit Candidate) (entry world : World)
    (head : Name) : Prop :=
  model.argumentModes world head = model.argumentModes entry head ∧
    (model.candidates entry head = [] → model.candidates world head = [])

/-- The exact gap at one lookup: best SWI-PeTTa sees the live argument modes and
candidate clauses exactly when the lookup is settled. -/
theorem views_agree_iff (model : Model World Name Value Edit Candidate) (saved : Site World)
    (world : World) (head : Name) :
    ((withViews model (staged .call) saved).argumentModes world head =
        model.argumentModes world head ∧
      (withViews model (staged .call) saved).candidates world head =
        model.candidates world head) ↔
      Settled model saved.entered world head := by
  simp only [withViews, staged, Grain.sample, Settled]
  constructor
  · rintro ⟨modes, candidates⟩
    refine ⟨modes.symm, fun empty => ?_⟩
    simpa [empty] using candidates.symm
  · rintro ⟨modes, candidates⟩
    refine ⟨modes.symm, ?_⟩
    by_cases empty : model.candidates saved.entered head = []
    · simp [empty, candidates empty]
    · simp [empty]

/-- The two policies observe the same program in every world exactly when every
lookup is settled. -/
theorem withViews_staged_call_eq_live_iff (model : Model World Name Value Edit Candidate)
    (saved : Site World) :
    withViews model (staged .call) saved = withViews model live saved ↔
      ∀ world head, Settled model saved.entered world head := by
  rw [PeTTaProgramVisibility.withViews_live]
  constructor
  · intro same world head
    apply (views_agree_iff model saved world head).mp
    rw [same]
    exact ⟨rfl, rfl⟩
  · intro settled
    have modes : (withViews model (staged .call) saved).argumentModes = model.argumentModes :=
      funext fun world => funext fun head =>
        ((views_agree_iff model saved world head).mpr (settled world head)).1
    have candidates : (withViews model (staged .call) saved).candidates = model.candidates :=
      funext fun world => funext fun head =>
        ((views_agree_iff model saved world head).mpr (settled world head)).2
    cases model
    simp only [withViews] at modes candidates ⊢
    rw [modes, candidates]

/-- Positive control: a program whose run gives no head its first equation and
changes no argument modes after the call's entry has the same evaluation under
both policies, whatever it does to the equations of heads already defined. -/
theorem evaluate_staged_call_eq_live (model : Model World Name Value Edit Candidate)
    (saved : Site World) (settled : ∀ world head, Settled model saved.entered world head)
    (body : Expr Name Value Edit) :
    evaluate model (staged .call) saved body = evaluate model live saved body := by
  unfold evaluate
  rw [(withViews_staged_call_eq_live_iff model saved).mpr settled]

section Lookups

variable {Fact Answer : Type}

/-- The exact gap on observations: best SWI-PeTTa gives the live observation
exactly when every call-or-data and argument-mode lookup on the live path has,
at the call's entry, the value read where its occurrence is reached. Clause
lookups never differ, and a changed and restored definition agrees. -/
theorem run_staged_call_eq_live_iff {Time : Type}
    (history : Time → ObservationKind × Name → Fact)
    (program : ReadOnlyQuery.Program
      (ProgramVisibility.Request Time (ObservationKind × Name)) Fact Answer) :
    ProgramVisibility.run history (byKind (staged .call)) program =
        ProgramVisibility.run history (byKind live) program ↔
      ∀ entry ∈ (ProgramVisibility.run history (byKind live) program).reads,
        entry.1.2.1 ≠ .clauses → history entry.1.1.entered entry.1.2 = entry.2 := by
  rw [ProgramVisibility.run_eq_iff history (byKind live) (byKind (staged .call)) program]
  constructor
  · intro agrees entry member notClauses
    have found := agrees entry member
    obtain ⟨⟨site, kind, head⟩, value⟩ := entry
    cases kind
    · exact found
    · exact found
    · exact absurd rfl notClauses
  · intro settled entry member
    have read := ReadOnlyQuery.run_agrees
      (ProgramVisibility.lookup history (byKind live)) program entry member
    have entryValue := settled entry member
    obtain ⟨⟨site, kind, head⟩, value⟩ := entry
    cases kind
    · exact entryValue (by simp)
    · exact entryValue (by simp)
    · exact read

variable {steps : Nat}

/-- The gap through edit footprints: when no covered edit between a call's entry
and the reach of an occurrence in it has that occurrence's call-or-data or
argument-mode key in its footprint, the two policies give the same observation. -/
theorem run_staged_call_eq_live_of_outside_edits
    (history : VersionedValidation.History steps (ObservationKind × Name) Fact)
    (footprint : Fin steps → ObservationKind × Name → Bool)
    (covered : ∀ i, PeTTaStagedSemantics.Within
      (history i.castSucc) (history i.succ) (footprint i))
    (program : ReadOnlyQuery.Program
      (ProgramVisibility.Request (Cut steps) (ObservationKind × Name)) Fact Answer)
    (nested : ∀ entry ∈ (ProgramVisibility.run history (byKind live) program).reads,
      entry.1.1.entered ≤ entry.1.1.reached)
    (outside : ∀ entry ∈ (ProgramVisibility.run history (byKind live) program).reads,
      entry.1.2.1 ≠ .clauses → ∀ i : Fin steps,
        entry.1.1.entered ≤ i.castSucc → i.succ ≤ entry.1.1.reached →
          footprint i entry.1.2 = false) :
    ProgramVisibility.run history (byKind (staged .call)) program =
      ProgramVisibility.run history (byKind live) program := by
  apply (run_staged_call_eq_live_iff history program).mpr
  intro entry member decision
  have unchanged := VersionedValidation.eq_of_steps (f := fun time => history time entry.1.2)
    (nested entry member)
    (fun i lo hi => (covered i entry.1.2 (outside entry member decision i lo hi)).symm)
  exact unchanged.symm.trans
    (ReadOnlyQuery.run_agrees (ProgramVisibility.lookup history (byKind live)) program entry member)

/-- A run on which the two policies differ has, on the live path, a
call-or-data or argument-mode lookup and a covered edit between its call's
entry and its reach whose footprint contains its key. -/
theorem staged_call_differs_only_inside
    (history : VersionedValidation.History steps (ObservationKind × Name) Fact)
    (footprint : Fin steps → ObservationKind × Name → Bool)
    (covered : ∀ i, PeTTaStagedSemantics.Within
      (history i.castSucc) (history i.succ) (footprint i))
    (program : ReadOnlyQuery.Program
      (ProgramVisibility.Request (Cut steps) (ObservationKind × Name)) Fact Answer)
    (nested : ∀ entry ∈ (ProgramVisibility.run history (byKind live) program).reads,
      entry.1.1.entered ≤ entry.1.1.reached)
    (different : ProgramVisibility.run history (byKind (staged .call)) program ≠
      ProgramVisibility.run history (byKind live) program) :
    ∃ entry ∈ (ProgramVisibility.run history (byKind live) program).reads,
      entry.1.2.1 ≠ .clauses ∧ ∃ i : Fin steps, entry.1.1.entered ≤ i.castSucc ∧
        i.succ ≤ entry.1.1.reached ∧ footprint i entry.1.2 = true := by
  by_contra inside
  apply different
  apply run_staged_call_eq_live_of_outside_edits history footprint covered program nested
  intro entry member decision i lo hi
  by_contra hit
  exact inside ⟨entry, member, decision, i, lo, hi, by simpa using hit⟩

end Lookups

/-! ## A policy is the worlds it observes -/

/-- The world in which an observation of `kind` is made when the occurrence
is reached in `world`. -/
def observedIn (policy : Policy) (saved : Site World) (world : World)
    (kind : ObservationKind) : World :=
  (policy kind).sample { saved with reached := world }

/-- Equal observed worlds give equal evaluation, effects and resumptions
included. -/
theorem evaluate_eq_of_observed (model : Model World Name Value Edit Candidate)
    {first second : Policy} {older newer : Site World}
    (same : ∀ world kind, observedIn first older world kind = observedIn second newer world kind)
    (body : Expr Name Value Edit) :
    evaluate model first older body = evaluate model second newer body := by
  apply PeTTaProgramVisibility.evaluate_eq_of_views model first second older newer _ _ body
  · intro world name
    exact congrArg (fun sample => model.argumentModes sample name) (same world .modes)
  · intro world name
    change (if (model.candidates (observedIn first older world .dispatch) name).isEmpty then []
        else model.candidates (observedIn first older world .clauses) name) =
      (if (model.candidates (observedIn second newer world .dispatch) name).isEmpty then []
        else model.candidates (observedIn second newer world .clauses) name)
    rw [same world .dispatch, same world .clauses]

section Probe

/-- One application to the value `1`. -/
private def probe : Expr Unit Nat Empty := .apply () (.cons (.value 1) .nil)

private def answerOf : Trace World Nat → Option Nat
  | .done _ => none
  | .answer value _ _ => some value

/-- One head and no edits. A held argument is `0`, data adds `20` to its
arguments, and the candidates answer `10` and `11`. -/
private def probeModel (modes : World → List ArgumentMode) (candidates : World → List Bool) :
    Model World Unit Nat Empty Bool where
  update edit := edit.elim
  editValue edit := edit.elim
  argumentModes world _ := modes world
  holdArgument _ := 0
  data _ arguments := 20 + arguments.sum
  candidates world _ := candidates world
  runCandidate candidate _ := PeTTaWorldSemantics.Search.pure (if candidate then 10 else 11)

private def argumentFor : List ArgumentMode → Nat
  | .hold :: _ => 0
  | _ => 1

private def answerFor (argument : Nat) : List Bool → Option Nat
  | [] => some (20 + argument)
  | first :: _ => some (if first then 10 else 11)

private theorem answer_eval_probe (view : Model World Unit Nat Empty Bool)
    (held : view.holdArgument (.value 1) = 0)
    (data : ∀ arguments, view.data () arguments = 20 + arguments.sum)
    (run : ∀ candidate arguments, view.runCandidate candidate arguments =
      PeTTaWorldSemantics.Search.pure (if candidate then 10 else 11)) (world : World) :
    answerOf (eval view probe world) =
      answerFor (argumentFor (view.argumentModes world ())) (view.candidates world ()) := by
  have arguments : ∀ modes : List ArgumentMode, evalArgs view modes (.cons (.value 1) .nil) =
      PeTTaWorldSemantics.Search.pure [if argumentFor modes = 0 then 0 else 1] := by
    intro modes
    rcases modes with _ | ⟨_ | _, modes⟩ <;>
      simp [evalArgs, argumentFor, PeTTaWorldSemantics.eval, held]
  simp only [probe, PeTTaWorldSemantics.eval]
  rw [arguments, PeTTaWorldSemantics.Search.pure_bind]
  simp only [invokeAtEntry]
  cases view.candidates world () with
  | nil =>
      simp only [PeTTaWorldSemantics.Search.pure, answerOf, answerFor, data]
      rcases view.argumentModes world () with _ | ⟨_ | _, _⟩ <;> simp [argumentFor]
  | cons first rest =>
      simp only [Search.superpose, Search.bind, Trace.bind, run, PeTTaWorldSemantics.Search.pure,
        Trace.append, answerOf, answerFor]

private theorem answer_probe (modes : World → List ArgumentMode)
    (candidates : World → List Bool) (policy : Policy) (saved : Site World) (world : World) :
    answerOf (evaluate (probeModel modes candidates) policy saved probe world) =
      answerFor (argumentFor (modes (observedIn policy saved world .modes)))
        (if (candidates (observedIn policy saved world .dispatch)).isEmpty then []
          else candidates (observedIn policy saved world .clauses)) :=
  answer_eval_probe _ rfl (fun _ => rfl) (fun _ _ => rfl) world

/-- Agreement on every program at one starting world forces the same observed
world for each observation there. The witnesses are single applications: a
changed clause world selects another candidate, a changed mode world holds the
argument, and a changed dispatch world turns a call into data. -/
theorem observed_eq_of_evaluate {first second : Policy} {older newer : Site World}
    {world : World}
    (same : ∀ (Name Value Edit Candidate : Type) (model : Model World Name Value Edit Candidate)
      (body : Expr Name Value Edit),
      evaluate model first older body world = evaluate model second newer body world) :
    ∀ kind, observedIn first older world kind = observedIn second newer world kind := by
  classical
  have answers := fun modes candidates =>
    (answer_probe modes candidates first older world).symm.trans
      ((congrArg answerOf (same Unit Nat Empty Bool (probeModel modes candidates) probe)).trans
        (answer_probe modes candidates second newer world))
  have clauses : observedIn first older world .clauses = observedIn second newer world .clauses := by
    by_contra differ
    have := answers (fun _ => [])
      (fun sample => [decide (sample = observedIn first older world .clauses)])
    simp [answerFor, Ne.symm differ] at this
  have modes : observedIn first older world .modes = observedIn second newer world .modes := by
    by_contra differ
    have := answers
      (fun sample => if sample = observedIn first older world .modes then [.hold] else [.evaluate])
      (fun _ => [])
    simp [answerFor, argumentFor, Ne.symm differ] at this
  have dispatch :
      observedIn first older world .dispatch = observedIn second newer world .dispatch := by
    by_contra differ
    by_cases atFirst :
        observedIn first older world .clauses = observedIn first older world .dispatch
    · have := answers (fun _ => [])
        (fun sample => if sample = observedIn second newer world .dispatch then [] else [true])
      simp [answerFor, argumentFor, differ, atFirst] at this
    · have := answers (fun _ => [])
        (fun sample => if sample = observedIn first older world .dispatch then [] else [true])
      simp [answerFor, argumentFor, Ne.symm differ, atFirst, ← clauses] at this
  exact forall_kind.mpr ⟨dispatch, modes, clauses⟩

end Probe

/-- Two policies at two sites agree on every program exactly when they observe
in the same world for every observation at every world. -/
theorem evaluate_eq_iff_observed {first second : Policy} {older newer : Site World} :
    (∀ (Name Value Edit Candidate : Type) (model : Model World Name Value Edit Candidate)
      (body : Expr Name Value Edit),
      evaluate model first older body = evaluate model second newer body) ↔
    ∀ world kind, observedIn first older world kind = observedIn second newer world kind :=
  ⟨fun same world => observed_eq_of_evaluate fun _ _ _ _ model body =>
      congrFun (same _ _ _ _ model body) world,
    fun same _ _ _ _ model body => evaluate_eq_of_observed model same body⟩

/-! ## Distinct policies are distinguishable -/

/-- A site whose boundaries are the grains themselves, reached at `read`. -/
def labelled : Site Grain := ⟨.unit, .scope, .call, .read⟩

theorem observedIn_labelled (policy : Policy) (kind : ObservationKind) :
    observedIn policy labelled .read kind = policy kind := by
  unfold observedIn
  generalize policy kind = grain
  cases grain <;> rfl

/-- Agreement on every program, model and site. -/
def Equivalent (first second : Policy) : Prop :=
  ∀ (World Name Value Edit Candidate : Type) (model : Model World Name Value Edit Candidate)
    (saved : Site World) (body : Expr Name Value Edit),
    evaluate model first saved body = evaluate model second saved body

/-- Each observation's grain is observable: two policies are equivalent only
when they are equal. -/
theorem equivalent_iff_eq {first second : Policy} : Equivalent first second ↔ first = second := by
  constructor
  · intro same
    funext kind
    have observed := observed_eq_of_evaluate (older := labelled) (newer := labelled)
      (world := .read)
      (fun _ _ _ _ model body => congrFun (same Grain _ _ _ _ model labelled body) .read) kind
    rwa [observedIn_labelled, observedIn_labelled] at observed
  · rintro rfl _ _ _ _ _ _ _ _
    rfl

/-- Making the moved observations at `grain` instead: hoisting dispatch,
choosing clauses ahead of the call, or taking a translation's decisions from
another boundary. It is exact only as a no-op. The lookup-level counterpart
is `ProgramVisibilityFreshness.retime_exact_iff`. -/
theorem equivalent_retime_iff {policy : Policy} {moved : ObservationKind → Prop}
    [DecidablePred moved] {grain : Grain} :
    Equivalent (retime policy moved grain) policy ↔ ∀ kind, moved kind → policy kind = grain := by
  rw [equivalent_iff_eq]
  constructor
  · intro same kind isMoved
    have atKind := congrFun same kind
    simp only [retime, isMoved, if_true] at atKind
    exact atKind.symm
  · intro unchanged
    funext kind
    by_cases isMoved : moved kind
    · simp [retime, isMoved, unchanged kind isMoved]
    · simp [retime, isMoved]

/-! ## Entering boundaries -/

theorem sample_enterBoundaries (grain : Grain) (boundaries : List Grain) (saved : Site World)
    (entry world : World) :
    grain.sample { enterBoundaries boundaries saved entry with reached := world } =
      if grain ≠ .read ∧ grain ∈ boundaries then entry
      else grain.sample { saved with reached := world } := by
  cases grain <;> simp [enterBoundaries, Grain.sample]

/-- Entering the listed boundaries is exact for every program. -/
def Transparent (policy : Policy) (boundaries : List Grain) : Prop :=
  ∀ (World Name Value Edit Candidate : Type) (model : Model World Name Value Edit Candidate)
    (saved : Site World) (body : Expr Name Value Edit),
    enter model policy saved boundaries body = evaluate model policy saved body

/-- Entering boundaries is exact exactly when no observation is made at any
of them. -/
theorem transparent_iff {policy : Policy} {boundaries : List Grain} :
    Transparent policy boundaries ↔ ∀ kind, policy kind = .read ∨ policy kind ∉ boundaries := by
  constructor
  · intro exact kind
    by_contra made
    simp only [not_or, not_not] at made
    have observed := observed_eq_of_evaluate (older := enterBoundaries boundaries labelled .read)
      (newer := labelled) (world := .read)
      (fun _ _ _ _ model body => congrFun (exact Grain _ _ _ _ model labelled body) .read) kind
    unfold observedIn at observed
    rw [sample_enterBoundaries, if_pos made] at observed
    rw [← observedIn, observedIn_labelled] at observed
    exact made.1 observed.symm
  · intro unmade _ _ _ _ _ model saved body
    funext world
    apply congrFun (evaluate_eq_of_observed model _ body) world
    intro reached kind
    unfold observedIn
    rw [sample_enterBoundaries]
    rcases unmade kind with atRead | absent
    · simp [atRead]
    · simp [absent]

/-- Only the live reading makes every boundary transparent: wrapping is exact. -/
theorem transparent_everywhere_iff {policy : Policy} :
    (∀ boundaries, Transparent policy boundaries) ↔ policy = live := by
  constructor
  · intro exact
    funext kind
    have either := transparent_iff.mp (exact [.unit, .scope, .call]) kind
    show policy kind = .read
    generalize policy kind = grain at either
    cases grain <;> simp_all
  · rintro rfl boundaries
    exact transparent_iff.mpr fun _ => .inl rfl

/-- A fresh translation entered at a call: a called body, a lambda's body, and
an `eval`, in an implementation that translates or refreshes them at their
entry. -/
def freshEntry : List Grain := [.unit, .call]

/-! ## What each policy licenses -/

/-- Inlining is exact where clauses are selected at a boundary. If a policy makes
its call-or-data decision and its clause selection at boundaries, and that
selection is one clause, the call runs that clause in every world where it is
reached. -/
theorem inline_exact_of_bound_selection (model : Model World Name Value Edit Candidate)
    (policy : Policy) (dispatch : policy .dispatch ≠ .read) (clauses : policy .clauses ≠ .read)
    (saved : Site World) (head : Name) (arguments : List Value) {candidate : Candidate}
    (callable : model.candidates ((policy .dispatch).sample saved) head ≠ [])
    (selected : model.candidates ((policy .clauses).sample saved) head = [candidate])
    (world : World) :
    invokeAtEntry (withViews model policy saved) head arguments world =
      model.runCandidate candidate arguments world := by
  apply PeTTaProgramVisibility.unfold_selected
  simp only [withViews, sample_reached dispatch, sample_reached clauses, selected]
  cases entryCandidates : model.candidates ((policy .dispatch).sample saved) head with
  | nil => exact absurd entryCandidates callable
  | cons first rest => rfl

/-- The live reading licenses inlining and every unwrapping, and no early
observation. -/
theorem live_licenses :
    Transparent live freshEntry ∧ Transparent live [.call] ∧ Transparent live [.scope] ∧
      Transparent live [.unit] ∧
    ¬ Equivalent (retime live (· = .clauses) .unit) live ∧
      ¬ Equivalent (retime live (· = .clauses) .call) live ∧
    ¬ Equivalent (retime live (· = .dispatch) .call) live ∧
      ¬ Equivalent (retime live (· = .dispatch) .unit) live ∧
    ¬ Equivalent (retime live (· ≠ .clauses) .call) live ∧
      ¬ Equivalent (retime live (· ≠ .clauses) .unit) live := by
  simp [transparent_iff, equivalent_retime_iff, forall_kind, live]

/-- Best SWI-PeTTa licenses running on older translations and decisions at the
call's entry, but not inlining. -/
theorem stagedCall_licenses :
    ¬ Transparent (staged .call) freshEntry ∧ ¬ Transparent (staged .call) [.call] ∧
      Transparent (staged .call) [.scope] ∧ Transparent (staged .call) [.unit] ∧
    ¬ Equivalent (retime (staged .call) (· = .clauses) .unit) (staged .call) ∧
      ¬ Equivalent (retime (staged .call) (· = .clauses) .call) (staged .call) ∧
    Equivalent (retime (staged .call) (· = .dispatch) .call) (staged .call) ∧
      ¬ Equivalent (retime (staged .call) (· = .dispatch) .unit) (staged .call) ∧
    Equivalent (retime (staged .call) (· ≠ .clauses) .call) (staged .call) ∧
      ¬ Equivalent (retime (staged .call) (· ≠ .clauses) .unit) (staged .call) := by
  simp [transparent_iff, equivalent_retime_iff, forall_kind, staged, freshEntry]

/-- Unit staging licenses running bodies on their caller's decisions and
decisions at translation, but not inlining through a fresh entry. -/
theorem stagedUnit_licenses :
    ¬ Transparent (staged .unit) freshEntry ∧ Transparent (staged .unit) [.call] ∧
      Transparent (staged .unit) [.scope] ∧ ¬ Transparent (staged .unit) [.unit] ∧
    ¬ Equivalent (retime (staged .unit) (· = .clauses) .unit) (staged .unit) ∧
      ¬ Equivalent (retime (staged .unit) (· = .clauses) .call) (staged .unit) ∧
    ¬ Equivalent (retime (staged .unit) (· = .dispatch) .call) (staged .unit) ∧
      Equivalent (retime (staged .unit) (· = .dispatch) .unit) (staged .unit) ∧
    ¬ Equivalent (retime (staged .unit) (· ≠ .clauses) .call) (staged .unit) ∧
      Equivalent (retime (staged .unit) (· ≠ .clauses) .unit) (staged .unit) := by
  simp [transparent_iff, equivalent_retime_iff, forall_kind, staged, freshEntry]

#print axioms staged_read
#print axioms live_laws
#print axioms withViews_staged
#print axioms staged_eq_of_same_decisions
#print axioms refreshed_decisions_are_call_grain
#print axioms lookupFree_iff_le_staged_call
#print axioms views_agree_iff
#print axioms withViews_staged_call_eq_live_iff
#print axioms evaluate_staged_call_eq_live
#print axioms run_staged_call_eq_live_iff
#print axioms run_staged_call_eq_live_of_outside_edits
#print axioms staged_call_differs_only_inside
#print axioms evaluate_eq_of_observed
#print axioms observed_eq_of_evaluate
#print axioms evaluate_eq_iff_observed
#print axioms equivalent_iff_eq
#print axioms equivalent_retime_iff
#print axioms transparent_iff
#print axioms transparent_everywhere_iff
#print axioms inline_exact_of_bound_selection
#print axioms live_licenses
#print axioms stagedCall_licenses
#print axioms stagedUnit_licenses

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaReadingTargets
