module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReads
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaExecution
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingSpec
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseBeta

/-!
# Reusing a reached rule read

The read starts with the active profile and resolved visibility. It then
reads the entire matching part of each member slice, even if it is empty.
The observation omits query-local ranks, not occurrence identities. The same
read can be used for a fresh call, a retained premise, or an admission check;
the protocol for each is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReplay

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program Reads Observation checkReads checkReads_iff
  run run_eq_of_agrees flatTraverse run_flatTraverse)
open ProfiledRuleReads (RuleForms selects)
open ReachedRuleReads (Clause Source reached readSlice readSlice_selected)
open EquationCursorVisibility (Slice regionKeys sliceAt visit)
open EquationCursorEditTraces (View)

variable {Member Entry : Type}

abbrev Rules (Member Entry : Type) := List (Source Member Entry × Clause)

structure World (Member Entry : Type) where
  forms : RuleForms
  /-- Peers of the requested name supplied by the resolved alias class. -/
  aliases : String → List String
  visible : View Member Entry

def sameHead (aliases : List String) (written requested : String) : Bool :=
  written == requested || aliases.contains written

/-- A member's own portion or (for the root) its imported prefix.
The endpoints are obtained at the current cut, not saved as raw ranks. -/
abbrev sliceOf (view : View Member Entry) : Member → Bool → Slice Member :=
  sliceAt view.store view.imported

inductive Read (Member : Type) where
  | forms
  | resolved (name : String)
  | rules (directional namedOnly : Bool) (name : String) (aliases : List String)
      (member : Member) (importedPart : Bool)
  deriving DecidableEq

inductive Seen (Member Entry : Type) where
  | forms (directional namedOnly : Bool)
  | resolved (root : Member) (links : List Member) (aliases : List String)
  | rules (word : Rules Member Entry)
  deriving DecidableEq

def readRegion (atomOf : Entry → Atom) (view : View Member Entry)
    (forms : RuleForms) (name : String) (aliases : List String) (s : Slice Member) :
    Rules Member Entry :=
  readSlice forms (sameHead aliases) name atomOf view.store s

def viewAt (atomOf : Entry → Atom) (world : World Member Entry) : Read Member → Seen Member Entry
  | .forms => .forms world.forms.directional world.forms.namedOnly
  | .resolved name => .resolved world.visible.root world.visible.links (world.aliases name)
  | .rules directed named name aliases member importedPart =>
      .rules (readRegion atomOf world.visible ⟨directed, named⟩ name aliases
        (sliceOf world.visible member importedPart))

def query (name : String) : Program (Read Member) (Seen Member Entry) (Rules Member Entry) :=
  .read .forms fun
    | .forms directional namedOnly => .read (.resolved name) fun
        | .resolved root links peers =>
          flatTraverse (regionKeys root links) (fun (member, importedPart) =>
            .read (.rules directional namedOnly name peers member importedPart) fun
              | .rules word => .pure word
              | _ => .pure [])
        | _ => .pure []
    | _ => .pure []

private theorem keys_give_itinerary (view : View Member Entry) :
    (regionKeys view.root view.links).map (fun p => sliceOf view p.1 p.2) =
      EquationCursorVisibility.itinerary view.store view.imported view.root view.links :=
  rfl

theorem query_exact (atomOf : Entry → Atom) (world : World Member Entry) (name : String) :
    (run (viewAt atomOf world) (query name)).answer =
      reached world.forms (sameHead (world.aliases name)) name atomOf world.visible := by
  unfold query
  simp only [run, viewAt, run_flatTraverse]
  unfold reached
  rw [← keys_give_itinerary world.visible, List.flatMap_map]
  rfl

theorem replay_exact [DecidableEq Member] [DecidableEq Entry] (atomOf : Entry → Atom)
    (first current : World Member Entry) (name : String)
    (valid : checkReads (viewAt atomOf current) (run (viewAt atomOf first) (query name)).reads = true) :
    reached current.forms (sameHead (current.aliases name)) name atomOf current.visible =
      reached first.forms (sameHead (first.aliases name)) name atomOf first.visible := by
  rw [← query_exact atomOf current, ← query_exact atomOf first]
  exact congrArg Observation.answer
    (run_eq_of_agrees (viewAt atomOf first) (viewAt atomOf current) (query name)
      ((checkReads_iff _ _).mp valid))

theorem check_exact [DecidableEq Member] [DecidableEq Entry] (atomOf : Entry → Atom)
    (first current : World Member Entry) (name : String) :
    checkReads (viewAt atomOf current) (run (viewAt atomOf first) (query name)).reads = true ↔
      current.forms.directional = first.forms.directional ∧
      current.forms.namedOnly = first.forms.namedOnly ∧
      current.visible.root = first.visible.root ∧ current.visible.links = first.visible.links ∧
      current.aliases name = first.aliases name ∧
      ∀ p ∈ regionKeys first.visible.root first.visible.links,
        readRegion atomOf current.visible first.forms name (first.aliases name)
            (sliceOf current.visible p.1 p.2) =
          readRegion atomOf first.visible first.forms name (first.aliases name)
            (sliceOf first.visible p.1 p.2) := by
  let regions := regionKeys first.visible.root first.visible.links
  let key := fun p : Member × Bool => Read.rules first.forms.directional first.forms.namedOnly
    name (first.aliases name) p.1 p.2
  have observations :
      (run (viewAt atomOf first) (query name)).reads =
        Mettapedia.Machines.ReadOnlyQuery.samples (viewAt atomOf first)
          (.forms :: .resolved name :: regions.map key) := by
    simp only [query, run, viewAt, Mettapedia.Machines.ReadOnlyQuery.run_flatTraverse_reads,
      Mettapedia.Machines.ReadOnlyQuery.samples, List.map_cons, List.map_map, regions, key]
    rw [← List.map_eq_flatMap]
    rfl
  rw [checkReads_iff, observations, Mettapedia.Machines.ReadOnlyQuery.agrees_samples_iff]
  simp only [List.forall_mem_cons, List.forall_mem_map, viewAt, Seen.forms.injEq, Seen.resolved.injEq,
    Seen.rules.injEq, key, regions, and_assoc]

section Erasure

open EquationCursorRankTransport (rebase rebaseLocalReceipt visit_delete_unselected)
open EquationCursorEditTraces (erase)

private theorem erase_at_split (before after : List Entry) (removed : Entry) :
    (before ++ removed :: after).eraseIdx before.length = before ++ after := by
  induction before with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem kept_region [DecidableEq Member] (atomOf : Entry → Atom) (view : View Member Entry)
    (forms : RuleForms) (name : String) (aliases : List String) (member : Member)
    (before after : List Entry) (removed : Entry)
    (layout : view.store member = before ++ removed :: after)
    (ignored : selects forms (sameHead aliases) name atomOf removed = false)
    (other : Member) (importedPart : Bool) :
    let updated := erase view ⟨member, before.length⟩
    readRegion atomOf updated forms name aliases (sliceOf updated other importedPart) =
      readRegion atomOf view forms name aliases (sliceOf view other importedPart) := by
  dsimp only
  by_cases same : other = member
  · subst other
    let live := erase view ⟨member, before.length⟩
    let prior := sliceOf view member importedPart
    have atMember : prior.member = member := by cases importedPart <;> rfl
    have store : live.store member = before ++ after := by
      simp [live, erase, layout, erase_at_split]
    have prefixSize : live.imported member = rebase before.length (view.imported member) := by
      simp [live, erase]
    have size : (before ++ after).length = rebase before.length (view.store member).length := by
      rw [layout]
      simp only [List.length_append, List.length_cons, rebase]
      rw [ite_eq_left (by omega)]
      omega
    have rebased : sliceOf live member importedPart =
        ⟨member, rebase before.length prior.lower, rebase before.length prior.upper⟩ := by
      cases importedPart
      · simp [prior, sliceOf, sliceAt, store, prefixSize, size]
      · simp [prior, sliceOf, sliceAt, prefixSize, rebase]
    have scan :
        visit live.store (selects forms (sameHead aliases) name atomOf) (sliceOf live member importedPart) =
          (visit view.store (selects forms (sameHead aliases) name atomOf) prior).map
            (rebaseLocalReceipt before.length) := by
      rw [rebased]
      simpa only [visit, store, atMember, layout] using
        visit_delete_unselected (selects forms (sameHead aliases) name atomOf) before after removed
          ignored prior.lower prior.upper
    change readRegion atomOf live forms name aliases (sliceOf live member importedPart) =
      readRegion atomOf view forms name aliases prior
    simp only [readRegion, readSlice_selected]
    have memberAt : (sliceOf live member importedPart).member = prior.member := by rw [rebased]; cases importedPart <;> rfl
    rw [scan, memberAt, List.filterMap_map]
    rfl
  · cases importedPart <;>
      simp [readRegion, readSlice_selected, sliceOf, sliceAt, erase, visit, Function.update_of_ne same]

/-- This check is derived from the removed occurrence and the live alias
class, rather than assuming that the answer after removal is unchanged. -/
theorem unselected_erasure_validates [DecidableEq Member] [DecidableEq Entry]
    (atomOf : Entry → Atom) (old : World Member Entry) (name : String)
    (member : Member) (before after : List Entry) (removed : Entry)
    (layout : old.visible.store member = before ++ removed :: after)
    (ignored : selects old.forms (sameHead (old.aliases name)) name atomOf removed = false) :
    let live := { old with visible := erase old.visible ⟨member, before.length⟩ }
    checkReads (viewAt atomOf live) (run (viewAt atomOf old) (query name)).reads = true := by
  apply (check_exact ..).mpr
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun (other, importedPart) _ =>
    kept_region atomOf old.visible old.forms name (old.aliases name) member before after removed
      layout ignored other importedPart⟩

end Erasure

/-! An actual scoped suspension consumes the very observations used by
the fresh/head query. A changed read is checked before resuming the saved
premise; neither a finished witness nor a new pause is emitted. -/

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
  (Judgments OpenScopes Pending Premise Progress Retained)

def premise {F : Judgments} {A : Type} (name : String)
    (next : Rules Member Entry → Pending F A) : Premise F (Read Member) (Seen Member Entry) A :=
  Mettapedia.Machines.ReadOnlyQuery.map next (query name)

theorem changed_before_resume [DecidableEq Member] [DecidableEq Entry]
    {F : Judgments} [DecidableEq F.Context] {A : Type} (name : String)
    (next : Rules Member Entry → Pending F A) (kept : Retained (premise name next))
    (atomOf : Entry → Atom) (current : World Member Entry)
    (scopes : OpenScopes F.Context) (fuel : Nat)
    (changed : checkReads (viewAt atomOf current) kept.reads = false) :
    kept.review scopes (viewAt atomOf current) fuel = none := by
  simp [Retained.review, changed]

section Publication

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames Step)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation (Ticket)

universe uO uT uH uS uF uW
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {F : Judgments} [DecidableEq F.Context]
  {Witness : {s : State} → Firing s → Type uW}

/-- The live rule read is a premise of the existing atomic publication,
independent of checking the firing's writes. No accepted step can publish
a stale premise, even if the ordinary write authorization still holds. -/
theorem changed_rule_read_refuses_publication [DecidableEq Member] [DecidableEq Entry]
    (base : Step X O State Firing) (scopes : State → OpenScopes F.Context)
    (atomOf : Entry → Atom) (worlds : State → World Member Entry)
    (ticket : ∀ {s : State} (f : Firing s), Ticket F (Read Member) (Seen Member Entry) (Witness f))
    {state : State} (firing : Firing state)
    (changed : checkReads (viewAt atomOf (worlds state)) (ticket firing).receipt.reads = false) :
    ¬(Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.OnStep.restrict
      base scopes (fun s => viewAt atomOf (worlds s)) ticket).Admits firing := by
  apply Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.OnStep.changed_observation_refuses
  intro agrees
  have accepted := (checkReads_iff _ _).mpr agrees
  rw [changed] at accepted
  cases accepted

end Publication

section Entered

open Mettapedia.Languages.MeTTa.PeTTa

/-- Editing the current space does not turn an already selected
alternative back into a lookup. Calls made by the body still read live. -/
theorem already_entered_choice_survives (caller : Eval.Configuration)
    (body : Eval.Control) (remaining : List Eval.Control) (past : List Atom)
    (atChoice : caller.control = .sequence (body :: remaining) past) (live : Effects.State) :
    ProgramReplay.LiveRegistry.theory.Step { caller with state := live }
      { caller with state := live, control := body, frames := .sequence remaining past :: caller.frames } :=
  PeTTaExecution.selected_alternative_survives_registry_change
    { caller with state := live } body remaining past atChoice

end Entered

section Conditional

open Mettapedia.Languages.MeTTa.PeTTa

open Unifying

/-- This checks admission of the shortcut, not the value of the condition.
An authored competitor leads back to ordinary dispatch. -/
def intrinsicIf (atomOf : Entry → Atom) (world : World Member Entry) : Bool :=
  (run (viewAt atomOf world) (query "if")).answer.isEmpty

theorem intrinsicIf_exact (atomOf : Entry → Atom) (world : World Member Entry) :
    intrinsicIf atomOf world = true ↔
      ¬ ∃ member entry clause,
        ((member, entry), clause) ∈
          reached world.forms (sameHead (world.aliases "if")) "if" atomOf world.visible := by
  unfold intrinsicIf
  rw [query_exact]
  cases read : reached world.forms (sameHead (world.aliases "if")) "if" atomOf world.visible with
  | nil => simp
  | cons first later =>
    rcases first with ⟨⟨member, entry⟩, clause⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff, not_not]
    exact ⟨member, entry, clause, List.mem_cons_self⟩

def booleanAnswer (answer : Unifying.Answer) : Bool :=
  answer.value == Effects.boolean true || answer.value == Effects.boolean false

def prepareIf (atomOf : Entry → Atom) (world : World Member Entry)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (yes no : Atom) :
    Option Unifying.Configuration :=
  match answers with
  | [answer] =>
      if booleanAnswer answer && intrinsicIf atomOf world
      then some (PreparedCondition.resume caller answer yes no) else none
  | _ => none

/-- Once ordinary dispatch has entered an intrinsic conditional, the
shortcut preserves even its metered continuation (with the two source
transitions charged separately). This is not an equivalence with an
overriding authored call. -/
theorem preparedIf_replays (atomOf : Entry → Atom) (world : World Member Entry)
    (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (answers : List Unifying.Answer) (yes no : Atom) (fuel : Nat)
    {target : Unifying.Configuration}
    (admitted : prepareIf atomOf world caller answers yes no = some target) :
    ∃ answer, answers = [answer] ∧ booleanAnswer answer = true ∧
      intrinsicIf atomOf world = true ∧
      Unifying.run registry (fuel + 2) (PreparedCondition.source caller answers yes no) =
        Unifying.run registry fuel target := by
  cases answers with
  | nil => simp [prepareIf] at admitted
  | cons answer more =>
    cases more with
    | cons another rest => simp [prepareIf] at admitted
    | nil =>
      by_cases good : booleanAnswer answer && intrinsicIf atomOf world
      · have conditions := Bool.and_eq_true_iff.mp good
        have same : PreparedCondition.resume caller answer yes no = target := by
          simpa [prepareIf, good] using admitted
        refine ⟨answer, rfl, conditions.1, conditions.2, ?_⟩
        rw [← same]
        exact PreparedCondition.entered_exact registry caller answer yes no fuel
      · simp [prepareIf, good] at admitted

theorem competitor_refuses (atomOf : Entry → Atom) (world : World Member Entry)
    {member : Member} {entry : Entry} {clause : Clause}
    (competes : ((member, entry), clause) ∈
      reached world.forms (sameHead (world.aliases "if")) "if" atomOf world.visible)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (yes no : Atom) :
    prepareIf atomOf world caller answers yes no = none := by
  have blocked : intrinsicIf atomOf world = false :=
    Bool.eq_false_iff.mpr fun licensed =>
      (intrinsicIf_exact atomOf world |>.mp licensed) ⟨member, entry, clause, competes⟩
  cases answers with
  | nil => rfl
  | cons answer rest =>
    cases rest <;> simp [prepareIf, blocked]

theorem ordinary_return_remains (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (answers : List Unifying.Answer) (yes no : Atom) :
    Unifying.step registry (PreparedCondition.source caller answers yes no) =
      some { caller with
        control := .sequence (answers.map fun answer => PreparedCondition.selectedBody answer yes no) [] } :=
  PreparedCondition.ordered_selection registry caller answers yes no

end Conditional

namespace Controls

open Mettapedia.Machines.ReadOnlyQuery.OrderedSelection (Occurrence)
open Mettapedia.Languages.MeTTa.PeTTa

abbrev SampleEntry := Occurrence Nat Atom
abbrev Sample := World Nat SampleEntry

def rule (id : Nat) (marker head : String) : SampleEntry :=
  ⟨id, .expression [.symbol marker, .expression [.symbol head, .var "x"], .symbol "answer"]⟩

def first : Sample :=
  ⟨⟨true, false⟩, fun _ => [], ⟨fun _ => [], fun _ => 0, 0, [1]⟩⟩

def put (world : Sample) (member : Nat) (entries : List SampleEntry) : Sample :=
  { world with visible := { world.visible with store := Function.update world.visible.store member entries } }

def importAs (world : Sample) (link : Nat) : Sample :=
  { world with visible := { world.visible with links := [link] } }

def aliasIf (world : Sample) : Sample :=
  { world with aliases := fun name => if name == "if" then ["other-if"] else [] }

def valid (old new : Sample) (name : String) : Bool :=
  checkReads (viewAt Occurrence.payload new) (run (viewAt Occurrence.payload old) (query name)).reads

theorem miss_in_an_import_is_a_read :
    intrinsicIf Occurrence.payload first = true ∧
      intrinsicIf Occurrence.payload (put first 1 [rule 7 "=%" "if"]) = false ∧
      valid first (put first 1 [rule 7 "=%" "if"]) "if" = false := by decide +kernel

theorem alias_and_import_replacement_withdraw_the_shortcut :
    let independent := put first 1 [rule 7 "=%" "other-if"]
    let reachable := aliasIf independent
    let replaced := importAs reachable 2
    intrinsicIf Occurrence.payload independent = true ∧
      intrinsicIf Occurrence.payload reachable = false ∧
      valid independent reachable "if" = false ∧
      intrinsicIf Occurrence.payload replaced = true ∧ valid reachable replaced "if" = false ∧
      intrinsicIf Occurrence.payload (put reachable 1 []) = true := by decide +kernel

theorem open_heads_and_profile_changes_are_observable :
    let openHead : SampleEntry :=
      ⟨7, .expression [.symbol "=%", .expression [.var "callable", .var "x"], .symbol "answer"]⟩
    let visible := put first 1 [openHead]
    let plain := { visible with forms := ⟨false, true⟩ }
    intrinsicIf Occurrence.payload visible = false ∧
      intrinsicIf Occurrence.payload plain = true ∧
      valid visible plain "if" = false := by decide +kernel

theorem identities_survive_rank_changes_but_not_replacement :
    let left := rule 4 "=" "f"
    let right := rule 8 "=%" "f"
    let cut := put (put first 0 [⟨2, .symbol "irrelevant"⟩, left]) 1 [right]
    valid cut (put cut 0 [left]) "f" = true ∧
      valid cut (put cut 0 [{ left with id := 5 }, ⟨2, .symbol "irrelevant"⟩]) "f" = false ∧
      valid cut (put cut 1 [{ right with id := 9 }]) "f" = false := by decide +kernel

theorem alias_override_declines_an_actual_conditional (caller : Unifying.Configuration)
    (yes no : Atom) :
    let written := put first 1 [rule 7 "=%" "other-if"]
    let answer : Unifying.Answer := ⟨Effects.boolean true, [("outer", .symbol "live")]⟩
    prepareIf Occurrence.payload written caller [answer] yes no =
      some (Unifying.PreparedCondition.resume caller answer yes no) ∧
      prepareIf Occurrence.payload (aliasIf written) caller [answer] yes no = none := by
  have admitted : intrinsicIf Occurrence.payload (put first 1 [rule 7 "=%" "other-if"]) = true :=
    (alias_and_import_replacement_withdraw_the_shortcut).1
  have declined : intrinsicIf Occurrence.payload (aliasIf (put first 1 [rule 7 "=%" "other-if"])) = false :=
    (alias_and_import_replacement_withdraw_the_shortcut).2.1
  have boolean : booleanAnswer ⟨Effects.boolean true, [("outer", .symbol "live")]⟩ = true := by decide
  simp [prepareIf, boolean, admitted, declined]

section Scoped

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
  hiding run
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt)

local instance : DecidableEq Beta.betaJudgments.Context := inferInstanceAs (DecidableEq (List Srt))

def twoSpaces : Sample := put (put first 0 [rule 4 "=" "f"]) 1 [rule 8 "=%" "f"]

def replaceIn (member : Bool) : Sample :=
  if member then put twoSpaces 1 [rule 9 "=%" "f"] else put twoSpaces 0 [rule 5 "=" "f"]

def selectedPremise (clauses : Rules Nat SampleEntry) : Pending Beta.betaJudgments Beta.Answer :=
  if clauses.map (fun entry => entry.1.2.id) == [4, 8] then Beta.start
  else ⟨[], .finish Beta.result⟩

def boundRead : Premise Beta.betaJudgments (Read Nat) (Seen Nat SampleEntry) Beta.Answer :=
  premise "f" selectedPremise

def retainedAcrossSpaces : Retained boundRead :=
  Retained.issue boundRead (viewAt Occurrence.payload twoSpaces) Beta.liveWorld.read 1
    Beta.suspended (by
      change Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.run
        Beta.liveWorld.read 1 (run (viewAt Occurrence.payload twoSpaces) boundRead).answer =
          .paused Beta.suspended
      rw [boundRead, premise, Mettapedia.Machines.ReadOnlyQuery.run_map]
      exact Beta.first_premise_pauses)

theorem live_scoped_read_returns_the_original_witness :
    retainedAcrossSpaces.review Beta.liveWorld.read (viewAt Occurrence.payload twoSpaces) 1 =
      some (.finished Beta.result) := rfl

theorem replacement_in_either_space_refuses_before_resumption (member : Bool) :
    retainedAcrossSpaces.review Beta.liveWorld.read (viewAt Occurrence.payload (replaceIn member)) 1 =
      none := by cases member <;> rfl

theorem same_shape_reopening_refuses_unchanged_reads :
    retainedAcrossSpaces.review
      ((Beta.liveWorld.exit Beta.firstScope.owner).enter 7 [.term]).read
        (viewAt Occurrence.payload twoSpaces) 1 = some (.expired Beta.firstScope) := rfl

end Scoped

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReplay
